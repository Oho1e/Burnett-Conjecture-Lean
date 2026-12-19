import Lean.Replay
import Lean

open Lean

-- The last part contains private declarations and the proof terms of public
-- theorems. Check the visible signatures against the records we will replay.
private def completeData (name : Name) : IO ModuleData := do
  let file ← findOLean name
  let parts ← readModuleDataParts #[file, OLeanLevel.server.adjustFileName file,
    OLeanLevel.private.adjustFileName file]
  let some (md, _) := parts[2]? | throw (IO.userError s!"missing private data: {name}")
  unless parts.size == 3 && md.isModule && md.constNames == md.constants.map (·.name) do
    throw (IO.userError s!"unexpected module layout: {name}")
  let mut full : Std.HashMap Name ConstantInfo := {}
  for c in md.constants do
    if full.contains c.name then throw (IO.userError s!"duplicate record: {c.name}")
    full := full.insert c.name c
  for i in [:2] do
    let some (part, _) := parts[i]? | throw (IO.userError s!"missing part: {name}")
    for c in part.constants do
      let some record := full[c.name]? | throw (IO.userError s!"missing record: {c.name}")
      unless record.type == c.type && record.levelParams == c.levelParams do
        throw (IO.userError s!"signature mismatch: {c.name}")
      if let some body := c.value? (allowOpaque := true) then
        unless record.value? (allowOpaque := true) == some body do
          throw (IO.userError s!"value mismatch: {c.name}")
  return md

private def progress (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

private def replayProject (listFile : String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules : Array String ← IO.ofExcept ((Json.parse (← IO.FS.readFile listFile)).bind fromJson?)
  let mut external : Array Import := #[]
  let mut input : Std.HashMap Name ConstantInfo := {}
  let mut duplicates : Array TheoremVal := #[]
  let mut total := 0
  let mut generated : Std.HashMap Name ConstantInfo := {}
  for moduleName in modules do
    let name := moduleName.toName
    let md ← completeData name
    for i in md.imports do
      if !(Name.isPrefixOf `AnalysisFormalization i.module) && !external.contains i then
        external := external.push i
    for c in md.constants do
      total := total + 1
      if c.isUnsafe then throw (IO.userError s!"unsafe {c.name}")
      if c.isPartial then
        unless c.name == Lean.Compiler.mkUnsafeRecName c.name.getPrefix do
          throw (IO.userError s!"unexpected partial constant {c.name}")
        generated := generated.insert c.name c
        continue
      match c with
      | .axiomInfo _ | .opaqueInfo _ | .quotInfo _ => throw (IO.userError s!"unexpected kind {c.name}")
      | _ => pure ()
      if let some previous := input[c.name]? then
        let .thmInfo t := c | throw (IO.userError s!"duplicate non-theorem {c.name}")
        unless c.type == previous.type && c.levelParams == previous.levelParams do
          throw (IO.userError s!"duplicate signature mismatch {c.name}")
        duplicates := duplicates.push t
      else
        input := input.insert c.name c
  for (n,c) in generated do
    let some (.defnInfo orig) := input[n.getPrefix]? | throw (IO.userError s!"missing original {n}")
    unless orig.type == c.type && orig.levelParams == c.levelParams do
      throw (IO.userError s!"unexpected helper signature {n}")
    progress s!"compiler helper {n}"
  for (n,c) in input do
    for dep in c.getUsedConstantsAsSet do
      if generated.contains dep then throw (IO.userError s!"logical dependence at {n}")
  for t in duplicates do
    for dep in (ConstantInfo.thmInfo t).getUsedConstantsAsSet do
      if generated.contains dep then throw (IO.userError s!"logical dependence at {t.name}")
  progress s!"project modules {modules.size}, records {total}, logical names {input.size}, duplicate theorems {duplicates.size}"
  unless total == 28500 && input.size == 28278 && generated.size == 9 && duplicates.size == 213 && modules.size == 2294 do
    throw (IO.userError "unexpected project inventory")
  let env ← importModules external {} 0
  if env.header.moduleNames.any (Name.isPrefixOf `AnalysisFormalization) then
    throw (IO.userError "project leaked into base imports")
  progress s!"external imports {external.size}, base modules {env.header.moduleNames.size}"
  let mut inherited := 0
  for (n,c) in input do
    if let some previous := env.toKernelEnv.find? n then
      let .thmInfo t := c | throw (IO.userError s!"already defined {n}")
      unless previous.type == c.type && previous.levelParams == c.levelParams do
        throw (IO.userError s!"environment collision {n}")
      duplicates := duplicates.push t
      inherited := inherited + 1
  unless inherited == 3 && duplicates.size == 216 do
    throw (IO.userError "unexpected inherited count")
  progress s!"inherited matching names {inherited}"
  let checked ← env.toKernelEnv.replay input
  for (n,c) in input do
    let some result := checked.find? n | throw (IO.userError s!"missing result {n}")
    unless result.type == c.type && result.levelParams == c.levelParams do
      throw (IO.userError s!"result type mismatch {n}")
  -- Check each redundant theorem separately without extending the shared environment.
  for t in duplicates, i in [:duplicates.size] do
    let n := Name.num `ReplayedCopy i
    let copy := {t with name := n, all := [n]}
    match checked.addDeclCore 0 0 (.thmDecl copy) (cancelTk? := none) with
    | .ok _ => pure ()
    | .error e => throw (IO.userError s!"checking repeated theorem {t.name}: {← e.toMessageData {} |>.toString}")
  progress s!"PASS kernel replay {input.size} names, {duplicates.size} separate proof checks"

def main (args : List String) : IO Unit := do
  let [listFile] := args | throw (IO.userError "expected one module list")
  let task ← IO.asTask (replayProject listFile)
  if let .error e := task.get then throw e
