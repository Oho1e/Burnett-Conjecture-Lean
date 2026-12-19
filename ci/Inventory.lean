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

-- Inspect the value of every project record *before*
-- merging its dependency edges. Resolve external names in an external-only environment.
private def uses (ci : ConstantInfo) : NameSet := Id.run do
  let mut ds := ci.getUsedConstantsAsSet
  if let .recInfo r := ci then
    for rule in r.rules do ds := ds ++ rule.rhs.getUsedConstantsAsSet
  return ds

private def idx (xs : Array Json) : Json := Json.arr xs

private def nameCode : Name → Json
  | .anonymous => .null
  | .str n s => idx #[nameCode n, toJson s]
  | .num n i => idx #[nameCode n, toJson i]

private def levelCode : Level → Json
  | .zero => toJson 0
  | .succ l => idx #[toJson 1, levelCode l]
  | .max l r => idx #[toJson 2, levelCode l, levelCode r]
  | .imax l r => idx #[toJson 3, levelCode l, levelCode r]
  | .param n => idx #[toJson 4, nameCode n]
  | .mvar i => idx #[toJson 5, nameCode i.name]

private def binding : BinderInfo → Nat
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

-- Explicit kernel syntax. Retain universe parameters, binder kinds and names.
-- Source locations and other elaborator metadata are omitted.
private structure Table where
  ids : ExprStructMap Nat := {}
  nodes : Array Json := #[]

private partial def visit (e : Expr) : StateM Table Nat := do
  if let some i := (← get).ids[(⟨e⟩ : ExprStructEq)]? then return i
  let node ← match e with
    | .bvar i => pure (idx #[toJson 0, toJson i])
    | .fvar i => pure (idx #[toJson 1, nameCode i.name])
    | .mvar i => pure (idx #[toJson 2, nameCode i.name])
    | .sort u => pure (idx #[toJson 3, levelCode u])
    | .const n us => pure (idx #[toJson 4, nameCode n, toJson (us.map levelCode)])
    | .app f a => pure (idx #[toJson 5, toJson (← visit f), toJson (← visit a)])
    | .lam n t b bi => pure (idx #[toJson 6, nameCode n, toJson (binding bi),
        toJson (← visit t), toJson (← visit b)])
    | .forallE n t b bi => pure (idx #[toJson 7, nameCode n, toJson (binding bi),
        toJson (← visit t), toJson (← visit b)])
    | .letE n t v b nd => pure (idx #[toJson 8, nameCode n,
        toJson (← visit t), toJson (← visit v), toJson (← visit b), toJson nd])
    | .lit (.natVal i) => pure (idx #[toJson 9, toJson i])
    | .lit (.strVal s) => pure (idx #[toJson 10, toJson s])
    | .mdata _ body => return ← visit body
    | .proj n i body => pure (idx #[toJson 11, nameCode n, toJson i, toJson (← visit body)])
  let id := (← get).nodes.size
  modify fun s => {ids := s.ids.insert ⟨e⟩ id, nodes := s.nodes.push node}
  return id

private def code (e : Expr) : Json :=
  let (id, table) := (visit e).run {}
  idx #[toJson id, idx table.nodes]

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

private def verify (file out : String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules : Array String ← IO.ofExcept ((Json.parse (← IO.FS.readFile file)).bind fromJson?)
  let sink ← IO.FS.Handle.mk out .write
  let mut ext : Array Import := #[]
  let mut all : Array ConstantInfo := #[]
  let mut names : NameSet := {}
  let mut repeats : NameSet := {}
  let mut visited : NameSet := {}
  for m in modules do
    let n := m.toName
    if visited.contains n then throw (IO.userError "repeated input module")
    visited := visited.insert n
    let md ← completeData n
    for i in md.imports do
      if !(Name.isPrefixOf `AnalysisFormalization i.module) && !ext.contains i then
        ext := ext.push i
    for c in md.constants do
      if names.contains c.name then repeats := repeats.insert c.name
      names := names.insert c.name
      if let .axiomInfo _ := c then throw (IO.userError s!"project axiom {m}: {c.name}")
      if c.isUnsafe then throw (IO.userError "unsafe declaration")
      if c.type.hasMVar || c.type.hasFVar then throw (IO.userError "open declaration")
      let value := c.value? (allowOpaque := true)
      let refs := (uses c).toArray.map Name.toString
      let row := idx #[toJson m, toJson c.name.toString, toJson (kind c), toJson value.isSome,
        toJson refs, toJson (c.levelParams.map nameCode), code c.type]
      sink.putStrLn row.compress
      all := all.push c
  let env ← importModules ext {} 0
  if env.header.moduleNames.any (Name.isPrefixOf `AnalysisFormalization) then
    throw (IO.userError "unexpected project import")
  let base := env.toKernelEnv
  let mut overlap : NameSet := {}
  let mut copies := 0
  let mut edges : NameSet := {}
  for c in all do
    if (base.find? c.name).isSome then overlap := overlap.insert c.name
    if repeats.contains c.name then copies := copies + 1
    for n in uses c do edges := edges.insert n
  let mut pending : Array Name := #[]
  for n in edges do
    if !names.contains n || overlap.contains n then pending := pending.push n
  let direct := pending.size
  let mut seen : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := base.find? n | throw (IO.userError s!"unresolved external constant {n}")
    if let .axiomInfo _ := ci then axioms := axioms.insert n
    let refs := (uses ci).toArray.map Name.toString
    sink.putStrLn (idx #[toJson n.toString, toJson (kind ci), toJson refs]).compress
    for dep in uses ci do
      if !seen.contains dep then pending := pending.push dep
  sink.flush
  let axs := axioms.toArray.qsort Name.lt
  IO.println s!"modules {modules.size} records {all.size} unique {names.toArray.size}"
  IO.println s!"repeated names {repeats.toArray.size} records with these names {copies} base collisions {overlap.toArray.size}"
  IO.println s!"direct external names {direct} external closure {seen.size} axioms {axs}"
  unless modules.size == 2294 && all.size == 28500 && names.toArray.size == 28287 &&
      repeats.toArray.size == 145 && copies == 358 && overlap.toArray.size == 3 do
    throw (IO.userError "unexpected inventory")
  unless axs.size == 3 && axs.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
    throw (IO.userError "unexpected axiom set")
  IO.println "PASS union of direct dependencies from all project copies and external closure"

def main (args : List String) : IO Unit := do
  let [file, out] := args | throw (IO.userError "expected a module list and an output file")
  let task ← IO.asTask (verify file out)
  if let .error e := task.get then throw e
