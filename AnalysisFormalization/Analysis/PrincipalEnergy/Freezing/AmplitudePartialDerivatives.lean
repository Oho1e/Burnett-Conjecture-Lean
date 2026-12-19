module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.MultilinearCoordinateBounds
public import AnalysisFormalization.Analysis.TransportWard.Weyl.Amplitude.ScaledMixedJetConversion
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A03

open Function AnalysisFormalization.A02.FrequencySplit
open scoped ContDiff BigOperators NNReal

private abbrev Triple := E × E × E
private abbrev Slot := Fin 3 × Fin 4

def amplitudeCoordinateDerivative (block : Fin 3) (axis : Fin 4)
    (field : (E × E × E) → ℂ) (point : E × E × E) : ℂ :=
  let unit := EuclideanSpace.single axis (1 : ℝ)
  if block = 0 then fderiv ℝ (fun x => field (x, point.2)) point.1 unit
  else if block = 1 then fderiv ℝ (fun y => field (point.1, y, point.2.2)) point.2.1 unit
  else fderiv ℝ (fun ξ => field (point.1, point.2.1, ξ)) point.2.2 unit

def amplitudeMixedPartial (amp : E → E → E → ℂ) (α β ν : List (Fin 4)) :
    (E × E × E) → ℂ :=
  α.foldr (amplitudeCoordinateDerivative 0) <|
    β.foldr (amplitudeCoordinateDerivative 1) <|
      ν.foldr (amplitudeCoordinateDerivative 2) (fun p => amp p.1 p.2.1 p.2.2)

def AmplitudePartialBudget (amp : E → E → E → ℂ) (N : ℕ) (M : ℝ≥0) : Prop :=
  ∀ α β ν : List (Fin 4), α.length + β.length + ν.length ≤ N → ∀ x y ξ,
    ‖amplitudeMixedPartial amp α β ν (x,y,ξ)‖ ≤
      (M : ℝ) * (1 + ‖ξ‖) / (1 + ‖ξ‖) ^ ν.length

def AmplitudePartialEstimates (amp : E → E → E → ℂ) : Prop :=
  ∀ α β ν : List (Fin 4), ∃ M : ℝ≥0, ∀ x y ξ,
    ‖amplitudeMixedPartial amp α β ν (x,y,ξ)‖ ≤
      (M : ℝ) * (1 + ‖ξ‖) / (1 + ‖ξ‖) ^ ν.length

private def wordsThrough (N : ℕ) : Finset (List (Fin 4)) :=
  (Finset.range (N+1)).biUnion fun n => Finset.univ.image (List.ofFn : (Fin n → Fin 4) → _)

private theorem word_mem {word : List (Fin 4)} {N : ℕ} (h : word.length ≤ N) :
    word ∈ wordsThrough N := by
  exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr (by omega),
    Finset.mem_image.mpr ⟨word.get, Finset.mem_univ _, List.ofFn_get _⟩⟩

theorem AmplitudePartialEstimates.finite {amp : E → E → E → ℂ}
    (estimates : AmplitudePartialEstimates amp) (N : ℕ) :
    ∃ M : ℝ≥0, AmplitudePartialBudget amp N M := by
  classical
  choose bound valid using estimates
  let words := wordsThrough N
  refine ⟨words.sup fun α => words.sup fun β => words.sup fun ν => bound α β ν, ?_⟩
  intro α β ν order x y ξ
  have ha : α ∈ words := word_mem (by omega)
  have hb : β ∈ words := word_mem (by omega)
  have hn : ν ∈ words := word_mem (by omega)
  have bigger : bound α β ν ≤ _ := (Finset.le_sup (f := bound α β) hn).trans
    ((Finset.le_sup (f := fun b => words.sup (bound α b)) hb).trans
      (Finset.le_sup (f := fun a => words.sup fun b => words.sup (bound a b)) ha))
  exact (valid α β ν x y ξ).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show (bound α β ν : ℝ) ≤ _ by exact_mod_cast bigger) (by positivity))
    (by positivity))

private def along (vector : Triple) (field : Triple → ℂ) (p : Triple) : ℂ :=
  fderiv ℝ field p vector

private theorem coordinate_eq (slot : Slot) (field : Triple → ℂ) (smooth : ContDiff ℝ ∞ field) :
    amplitudeCoordinateDerivative slot.1 slot.2 field = along (amplitudeAxisVector slot) field := by
  funext p
  let unit := EuclideanSpace.single slot.2 (1 : ℝ)
  have atP := (smooth.differentiable (by simp)).differentiableAt (x := p)
  by_cases first : slot.1 = 0
  · simp only [amplitudeCoordinateDerivative, amplitudeAxisVector, along, first, ite_true]
    exact congrArg (fun L : E →L[ℝ] ℂ => L unit)
      ((atP.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv)
  by_cases second : slot.1 = 1
  · simp only [amplitudeCoordinateDerivative, amplitudeAxisVector, along, second, ite_true]
    exact congrArg (fun L : E →L[ℝ] ℂ => L unit)
      ((atP.hasFDerivAt.comp p.2.1 ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2.1).prodMk
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.2.1 p.2.2))).fderiv)
  · simp only [amplitudeCoordinateDerivative, amplitudeAxisVector, along, first, second, ite_false]
    exact congrArg (fun L : E →L[ℝ] ℂ => L unit)
      ((atP.hasFDerivAt.comp p.2.2 ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2.2).prodMk
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.2.1 p.2.2))).fderiv)

private theorem along_smooth (v : Triple) {f : Triple → ℂ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (along v f) := (h.fderiv_right (by simp)).clm_apply contDiff_const

private theorem fold_smooth (vectors : List Triple) {f : Triple → ℂ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (vectors.foldr along f) := by
  induction vectors with
  | nil => exact h
  | cons v _ ih => exact along_smooth v ih

private theorem along_swap (u v : Triple) {f : Triple → ℂ} (h : ContDiff ℝ ∞ f) :
    along u (along v f) = along v (along u f) := by
  funext p
  have step (a b : Triple) : along a (along b f) p = fderiv ℝ (fderiv ℝ f) p a b := by
    let ev := ContinuousLinearMap.apply ℝ ℂ b
    change fderiv ℝ (ev ∘ fderiv ℝ f) p a = _
    rw [fderiv_comp p ev.differentiableAt ((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt,
      ev.fderiv]
    rfl
  rw [step, step]
  exact h.contDiffAt.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) u v

private theorem fold_perm {left right : List Triple} (perm : left.Perm right)
    {f : Triple → ℂ} (h : ContDiff ℝ ∞ f) : left.foldr along f = right.foldr along f := by
  induction perm with
  | nil => rfl
  | cons v _ ih => exact congrArg (along v) ih
  | swap v w rest => exact along_swap w v (fold_smooth rest h)
  | trans _ _ ih ij => exact ih.trans ij

private theorem fold_ofFn (f : Triple → ℂ) (h : ContDiff ℝ ∞ f) (n : ℕ) (v : Fin n → Triple) (p : Triple) :
    ((List.ofFn v).foldr along f) p = iteratedFDeriv ℝ n f p v := by
  induction n generalizing p with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons, iteratedFDeriv_succ_apply_left]
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Triple) ℂ (Fin.tail v)
    have rest : (List.ofFn fun i => v i.succ).foldr along f = ev ∘ iteratedFDeriv ℝ n f :=
      funext fun q => ih (Fin.tail v) q
    rw [rest]
    unfold along
    have hjet : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h.iteratedFDeriv_right
      (by exact_mod_cast (le_top : (⊤ : ℕ∞) + n ≤ ⊤))
    rw [fderiv_comp p ev.differentiableAt (hjet.differentiable (by simp)).differentiableAt,
      ev.fderiv]
    rfl

private def tags (b : Fin 3) (indices : List (Fin 4)) : List Slot := indices.map (Prod.mk b)

private theorem grouped (slots : List Slot) : ∃ α β ν : List (Fin 4),
    slots.Perm (tags 0 α ++ (tags 1 β ++ tags 2 ν)) := by
  induction slots with
  | nil => exact ⟨[], [], [], List.Perm.nil⟩
  | cons slot rest ih =>
    obtain ⟨α, β, ν, perm⟩ := ih
    rcases slot with ⟨block,axis⟩
    fin_cases block
    · exact ⟨axis :: α, β, ν, perm.cons _⟩
    · exact ⟨α, axis :: β, ν, (perm.cons _).trans List.perm_middle.symm⟩
    · refine ⟨α, β, axis :: ν, (perm.cons _).trans ?_⟩
      exact List.perm_middle.symm.trans (List.Perm.append_left _ List.perm_middle.symm)

private theorem fold_coordinate (slots : List Slot) {f : Triple → ℂ} (h : ContDiff ℝ ∞ f) :
    (slots.map amplitudeAxisVector).foldr along f =
      slots.foldr (fun slot => amplitudeCoordinateDerivative slot.1 slot.2) f := by
  induction slots with
  | nil => rfl
  | cons slot rest ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih, coordinate_eq slot _ (fold_smooth _ h)]

private def scaleMap (weight : ℝ) : Triple →L[ℝ] Triple :=
  (ContinuousLinearMap.fst ℝ E (E × E)).prod <|
    ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))).prod <|
      weight • (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))

private def factor (weight : ℝ) (slot : Slot) : ℝ := if slot.1 = 2 then weight else 1

private theorem scale_axis (weight : ℝ) (slot : Slot) :
    scaleMap weight (amplitudeAxisVector slot) = factor weight slot • amplitudeAxisVector slot := by
  rcases slot with ⟨block,axis⟩
  fin_cases block <;> ext <;> simp [scaleMap, amplitudeAxisVector, factor]

private theorem scaled_coordinate_eq (amp : E → E → E → ℂ)
    (smooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (k : ℕ) (x y ξ : E) (choices : Fin k → Slot) (α β ν : List (Fin 4))
    (perm : (List.ofFn choices).Perm (tags 0 α ++ (tags 1 β ++ tags 2 ν))) :
    iteratedFDeriv ℝ k (fun p : E × E × E => amp (x+p.1) (y+p.2.1) (ξ+(1+‖ξ‖) • p.2.2))
      0 (amplitudeAxisVector ∘ choices) = (1+‖ξ‖)^ν.length • amplitudeMixedPartial amp α β ν (x,y,ξ) := by
  let point : Triple := (x,y,ξ)
  let weight := 1+‖ξ‖
  let field : Triple → ℂ := fun p => amp p.1 p.2.1 p.2.2
  let jet := iteratedFDeriv ℝ k field point
  have evaluated : jet (amplitudeAxisVector ∘ choices) = amplitudeMixedPartial amp α β ν point := by
    change iteratedFDeriv ℝ k field point _ = _
    rw [← fold_ofFn field smooth, ← List.map_ofFn,
      fold_perm (perm.map amplitudeAxisVector) smooth, fold_coordinate _ smooth]
    simp only [tags, List.foldr_append, List.foldr_map, amplitudeMixedPartial]
  have product : (∏ i, factor weight (choices i)) = weight ^ ν.length := by
    have sum := (perm.map (factor weight)).prod_eq
    simpa [List.map_ofFn, List.prod_ofFn, tags, List.map_map, Function.comp_def,
      factor, List.map_const'] using sum
  have multiply := jet.map_smul_univ (fun i => factor weight (choices i)) (amplitudeAxisVector ∘ choices)
  change jet (fun i => factor weight (choices i) • amplitudeAxisVector (choices i)) = _ • jet _ at multiply
  change iteratedFDeriv ℝ k (fun p => field (point + scaleMap weight p)) 0 (amplitudeAxisVector ∘ choices) = _
  rw [iteratedFDeriv_affine_actual field smooth, map_zero, add_zero]
  change jet (fun i => scaleMap weight (amplitudeAxisVector (choices i))) = _
  simp_rw [scale_axis]
  rw [multiply, product, evaluated]

theorem scaled_amplitude_coordinate_bound (amp : E → E → E → ℂ)
    (smooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (N : ℕ) (M : ℝ≥0) (budget : AmplitudePartialBudget amp N M)
    (k : ℕ) (order : k ≤ N) (x y ξ : E) (choices : Fin k → Fin 3 × Fin 4) :
    ‖iteratedFDeriv ℝ k (fun p : E × E × E => amp (x+p.1) (y+p.2.1) (ξ+(1+‖ξ‖) • p.2.2))
      0 (amplitudeAxisVector ∘ choices)‖ ≤ M * (1+‖ξ‖) := by
  obtain ⟨α,β,ν,perm⟩ := grouped (List.ofFn choices)
  have length_eq := perm.length_eq
  simp [tags] at length_eq
  have identity := scaled_coordinate_eq amp smooth k x y ξ choices α β ν perm
  rw [identity, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (budget α β ν (by omega) x y ξ)

theorem amplitude_partial_budget_of_scaled_jets (amp : E → E → E → ℂ)
    (smooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (N : ℕ) (M : ℝ≥0) (jets : ∀ k ≤ N, ∀ x y ξ : E,
      ‖iteratedFDeriv ℝ k (fun p : E × E × E => amp (x+p.1) (y+p.2.1) (ξ+(1+‖ξ‖) • p.2.2)) 0‖ ≤
        M * (1+‖ξ‖)) : AmplitudePartialBudget amp N M := by
  intro α β ν order x y ξ
  let slots := tags 0 α ++ (tags 1 β ++ tags 2 ν)
  have len : slots.length ≤ N := by simpa [slots,tags,Nat.add_assoc] using order
  have identity := scaled_coordinate_eq amp smooth slots.length x y ξ slots.get α β ν
    (by rw [List.ofFn_get])
  let jet := iteratedFDeriv ℝ slots.length (fun p : E × E × E =>
    amp (x+p.1) (y+p.2.1) (ξ+(1+‖ξ‖) • p.2.2)) 0
  have axisBound (i : Fin slots.length) : ‖amplitudeAxisVector (slots.get i)‖ ≤ 1 := by
    unfold amplitudeAxisVector
    split_ifs <;> simp [Prod.norm_def, EuclideanSpace.single, PiLp.norm_single]
  have bound := (jet.le_opNorm (amplitudeAxisVector ∘ slots.get)).trans (mul_le_of_le_one_right
    (norm_nonneg jet) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => axisBound i)))
  change ‖jet (amplitudeAxisVector ∘ slots.get)‖ ≤ ‖jet‖ at bound
  have compare := bound.trans (jets slots.length len x y ξ)
  change jet (amplitudeAxisVector ∘ slots.get) = _ at identity
  rw [identity, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm] at compare
  exact (le_div_iff₀ (by positivity)).mpr compare

end AnalysisFormalization.A03
