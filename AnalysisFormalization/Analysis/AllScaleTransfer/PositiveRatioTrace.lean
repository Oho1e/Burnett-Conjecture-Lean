module

public import AnalysisFormalization.Analysis.AllScaleTransfer.PositiveRatioRemainderBudget

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Analysis.LowRatio

open Set
open scoped ContDiff

/-- Extend the zero-ratio trace constantly in the ratio variable. -/
def zeroRatioTraceExtension (M : Point → ℂ) (z : Point) : ℂ := M (z.1, 0)

@[simp] theorem zeroRatioTraceExtension_zero (M : Point → ℂ) (a : Angles) :
    zeroRatioTraceExtension M (a,0) = M (a,0) := rfl

/-- The angular trace of the one-sided symbol inherits its derivative budget
on an open window by precomposition with the contraction onto the zero face. -/
theorem zeroRatioTraceExtension_jets_of_oneSidedC100
    {U : Set Angles} (hU : IsOpen U) {b : ℝ} (hb : 0 < b) (a b' : ℝ)
    (M : Point → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hM : ContDiffOn ℝ 100 M (U ×ˢ Ico (0 : ℝ) b))
    (hJet : ∀ n ≤ 100, ∀ z ∈ U ×ˢ Ico (0 : ℝ) b,
      ‖iteratedFDerivWithin ℝ n M (U ×ˢ Ico (0 : ℝ) b) z‖ ≤ B) :
    ContDiffOn ℝ 100 (zeroRatioTraceExtension M) (Window U a b') ∧
    ∀ n ≤ 100, ∀ z ∈ Window U a b', ‖iteratedFDeriv ℝ n (zeroRatioTraceExtension M) z‖ ≤ B := by
  let projection : Point →L[ℝ] Point := (ContinuousLinearMap.fst ℝ Angles ℝ).prod 0
  let S := U ×ˢ Ico (0 : ℝ) b
  have projection_apply (z : Point) : projection z = (z.1, 0) := rfl
  have norm_projection : ‖projection‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [projection_apply, one_mul]
    calc
      ‖(z.1, (0 : ℝ))‖ = ‖z.1‖ := by
        change max ‖z.1‖ ‖(0 : ℝ)‖ = ‖z.1‖
        rw [norm_zero, max_eq_left (norm_nonneg z.1)]
      _ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have preimage : projection ⁻¹' S = U ×ˢ (univ : Set ℝ) := by
    ext z
    change projection z ∈ U ×ˢ Ico (0 : ℝ) b ↔ z ∈ U ×ˢ (univ : Set ℝ)
    rw [projection_apply]
    simp only [mem_prod, mem_Ico, le_refl, hb, and_true, mem_univ]
  have open_preimage : IsOpen (projection ⁻¹' S) := by
    rw [preimage]
    exact hU.prod isOpen_univ
  have maps : MapsTo projection (Window U a b') S := by
    intro z hz
    rw [projection_apply]
    exact ⟨hz.1, le_rfl, hb⟩
  have trace_eq : zeroRatioTraceExtension M = M ∘ projection := by
    funext z
    exact congrArg M (projection_apply z).symm
  rw [trace_eq]
  refine ⟨hM.comp projection.contDiff.contDiffOn maps, ?_⟩
  intro n hn z hz
  have order : (n : WithTop ℕ∞) ≤ 100 := by exact_mod_cast hn
  have at_face : projection z ∈ S := maps hz
  have uniqueS : UniqueDiffOn ℝ S := hU.uniqueDiffOn.prod (uniqueDiffOn_Ico 0 b)
  rw [← iteratedFDerivWithin_of_isOpen n open_preimage (show z ∈ projection ⁻¹' S from at_face),
    projection.iteratedFDerivWithin_comp_right hM uniqueS open_preimage.uniqueDiffOn at_face order]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ B * (1 : ℝ)^n :=
      mul_le_mul (hJet n hn (projection z) at_face)
        (pow_le_pow_left₀ (norm_nonneg _) norm_projection n) (pow_nonneg (norm_nonneg _) _) hB
    _ = B := by simp

end AnalysisFormalization.Analysis.LowRatio
