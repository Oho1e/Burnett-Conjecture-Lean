module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.JointWindowPairing
public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.JointKernelMoment

@[expose] public section

/-! # Summation with a common physical kernel -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open MeasureTheory Finset
open scoped ENNReal ContDiff

def translatedEntry (r : ℝ) (f g h : SchwartzMap E ℂ) (y : Joint) (x : E) : ℂ :=
  f (x - r • y.1) * g (x - r • y.2) * h x

private theorem continuous_translated (r : ℝ) (f g h : SchwartzMap E ℂ) :
    Continuous (Function.uncurry (translatedEntry r f g h)) := by
  change Continuous (fun p : Joint × E => f (p.2 - r • p.1.1) * g (p.2 - r • p.1.2) * h p.2)
  fun_prop

private theorem one_bound (A : Joint → ℂ) (hK : Continuous (blockKernel A)) (r : ℝ)
    (f g h : SchwartzMap E ℂ) :
    ‖testedBlock A r f g h‖ₑ ≤ ∫⁻ y : Joint, ∫⁻ x : E, ‖blockKernel A y‖ₑ * ‖translatedEntry r f g h y x‖ₑ := by
  let U (x : E) (y : Joint) := blockKernel A y * translatedEntry r f g h y x
  have continuous_kernel : Continuous (fun p : E × Joint => blockKernel A p.2) := hK.comp continuous_snd
  have continuous_entry : Continuous (fun p : E × Joint => translatedEntry r f g h p.2 p.1) := by
    change Continuous (Function.uncurry (translatedEntry r f g h) ∘ Prod.swap)
    exact (continuous_translated r f g h).comp continuous_swap
  have continuous_U : Continuous (Function.uncurry U) := continuous_kernel.mul continuous_entry
  have eq : testedBlock A r f g h = ∫ x, ∫ y, U x y := by
    unfold testedBlock
    apply integral_congr_ae
    filter_upwards with x
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    simp only [U, translatedEntry, mul_assoc]
  rw [eq]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ‖U x y‖ₑ := (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono fun x => eNorm_integral_le_lintegral_eNorm _)
    _ = ∫⁻ y, ∫⁻ x, ‖U x y‖ₑ := lintegral_lintegral_swap continuous_U.measurable.eNorm.aemeasurable
    _ = _ := by simp only [U, eNorm_mul]

/-- The common kernel weights the pointwise absolute sum before integration. -/
theorem testedBlocks_enorm_le (A : Joint → ℂ) (ha : HasCompactSupport A) (hs : ContDiff ℝ ∞ A)
    (n : ℕ) (r : Fin n → ℝ) (f g h : Fin n → SchwartzMap E ℂ) :
    ‖∑ i, testedBlock A (r i) (f i) (g i) (h i)‖ₑ ≤
      ∫⁻ y : Joint, ‖blockKernel A y‖ₑ *
        (∫⁻ x : E, ∑ i, ‖translatedEntry (r i) (f i) (g i) (h i) y x‖ₑ) := by
  let K := blockKernel A
  let U (i : Fin n) := translatedEntry (r i) (f i) (g i) (h i)
  have measurable_U (i : Fin n) : Measurable (Function.uncurry (U i)) :=
    (continuous_translated (r i) (f i) (g i) (h i)).measurable
  have continuous_K : Continuous K := (blockKernel_integrable A ha hs).2
  have bound (i : Fin n) : ‖testedBlock A (r i) (f i) (g i) (h i)‖ₑ ≤
      ∫⁻ y : Joint, ‖K y‖ₑ * ∫⁻ x : E, ‖U i y x‖ₑ := by
    refine (one_bound A continuous_K (r i) (f i) (g i) (h i)).trans_eq ?_
    exact lintegral_congr fun y => lintegral_const_mul' _ _ (by finiteness)
  calc
    _ ≤ ∑ i, ‖testedBlock A (r i) (f i) (g i) (h i)‖ₑ := eNorm_sum_le _ _
    _ ≤ ∑ i, ∫⁻ y : Joint, ‖K y‖ₑ * ∫⁻ x : E, ‖U i y x‖ₑ := sum_le_sum fun i _ => bound i
    _ = ∫⁻ y : Joint, ∑ i, ‖K y‖ₑ * ∫⁻ x : E, ‖U i y x‖ₑ := by
      rw [lintegral_finsetSum]
      intro i _
      have inner : Measurable (fun y : Joint => ∫⁻ x : E, ‖U i y x‖ₑ) :=
        (measurable_U i).eNorm.lintegral_prod_right'
      exact continuous_K.measurable.eNorm.mul inner
    _ = _ := by
      apply lintegral_congr
      intro y
      rw [← mul_sum, lintegral_finsetSum]
      intro i _
      exact ((measurable_U i).comp ((measurable_const (a := y)).prodMk measurable_id)).eNorm

end AnalysisFormalization.A02.FrequencySplit
