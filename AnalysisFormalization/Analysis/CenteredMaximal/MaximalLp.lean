module

public import AnalysisFormalization.Analysis.CenteredMaximal.MaximalStrong

@[expose] public section

/-! # The maximal estimate in the Lᵖ seminorm -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.CenteredMaximal

open MeasureTheory
open scoped ENNReal

theorem centeredMax_complex_Lp (f : Space → ℂ) (hf : Measurable f) (p : ℝ) (hp : 1<p) :
    eLpNorm (centeredMax (fun y => ‖f y‖ₑ)) (ENNReal.ofReal p) volume ≤
      maximalConstant p ^ (1/p) * eLpNorm f (ENNReal.ofReal p) volume := by
  have positive : 0 < p := by linarith
  have exponent_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr positive).ne'
  have reciprocal : 0 ≤ 1/p := (one_div_pos.mpr positive).le
  have measurable_max : AEStronglyMeasurable (centeredMax (fun y => ‖f y‖ₑ)) (volume : Measure Space) :=
    (centeredMax_measurable _).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal exponent_ne_zero ENNReal.ofReal_ne_top measurable_max,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal exponent_ne_zero ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal positive.le]
  have moments := centeredMax_strong_moment (fun y => ‖f y‖ₑ) hf.eNorm p hp
  have roots := ENNReal.rpow_le_rpow moments reciprocal
  rwa [ENNReal.mul_rpow_of_nonneg _ _ reciprocal] at roots

end AnalysisFormalization.Analysis.CenteredMaximal
