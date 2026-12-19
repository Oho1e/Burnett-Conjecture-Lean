module

public import AnalysisFormalization.Analysis.IBP.CompactIBP

@[expose] public section

/-! # A compactly supported time integration identity -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.RotatingNullTime

open MeasureTheory
open scoped ContDiff Topology

theorem cosSin_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos s * Real.sin s) (Real.cos (2 * t)) t := by
  convert (Real.hasDerivAt_cos t).mul (Real.hasDerivAt_sin t) using 1
  rw [Real.cos_two_mul]
  nlinarith only [Real.sin_sq_add_cos_sq t]

theorem time_integral_identity (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) :
    (∫ t, deriv χ t * (Real.cos t * Real.sin t)) =
      -(∫ t, χ t * Real.cos (2 * t)) := by
  let F (t : ℝ) := Real.cos t * Real.sin t
  have smooth : ContDiff ℝ ∞ F := contDiff_id.cos.mul contDiff_id.sin
  have testDerivative : Continuous (fun t => fderiv ℝ χ t (1 : ℝ)) :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have factorDerivative : Continuous (fun t => fderiv ℝ F t (1 : ℝ)) :=
    (smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have derivativeFormula (t : ℝ) : fderiv ℝ F t (1 : ℝ) = Real.cos (2 * t) := by
    rw [fderiv_apply_one_eq_deriv]
    exact (cosSin_hasDerivAt t).deriv
  have parts : (∫ t, χ t * fderiv ℝ F t (1 : ℝ)) = -(∫ t, fderiv ℝ χ t (1 : ℝ) * F t) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((testDerivative.mul smooth.continuous).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ 1).mul_right)
      ((hs.continuous.mul factorDerivative).integrable_of_hasCompactSupport hc.mul_right)
      ((hs.continuous.mul smooth.continuous).integrable_of_hasCompactSupport hc.mul_right)
      (fun t _ => (hs.differentiable (by simp)).differentiableAt)
      (fun t _ => (smooth.differentiable (by simp)).differentiableAt)
  simp_rw [derivativeFormula, fderiv_apply_one_eq_deriv] at parts
  change (∫ t, deriv χ t * F t) = _
  rw [parts, neg_neg]

end AnalysisFormalization.RotatingNullTime
