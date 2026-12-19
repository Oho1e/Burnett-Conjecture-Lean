module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Directional integration by parts for compactly supported tests -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.X02.CompactIBP

open MeasureTheory
open scoped ContDiff

abbrev Space := EuclideanSpace ℝ (Fin 4)

theorem continuous_directional {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (v : Space) :
    Continuous (fun x => fderiv ℝ f x v) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem integral_test_directional {φ F : Space → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hF : ContDiff ℝ ∞ F) (v : Space) :
    (∫ x, φ x * fderiv ℝ F x v) = -(∫ x, fderiv ℝ φ x v * F x) := by
  have test_derivative := hcφ.fderiv_apply ℝ v
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((continuous_directional hφ v).mul hF.continuous).integrable_of_hasCompactSupport test_derivative.mul_right
  · exact (hφ.continuous.mul (continuous_directional hF v)).integrable_of_hasCompactSupport hcφ.mul_right
  · exact (hφ.continuous.mul hF.continuous).integrable_of_hasCompactSupport hcφ.mul_right
  · exact fun x _ => (hφ.differentiable (by simp)).differentiableAt
  · exact fun x _ => (hF.differentiable (by simp)).differentiableAt

theorem cosine_integral_identity {φ : Space → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (ell : Space →L[ℝ] ℝ) (v : Space) :
    ell v * (∫ x, φ x * Real.cos (ell x)) = -(∫ x, fderiv ℝ φ x v * Real.sin (ell x)) := by
  have dsin (x : Space) : fderiv ℝ (fun y => Real.sin (ell y)) x v = Real.cos (ell x) * ell v := by
    rw [((ell.hasFDerivAt (x := x)).sin).fderiv]
    simp
  calc
    _ = ∫ x, ell v * (φ x * Real.cos (ell x)) := (integral_const_mul _ _).symm
    _ = ∫ x, φ x * fderiv ℝ (fun y => Real.sin (ell y)) x v := by
      apply integral_congr_ae
      filter_upwards with x
      rw [dsin]
      ring
    _ = _ := integral_test_directional hφ hcφ ell.contDiff.sin v

theorem cosine_integral_bound {φ : Space → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (ell : Space →L[ℝ] ℝ) (v : Space) (hv : ell v ≠ 0) :
    |∫ x, φ x * Real.cos (ell x)| ≤ (∫ x, |fderiv ℝ φ x v|) / |ell v| := by
  have derivative_integrable : Integrable (fun x => fderiv ℝ φ x v) :=
    (continuous_directional hφ v).integrable_of_hasCompactSupport (hcφ.fderiv_apply ℝ v)
  have integrable_product : Integrable (fun x => fderiv ℝ φ x v * Real.sin (ell x)) :=
    ((continuous_directional hφ v).mul (Real.continuous_sin.comp ell.continuous)).integrable_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ v).mul_right
  apply (le_div_iff₀ (abs_pos.mpr hv)).mpr
  calc
    _ = |∫ x, fderiv ℝ φ x v * Real.sin (ell x)| := by
      rw [mul_comm, ← abs_mul, cosine_integral_identity hφ hcφ ell v, abs_neg]
    _ ≤ ∫ x, ‖fderiv ℝ φ x v * Real.sin (ell x)‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x => fderiv ℝ φ x v * Real.sin (ell x))
    _ ≤ _ := by
      apply integral_mono integrable_product.norm derivative_integrable.abs
      intro x
      simp only [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

end AnalysisFormalization.X02.CompactIBP
