module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.JointDyadicPlacements

@[expose] public section

/-! # Weighted bounds for the sum of trilinear blocks with a common kernel -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open AnalysisFormalization.Analysis.ShiftedFourierWindow
open AnalysisFormalization.Analysis.SignedFourierWindow
open MeasureTheory Finset
open scoped ENNReal ContDiff

def kernelMoment (A : Joint → ℂ) (j k : ℕ) : ℝ≥0∞ :=
  ∫⁻ y : Joint, ENNReal.ofReal ((1 + ‖y.1‖) ^ j * (1 + ‖y.2‖) ^ k * ‖blockKernel A y‖)

theorem kernelMoment_lt_top (A : Joint → ℂ) (ha : HasCompactSupport A) (hs : ContDiff ℝ ∞ A)
    (j k : ℕ) : kernelMoment A j k < ⊤ := by
  let weight (y : Joint) := (1 + ‖y.1‖) ^ j * (1 + ‖y.2‖) ^ k * ‖blockKernel A y‖
  have finite : (∫⁻ y, ‖weight y‖ₑ) < ⊤ := (blockKernel_mixed_moment A ha hs j k).hasFiniteIntegral
  change (∫⁻ y, ENNReal.ofReal (weight y)) < ⊤
  convert finite using 1
  exact lintegral_congr fun y => (Real.eNorm_eq_ofReal (by dsimp [weight]; positivity)).symm

def ratioCost (c : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((max 1 ‖c⁻¹‖) ^ k)

private theorem shiftWeight_le (c : ℝ) (j : ℕ) (y : E) :
    shiftWeight c j y ≤ ratioCost c j * ENNReal.ofReal ((1 + ‖y‖) ^ j) := by
  let D := max 1 ‖c⁻¹‖
  have nonneg_D : 0 ≤ D := zero_le_one.trans (le_max_left _ _)
  have affine : 1 + ‖(-c⁻¹) • y‖ ≤ D * (1 + ‖y‖) := by
    rw [norm_smul, norm_neg, mul_add, mul_one]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  calc
    shiftWeight c j y ≤ ENNReal.ofReal ((D * (1 + ‖y‖)) ^ j) :=
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) affine j)
    _ = ratioCost c j * ENNReal.ofReal ((1 + ‖y‖) ^ j) := by
      rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg nonneg_D _)]
      rfl

/-- Integrate the bound at fixed translation against the moment of the same kernel. -/
theorem tested_window_sum_bound (A : Joint → ℂ) (ha : HasCompactSupport A) (hs : ContDiff ℝ ∞ A)
    (f g h a b c : SchwartzMap E ℂ) (u v w t : ℝ) (n j k : ℕ) (C G : ℝ≥0∞)
    (bound : ∀ y : Joint, sumWindowEnorm f g h a b c u v w t n y ≤
      C * shiftWeight u j y.1 * shiftWeight v k y.2 * G) :
    ‖∑ i : Fin n, windowBlock A (dyadicScale t i) f g h a b c u v w‖ₑ ≤
      C * ratioCost u j * ratioCost v k * kernelMoment A j k * G := by
  let K := blockKernel A
  let W (y : Joint) := ENNReal.ofReal ((1 + ‖y.1‖) ^ j * (1 + ‖y.2‖) ^ k * ‖K y‖)
  let U (y : Joint) := sumWindowEnorm f g h a b c u v w t n y
  let D := C * ratioCost u j * ratioCost v k * G
  have continuous_K : Continuous K := (blockKernel_integrable A ha hs).2
  have measurable_W : Measurable W := by dsimp [W]; fun_prop
  have envelope (y : Joint) : ‖K y‖ₑ * U y ≤ W y * D := by
    have weight_split :
        W y = ENNReal.ofReal ((1 + ‖y.1‖) ^ j) * ENNReal.ofReal ((1 + ‖y.2‖) ^ k) * ‖K y‖ₑ := by
      dsimp only [W]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ofReal_norm]
    have spatial :
        U y ≤ C * (ratioCost u j * ENNReal.ofReal ((1 + ‖y.1‖) ^ j)) *
          (ratioCost v k * ENNReal.ofReal ((1 + ‖y.2‖) ^ k)) * G :=
      (bound y).trans (mul_le_mul'
        (mul_le_mul' (mul_le_mul' le_rfl (shiftWeight_le u j y.1)) (shiftWeight_le v k y.2)) le_rfl)
    calc
      _ ≤ ‖K y‖ₑ * (C * (ratioCost u j * ENNReal.ofReal ((1 + ‖y.1‖) ^ j)) *
          (ratioCost v k * ENNReal.ofReal ((1 + ‖y.2‖) ^ k)) * G) := mul_le_mul' le_rfl spatial
      _ = _ := by rw [weight_split]; unfold D; ac_rfl
  calc
    _ ≤ ∫⁻ y : Joint, ‖K y‖ₑ * U y :=
      testedBlocks_enorm_le A ha hs n (fun i => dyadicScale t i)
        (fun i => windowTest a f (u * dyadicScale t i))
        (fun i => windowTest b g (v * dyadicScale t i))
        (fun i => windowTest c h (w * dyadicScale t i))
    _ ≤ ∫⁻ y : Joint, W y * D := lintegral_mono envelope
    _ = (∫⁻ y, W y) * D := lintegral_mul_const D measurable_W
    _ = C * ratioCost u j * ratioCost v k * kernelMoment A j k * G := by
      change (∫⁻ y, W y) * D = C * ratioCost u j * ratioCost v k * (∫⁻ y, W y) * G
      unfold D
      ac_rfl

end AnalysisFormalization.A02.FrequencySplit
