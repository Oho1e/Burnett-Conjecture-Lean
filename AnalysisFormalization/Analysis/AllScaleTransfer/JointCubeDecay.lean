module

public import AnalysisFormalization.Analysis.AllScaleTransfer.JointCubeFourier
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

@[expose] public section

/-! # Decay of the Fourier coefficients of a compactly supported joint symbol -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A05.BoxFourier

open MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform

def boxDecayConstant (P : ℝ) : ℝ := max 1 (3 ^ 40 * ((2 * P) ^ 40 * (2 ^ 40 * 41)))

private theorem norm_integral_jet_le (P : ℝ) (positive : 0 < P) (f : BoxSpace → ℂ)
    (support : tsupport f ⊆ boxFourierCube P) (n : ℕ) (M : ℝ)
    (bounded : ∀ z ∈ boxFourierCube P, ‖iteratedFDeriv ℝ n f z‖ ≤ M) :
    (∫ y : BoxSpace, ‖iteratedFDeriv ℝ n f y‖) ≤ M * (2 * P) ^ 8 := by
  have outside_zero (y : BoxSpace) (outside : y ∉ boxFourierCube P) : ‖iteratedFDeriv ℝ n f y‖ = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun member => outside (support (tsupport_iteratedFDeriv_subset n member))),
      norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero outside_zero]
  have volume_finite : (volume : Measure BoxSpace) (boxFourierCube P) < ⊤ := by
    rw [box_fourier_cube_volume]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have real_volume : (volume : Measure BoxSpace).real (boxFourierCube P) = (2 * P) ^ 8 := by
    rw [Measure.real, box_fourier_cube_volume, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  calc
    _ ≤ ‖∫ y in boxFourierCube P, ‖iteratedFDeriv ℝ n f y‖‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ _ := by
      rw [← real_volume]
      exact norm_setIntegral_le_of_norm_le_const volume_finite (fun y hy => by simpa using bounded y hy)

theorem joint_cube_coefficient_norm_pow_le (P : ℝ) (hP : 0 < P) (f : BoxSpace → ℂ)
    (hSmooth : ContDiff ℝ 40 f) (hCompact : HasCompactSupport f)
    (hs : tsupport f ⊆ boxFourierCube P) (M : ℝ)
    (bound : ∀ n ≤ 40, ∀ z ∈ boxFourierCube P, ‖iteratedFDeriv ℝ n f z‖ ≤ M)
    (k : BoxIndex → ℤ) :
    ‖boxLatticeVector k‖ ^ 40 * ‖boxCubeFourierCoefficient P k f‖ ≤ ((2 * P) ^ 40 * (2 ^ 40 * 41)) * M := by
  let frequency := boxModeFrequency P k
  let volume_box := (2 * P) ^ 8
  have positive_volume : 0 < volume_box := by dsimp only [volume_box]; positivity
  have integrable_jet (j n : ℕ) (hj : j ≤ (0 : ℕ∞)) (hn : n ≤ (40 : ℕ∞)) :
      Integrable (fun y : BoxSpace => ‖y‖ ^ j * ‖iteratedFDeriv ℝ n f y‖) := by
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hj)
    simp only [pow_zero, one_mul]
    exact (hSmooth.continuous_iteratedFDeriv (by exact_mod_cast hn)).norm.integrable_of_hasCompactSupport
      (hCompact.iteratedFDeriv n).norm
  have fourier_bound := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 0) (N := 40) (k := 0) (n := 40)
    hSmooth integrable_jet (by simp) (by simp) frequency
  simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add] at fourier_bound
  let indices := Finset.range (0 + 1) ×ˢ Finset.range (40 + 1)
  have sum_bound : (∑ j ∈ indices, ∫ y : BoxSpace, ‖y‖ ^ j.1 * ‖iteratedFDeriv ℝ j.2 f y‖) ≤
      41 * (M * volume_box) := calc
    _ ≤ ∑ _ ∈ indices, M * volume_box := by
      apply Finset.sum_le_sum
      intro j hj
      have ranges := Finset.mem_product.mp hj
      have zero_order : j.1 = 0 := by simpa using ranges.1
      have order_le : j.2 ≤ 40 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ranges.2)
      simpa only [zero_order, pow_zero, one_mul] using norm_integral_jet_le P hP f hs j.2 M (bound j.2 order_le)
    _ = _ := by simp [indices, nsmul_eq_mul]
  have weighted_transform : ‖frequency‖ ^ 40 * ‖𝓕 f frequency‖ ≤ (2 : ℝ) ^ 40 * (41 * (M * volume_box)) :=
    fourier_bound.trans (mul_le_mul_of_nonneg_left sum_bound (by positivity))
  have outside_zero (y : BoxSpace) (outside : y ∉ boxFourierCube P) : f y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun member => outside (hs member))
  have weighted_coefficient : ‖frequency‖ ^ 40 * ‖boxCubeFourierCoefficient P k f‖ ≤ (2 : ℝ) ^ 40 * 41 * M := by
    rw [box_cube_fourier_coefficient_eq_fourier P k f outside_zero, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr positive_volume.le)]
    change ‖frequency‖ ^ 40 * (volume_box⁻¹ * ‖𝓕 f frequency‖) ≤ _
    calc
      _ = volume_box⁻¹ * (‖frequency‖ ^ 40 * ‖𝓕 f frequency‖) := by ring
      _ ≤ volume_box⁻¹ * ((2 : ℝ) ^ 40 * (41 * (M * volume_box))) :=
        mul_le_mul_of_nonneg_left weighted_transform (inv_nonneg.mpr positive_volume.le)
      _ = _ := by field_simp [positive_volume.ne']
  have frequency_norm : (2 * P) ^ 40 * ‖frequency‖ ^ 40 = ‖boxLatticeVector k‖ ^ 40 := by
    rw [← mul_pow]
    congr 1
    dsimp only [frequency, boxModeFrequency]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  calc
    _ = (2 * P) ^ 40 * (‖frequency‖ ^ 40 * ‖boxCubeFourierCoefficient P k f‖) := by rw [← mul_assoc, frequency_norm]
    _ ≤ _ := by
      rw [mul_assoc ((2 * P) ^ 40)]
      exact mul_le_mul_of_nonneg_left weighted_coefficient (by positivity)

end AnalysisFormalization.A05.BoxFourier
