module

public import AnalysisFormalization.Analysis.SignedFourierWindow.SignAverage

@[expose] public section

/-! # A lower moment bound for finite signed sums -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open Finset

private theorem average_nonneg {n : ℕ} {F : (Fin n → Bool) → ℝ} (h : ∀ s, 0 ≤ F s) :
    0 ≤ signAverage n F :=
  (signAverage_const n 0).symm.trans_le (signAverage_mono h)

private theorem square_le_truncated_powers (p : ℝ) (hp : 0 < p) (x : ℝ) (hx : 0 ≤ x) :
    x^2 ≤ 1/4 + (12 * (2 : ℝ)^p) * x^p + (1/12)*x^4 := by
  have rpow_nonneg : 0 ≤ (12 * (2 : ℝ)^p) * x^p := by positivity
  have fourth_nonneg : 0 ≤ x^4 := pow_nonneg hx _
  by_cases small : x ≤ 1/2
  · have square : x^2 ≤ 1/4 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ (1 : ℝ)/2-x) (by linarith : 0 ≤ (1 : ℝ)/2+x)]
    linarith
  by_cases large : 12 ≤ x^2
  · have dominated : x^2 ≤ (1/12)*x^4 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr large) (sq_nonneg x)]
    linarith
  have scaled_one : 1 ≤ (2 : ℝ)^p * x^p := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx]
    exact Real.one_le_rpow (by linarith [lt_of_not_ge small]) hp.le
  have dominated : x^2 ≤ (12 * (2 : ℝ)^p) * x^p := by
    calc
      x^2 ≤ 12 := (lt_of_not_ge large).le
      _ = 12 * 1 := by ring
      _ ≤ 12 * ((2 : ℝ)^p * x^p) := mul_le_mul_of_nonneg_left scaled_one (by norm_num)
      _ = _ := by ring
  linarith

/-- The second and fourth moments provide a uniform lower bound for every positive moment. -/
theorem square_le_sign_moment {n : ℕ} (v : Fin n → ℂ) (p : ℝ) (hp : 0<p) :
    (Real.sqrt (vectorEnergy v))^p ≤ (24*(2:ℝ)^p) * signAverage n (fun s => ‖signedVector v s‖^p) := by
  let radius := Real.sqrt (vectorEnergy v)
  have radius_sq : radius^2 = vectorEnergy v := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨moment_two, moment_four⟩ := sign_moments v
  by_cases zero : radius = 0
  · change radius^p ≤ _
    rw [zero, Real.zero_rpow hp.ne']
    exact mul_nonneg (by positivity) (average_nonneg fun s => Real.rpow_nonneg (norm_nonneg _) _)
  have positive : 0 < radius := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm zero)
  let u (s : Fin n → Bool) := ‖signedVector v s‖ / radius
  have normalized_two : signAverage n (fun s => (u s)^2) = 1 := by
    simp only [u, div_eq_inv_mul, mul_pow, inv_pow, signAverage_mul, moment_two]
    rw [← radius_sq, inv_mul_cancel₀ (pow_ne_zero _ zero)]
  have normalized_four : signAverage n (fun s => (u s)^4) ≤ 3 := by
    simp only [u, div_eq_inv_mul, mul_pow, inv_pow, signAverage_mul]
    rw [← radius_sq] at moment_four
    apply (inv_mul_le_iff₀ (pow_pos positive 4)).mpr
    exact moment_four.trans_eq (by ring)
  have averaged := signAverage_mono fun s =>
    square_le_truncated_powers p hp (u s) (div_nonneg (norm_nonneg _) positive.le)
  simp only [signAverage_add, signAverage_const, signAverage_mul, normalized_two] at averaged
  have lower : 1 ≤ (24*(2:ℝ)^p) * signAverage n (fun s => (u s)^p) := by
    linarith [averaged, normalized_four]
  have scale (s : Fin n → Bool) : (u s)^p = (radius^p)⁻¹ * ‖signedVector v s‖^p := by
    rw [show u s = ‖signedVector v s‖ / radius from rfl,
      Real.div_rpow (norm_nonneg _) positive.le, div_eq_inv_mul]
  simp_rw [scale, signAverage_mul] at lower
  have divided : 1 ≤ ((24*(2:ℝ)^p) * signAverage n (fun s => ‖signedVector v s‖^p)) / radius^p := by
    simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using lower
  simpa only [one_mul] using (le_div_iff₀ (Real.rpow_pos_of_pos positive p)).mp divided

end AnalysisFormalization.Analysis.SignedFourierWindow
