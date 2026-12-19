module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.JointKernelMoment
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

/-! # Inverse Fourier decay controlled by integral seminorms -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open Filter Finset FourierTransform MeasureTheory
open scoped ContDiff FourierTransform

private theorem inverse_power_bound (A : SchwartzMap Freq8 ℂ) (B : ℝ) (n : ℕ)
    (derivatives : ∀ j : ℕ, j ≤ n → (∫ ξ, ‖iteratedFDeriv ℝ j (A : Freq8 → ℂ) ξ‖) ≤ B)
    (x : Freq8) : ‖x‖ ^ n * ‖𝓕⁻ (A : Freq8 → ℂ) x‖ ≤ (2 : ℝ) ^ n * ((n + 1 : ℕ) * B) := by
  let indices := range (0 + 1) ×ˢ range (n + 1)
  have sum_bound : (∑ k ∈ indices, ∫ ξ, ‖ξ‖ ^ k.1 * ‖iteratedFDeriv ℝ k.2 (A : Freq8 → ℂ) ξ‖) ≤
      (n + 1 : ℕ) * B := calc
    _ ≤ ∑ _ ∈ indices, B := by
      apply sum_le_sum
      intro k hk
      have in_range : k.1 < 1 ∧ k.2 < n + 1 := by simpa only [indices, mem_product, mem_range] using hk
      have zero_order : k.1 = 0 := by omega
      simpa only [zero_order, pow_zero, one_mul] using derivatives k.2 (by omega)
    _ = _ := by simp [indices]
  have fourier_bound := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := ⊤) (N := ⊤) (k := 0) (n := n)
    (A.smooth ⊤) (fun j k _ _ => A.integrable_pow_mul_iteratedFDeriv volume j k) le_top le_top (-x)
  rw [Real.fourierInv_eq_fourier_neg]
  simp only [norm_neg, norm_iteratedFDeriv_zero, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add] at fourier_bound
  exact fourier_bound.trans (mul_le_mul_of_nonneg_left sum_bound (by positivity))

theorem symbol_inverse_decay (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : SchwartzMap Freq8 ℂ)
    (B : ℝ), 0 ≤ B → (∀ n : ℕ, n ≤ N → (∫ ξ, ‖iteratedFDeriv ℝ n (A : Freq8 → ℂ) ξ‖) ≤ B) →
    ∀ x : Freq8, (1 + ‖x‖) ^ N * ‖𝓕⁻ (A : Freq8 → ℂ) x‖ ≤ C * B := by
  let D : ℝ := (2 : ℝ) ^ N * (N + 1 : ℕ)
  have constant_nonnegative : 0 ≤ (2 : ℝ) ^ N * max 1 D :=
    mul_nonneg (by positivity) (zero_le_one.trans (le_max_left 1 D))
  refine ⟨(2 : ℝ) ^ N * max 1 D, constant_nonnegative, fun A B nonnegative_B derivatives x => ?_⟩
  by_cases small : ‖x‖ ≤ 1
  · have zero_bound : ‖𝓕⁻ (A : Freq8 → ℂ) x‖ ≤ B := by
      simpa using inverse_power_bound A B 0 (fun j hj => derivatives j (hj.trans (Nat.zero_le _))) x
    calc
      _ ≤ (2 : ℝ) ^ N * B :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) zero_bound (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 D) nonnegative_B
  · have leading_bound : ‖x‖ ^ N * ‖𝓕⁻ (A : Freq8 → ℂ) x‖ ≤ D * B :=
      (inverse_power_bound A B N derivatives x).trans_eq (mul_assoc _ _ _).symm
    calc
      _ ≤ (2 * ‖x‖) ^ N * ‖𝓕⁻ (A : Freq8 → ℂ) x‖ := by gcongr; linarith
      _ = (2 : ℝ) ^ N * (‖x‖ ^ N * ‖𝓕⁻ (A : Freq8 → ℂ) x‖) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (leading_bound.trans (mul_le_mul_of_nonneg_right (le_max_right 1 D) nonnegative_B)) (by positivity)

theorem symbol_inverse_weighted_L1 (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : SchwartzMap Freq8 ℂ)
    (B : ℝ), 0 ≤ B → (∀ j : ℕ, j ≤ n + 9 → (∫ ξ, ‖iteratedFDeriv ℝ j (A : Freq8 → ℂ) ξ‖) ≤ B) →
    (∫ x, (1 + ‖x‖) ^ n * ‖𝓕⁻ (A : Freq8 → ℂ) x‖) ≤ C * B := by
  let weight (x : Freq8) := ((1 + ‖x‖) ^ (9 : ℕ))⁻¹
  have integrable_weight : Integrable weight := by
    have dimension : Module.finrank ℝ Freq8 = 8 := by simp [Freq8, finrank_euclideanSpace]
    have decay := integrable_one_add_norm (μ := (volume : Measure Freq8)) (r := 9) (by rw [dimension]; norm_num)
    refine decay.congr (Eventually.of_forall fun x => ?_)
    change (1 + ‖x‖) ^ (-(9 : ℝ)) = ((1 + ‖x‖) ^ (9 : ℕ))⁻¹
    rw [Real.rpow_neg (by positivity)]
    norm_num
  obtain ⟨K, nonnegative_K, decay⟩ := symbol_inverse_decay (n + 9)
  have nonnegative_integral : 0 ≤ ∫ x, weight x := integral_nonneg (fun _ => by dsimp only [weight]; positivity)
  refine ⟨K * (∫ x, weight x), mul_nonneg nonnegative_K nonnegative_integral, fun A B nonnegative_B derivatives => ?_⟩
  let weighted (x : Freq8) := (1 + ‖x‖) ^ n * ‖𝓕⁻ (A : Freq8 → ℂ) x‖
  have majorized (x : Freq8) : weighted x ≤ (K * B) * weight x := by
    dsimp only [weight]
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [weighted, pow_add, mul_right_comm _ (‖𝓕⁻ (A : Freq8 → ℂ) x‖)] using
      decay A B nonnegative_B derivatives x
  have integrable_weighted : Integrable weighted := by
    let inverse : SchwartzMap Freq8 ℂ := (fourierCLE ℂ (SchwartzMap Freq8 ℂ)).symm A
    have pointwise : (inverse : Freq8 → ℂ) = 𝓕⁻ (A : Freq8 → ℂ) := SchwartzMap.fourierInv_coe A
    have continuous_weighted : Continuous weighted := by
      have continuous_power : Continuous (fun x : Freq8 => (1 + ‖x‖) ^ n) := by fun_prop
      convert continuous_power.mul inverse.continuous.norm using 1
      funext x
      simp only [weighted, Pi.mul_apply, pointwise]
    refine (integrable_weight.const_mul (K * B)).mono' continuous_weighted.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ weighted x by dsimp only [weighted]; positivity)]
    exact majorized x
  exact (integral_mono integrable_weighted (integrable_weight.const_mul _) majorized).trans_eq (by rw [integral_const_mul]; ring)

end AnalysisFormalization.A02.FrequencySplit
