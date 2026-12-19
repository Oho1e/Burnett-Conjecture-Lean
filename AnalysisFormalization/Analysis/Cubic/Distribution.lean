module

public import AnalysisFormalization.Analysis.IBP.CompactIBP
public import AnalysisFormalization.Analysis.Cubic.FrequencyBounds
public import AnalysisFormalization.Analysis.Sobolev.TestJet

@[expose] public section

/-! # Distributional limits of an explicit cubic product -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped ContDiff Topology BigOperators

namespace AnalysisFormalization.CubicDistribution

open CubicExplicit CubicFrequencies
open X02.CompactIBP (cosine_integral_bound)

theorem test_integral_bound {φ F : Space → ℝ} (hφ : Continuous φ)
    (hcφ : HasCompactSupport φ) (hF : Continuous F)
    {C : ℝ} (h : ∀ x, |F x| ≤ C) :
    |∫ x, φ x * F x| ≤ C * (∫ x, |φ x|) := by
  have product : Integrable (fun x => φ x * F x) :=
    (hφ.mul hF).integrable_of_hasCompactSupport hcφ.mul_right
  have testAbs : Integrable (fun x : Space => |φ x|) :=
    (hφ.integrable_of_hasCompactSupport hcφ).abs
  calc
    _ ≤ ∫ x, ‖φ x * F x‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => φ x * F x)
    _ ≤ ∫ x, C * |φ x| := by
      apply integral_mono product.norm (testAbs.const_mul C)
      intro x
      change ‖φ x * F x‖ ≤ C * |φ x|
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm C]
      exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

theorem mode_integral_tendsto_zero (φ : X02.SobolevTestJet.D) (i : Mode) :
    Tendsto (fun n => ∫ x : Space, (φ : Space → ℝ) x * Real.cos (phase n i x))
      atTop (𝓝 0) := by
  let A : ℝ := ∫ x : Space, |fderiv ℝ (φ : Space → ℝ) x (basis 0)|
  have nonneg : 0 ≤ A := integral_nonneg (fun _ => abs_nonneg _)
  have decay : ∀ᶠ n in atTop,
      ‖∫ x : Space, (φ : Space → ℝ) x * Real.cos (phase n i x)‖ ≤ A / (2 * N n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have bound := cosine_integral_bound φ.property.1 φ.property.2 (phase n i) (basis 0)
      (phase_time_ne_zero_of_two_le n hn i)
    rw [Real.norm_eq_abs]
    exact bound.trans (div_le_div_of_nonneg_left nonneg (mul_pos (by norm_num) (N_pos n))
      (phase_time_abs_lower_of_two_le n hn i))
  refine squeeze_zero_norm' decay ?_
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    tendsto_inv_N_zero.const_mul (A / 2)

theorem remainder_smooth (n : ℕ) :
    ContDiff ℝ ∞ (cubicRemainder ((N n)^2) (N n)) := by
  unfold cubicRemainder
  fun_prop

theorem remainder_integral_tendsto_zero (φ : X02.SobolevTestJet.D) :
    Tendsto (fun n => ∫ x : Space, (φ : Space → ℝ) x * cubicRemainder ((N n)^2) (N n) x)
      atTop (𝓝 0) := by
  let A : ℝ := ∫ x : Space, |(φ : Space → ℝ) x|
  have decay (n : ℕ) :
      ‖∫ x : Space, (φ : Space → ℝ) x * cubicRemainder ((N n)^2) (N n) x‖ ≤ (2 / N n) * A := by
    simpa only [Real.norm_eq_abs] using test_integral_bound φ.property.1.continuous
      φ.property.2 (remainder_smooth n).continuous (cubicRemainder_sequence_abs_le n)
  refine squeeze_zero_norm decay ?_
  simpa only [div_eq_mul_inv, zero_mul, mul_zero] using
    (tendsto_inv_N_zero.const_mul 2).mul_const A

theorem mode_integrable (φ : X02.SobolevTestJet.D) (n : ℕ) (i : Mode) :
    Integrable (fun x : Space => (φ : Space → ℝ) x * Real.cos (phase n i x)) :=
  (φ.property.1.continuous.mul
    (Real.continuous_cos.comp (phase n i).continuous)).integrable_of_hasCompactSupport
    φ.property.2.mul_right

theorem oscillation_integrable (φ : X02.SobolevTestJet.D) (n : ℕ) :
    Integrable (fun x : Space => (φ : Space → ℝ) x * oscillation n x) := by
  have continuous : Continuous (oscillation n) := by
    unfold oscillation
    fun_prop
  exact (φ.property.1.continuous.mul continuous).integrable_of_hasCompactSupport φ.property.2.mul_right

theorem remainder_integrable (φ : X02.SobolevTestJet.D) (n : ℕ) :
    Integrable (fun x : Space => (φ : Space → ℝ) x * cubicRemainder ((N n)^2) (N n) x) :=
  (φ.property.1.continuous.mul (remainder_smooth n).continuous).integrable_of_hasCompactSupport
    φ.property.2.mul_right

theorem oscillation_integral_eq_sum (φ : X02.SobolevTestJet.D) (n : ℕ) :
    (∫ x : Space, (φ : Space → ℝ) x * oscillation n x) =
      ∑ i : Mode, coefficient i * (∫ x : Space, (φ : Space → ℝ) x * Real.cos (phase n i x)) := by
  let term (i : Mode) (x : Space) := coefficient i * ((φ : Space → ℝ) x * Real.cos (phase n i x))
  have termIntegrable (i : Mode) : Integrable (term i) :=
    (mode_integrable φ n i).const_mul (coefficient i)
  calc
    _ = ∫ x : Space, ∑ i : Mode, term i x := by
      congr 1
      funext x
      simp only [oscillation, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold term
      ring
    _ = ∑ i : Mode, ∫ x, term i x := integral_finsetSum _ (fun i _ => termIntegrable i)
    _ = _ := Finset.sum_congr rfl (fun i _ => integral_const_mul _ _)

theorem oscillation_integral_tendsto_zero (φ : X02.SobolevTestJet.D) :
    Tendsto (fun n => ∫ x : Space, (φ : Space → ℝ) x * oscillation n x) atTop (𝓝 0) := by
  simp_rw [oscillation_integral_eq_sum]
  have each (i : Mode) : Tendsto
      (fun n => coefficient i * (∫ x : Space, (φ : Space → ℝ) x * Real.cos (phase n i x)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (mode_integral_tendsto_zero φ i).const_mul (coefficient i)
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => each i)

theorem cubic_test_integrand_eq (φ : X02.SobolevTestJet.D) (n : ℕ) :
    (fun x : Space => (φ : Space → ℝ) x *
      (nullForm (fSequence n) (wSequence n) x * D 0 (fSequence n) x)) =
    fun x => (-(1 / 4) : ℝ) * (φ : Space → ℝ) x +
      (φ : Space → ℝ) x * oscillation n x +
      (φ : Space → ℝ) x * cubicRemainder ((N n)^2) (N n) x := by
  funext x
  rw [cubicSequence_eq_constant_oscillation_remainder]
  ring

theorem cubic_integrable (φ : X02.SobolevTestJet.D) (n : ℕ) :
    Integrable (fun x : Space => (φ : Space → ℝ) x *
      (nullForm (fSequence n) (wSequence n) x * D 0 (fSequence n) x)) := by
  rw [cubic_test_integrand_eq]
  have test : Integrable (φ : Space → ℝ) :=
    φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2
  exact (((test.const_mul (-(1 / 4) : ℝ)).add (oscillation_integrable φ n)).add
    (remainder_integrable φ n))

theorem cubic_integral_eq_parts (φ : X02.SobolevTestJet.D) (n : ℕ) :
    (∫ x : Space, (φ : Space → ℝ) x *
      (nullForm (fSequence n) (wSequence n) x * D 0 (fSequence n) x)) =
      (-(1 / 4) : ℝ) * (∫ x : Space, (φ : Space → ℝ) x) +
        (∫ x : Space, (φ : Space → ℝ) x * oscillation n x) +
        (∫ x : Space, (φ : Space → ℝ) x * cubicRemainder ((N n)^2) (N n) x) := by
  have test : Integrable (φ : Space → ℝ) :=
    φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2
  have constantTerm := test.const_mul (-(1 / 4) : ℝ)
  have oscillatoryTerm := oscillation_integrable φ n
  have remainderTerm := remainder_integrable φ n
  have addRemainder := integral_add (constantTerm.add oscillatoryTerm) remainderTerm
  simp only [Pi.add_apply] at addRemainder
  rw [cubic_test_integrand_eq, addRemainder, integral_add constantTerm oscillatoryTerm, integral_const_mul]

theorem cubic_integral_tendsto (φ : X02.SobolevTestJet.D) :
    Tendsto (fun n => ∫ x : Space, (φ : Space → ℝ) x *
      (nullForm (fSequence n) (wSequence n) x * D 0 (fSequence n) x))
      atTop (𝓝 ((-(1 / 4) : ℝ) * (∫ x : Space, (φ : Space → ℝ) x))) := by
  let constantTerm := (-(1 / 4) : ℝ) * (∫ x : Space, (φ : Space → ℝ) x)
  have constantLimit : Tendsto (fun _ : ℕ => constantTerm) atTop (𝓝 constantTerm) :=
    tendsto_const_nhds
  simp_rw [cubic_integral_eq_parts]
  simpa only [add_zero] using
    (constantLimit.add (oscillation_integral_tendsto_zero φ)).add (remainder_integral_tendsto_zero φ)

end AnalysisFormalization.CubicDistribution
