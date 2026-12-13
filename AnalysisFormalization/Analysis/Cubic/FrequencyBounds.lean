import AnalysisFormalization.Analysis.Cubic.Explicit
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # Frequencies of a finite cosine expansion -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.CubicFrequencies

open scoped BigOperators Topology
open Filter CubicExplicit

abbrev Mode := Fin 7

def phase (n : ℕ) (i : Mode) : Space →L[ℝ] ℝ :=
  if i = 0 then (2 * N n) • v else
  if i = 1 then (4 * N n) • v else
  if i = 2 then (2 * (N n)^2) • u else
  if i = 3 then (2 * N n) • v + (2 * (N n)^2) • u else
  if i = 4 then (2 * N n) • v - (2 * (N n)^2) • u else
  if i = 5 then (4 * N n) • v + (2 * (N n)^2) • u else
    (4 * N n) • v - (2 * (N n)^2) • u

def coefficient (i : Mode) : ℝ :=
  if i.val = 0 then -(1 / 2) else
  if i.val = 5 then -(1 / 8) else
  if i.val = 6 then -(1 / 8) else -(1 / 4)

def oscillation (n : ℕ) (x : Space) : ℝ :=
  ∑ i : Mode, coefficient i * Real.cos (phase n i x)

theorem sum_abs_coefficients : (∑ i : Mode, |coefficient i|) = 7 / 4 := by
  norm_num [coefficient, Fin.sum_univ_succ, Fin.reduceEq, Fin.reduceSucc, Fin.reduceFinMk]

theorem phase_time_abs_lower (n : ℕ) (hN : 3 ≤ N n) (i : Mode) :
    2 * N n ≤ |phase n i (basis 0)| := by
  have quadratic : 3 * N n ≤ (N n)^2 := by
    nlinarith [mul_nonneg (N_pos n).le (sub_nonneg.mpr hN)]
  fin_cases i <;>
    simp [phase, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, smul_eq_mul, abs_of_pos (N_pos n)]
  all_goals
    first
    | nlinarith [quadratic]
    | rw [abs_of_nonneg (by nlinarith [quadratic])]; nlinarith [quadratic]
    | rw [abs_of_nonpos (by nlinarith [quadratic])]; nlinarith [quadratic]

theorem phase_time_ne_zero (n : ℕ) (hN : 3 ≤ N n) (i : Mode) :
    phase n i (basis 0) ≠ 0 := by
  have lower : 0 < |phase n i (basis 0)| :=
    (mul_pos (by norm_num) (N_pos n)).trans_le (phase_time_abs_lower n hN i)
  exact abs_pos.mp lower

theorem N_ge_three (n : ℕ) (hn : 2 ≤ n) : 3 ≤ N n := by
  have lower : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold N
  linarith

theorem phase_time_abs_lower_of_two_le (n : ℕ) (hn : 2 ≤ n) (i : Mode) :
    2 * N n ≤ |phase n i (basis 0)| :=
  phase_time_abs_lower n (N_ge_three n hn) i

theorem phase_time_ne_zero_of_two_le (n : ℕ) (hn : 2 ≤ n) (i : Mode) :
    phase n i (basis 0) ≠ 0 :=
  phase_time_ne_zero n (N_ge_three n hn) i

theorem cubicMain_eq_oscillation (n : ℕ) (x : Space) :
    cubicMain ((N n)^2) (N n) x = -(1 / 4) + oscillation n x := by
  have identity := seven_modes (N n * v x) ((N n)^2 * u x)
  simp only [u_apply, v_apply, mul_assoc] at identity
  simp [cubicMain, oscillation, phase, coefficient, Fin.sum_univ_succ,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, smul_eq_mul, mul_assoc, Fin.reduceEq, Fin.reduceSucc]
  nlinarith only [identity]

theorem cubicSequence_eq_constant_oscillation_remainder (n : ℕ) (x : Space) :
    nullForm (fSequence n) (wSequence n) x * D 0 (fSequence n) x =
      -(1 / 4) + oscillation n x + cubicRemainder ((N n)^2) (N n) x := by
  rw [cubicSequence_decomposition, cubicMain_eq_oscillation]

theorem tendsto_N_atTop : Tendsto N atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  obtain ⟨m, hm⟩ := exists_nat_gt b
  refine ⟨m, fun n hn => ?_⟩
  have lower : (m : ℝ) ≤ n := by exact_mod_cast hn
  unfold N
  linarith

theorem tendsto_inv_N_zero : Tendsto (fun n => (N n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_N_atTop

theorem fSequence_abs_le_inv_N (n : ℕ) (x : Space) :
    |fSequence n x| ≤ (N n)⁻¹ := by
  calc
    _ ≤ ((N n)^2)⁻¹ := fSequence_abs_le n x
    _ = (N n)⁻¹ * (N n)⁻¹ := by rw [← inv_pow, pow_two]
    _ ≤ (N n)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (N_ge_one n))
        (inv_nonneg.mpr (N_pos n).le)
    _ = _ := mul_one _

theorem wSequence_abs_le_inv_N (n : ℕ) (x : Space) :
    |wSequence n x| ≤ (N n)⁻¹ := by
  calc
    _ ≤ (2 * N n)⁻¹ := wSequence_abs_le n x
    _ = 2⁻¹ * (N n)⁻¹ := mul_inv _ _
    _ ≤ 1 * (N n)⁻¹ := mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr (N_pos n).le)
    _ = _ := one_mul _

private theorem uniform_limit_of_inv_bound (g : ℕ → Space → ℝ)
    (bound : ∀ n x, |g n x| ≤ (N n)⁻¹) : TendstoUniformly g (fun _ => 0) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [tendsto_inv_N_zero.eventually (Iio_mem_nhds hε)] with n hn
  intro x
  simpa only [dist_zero_left, Real.norm_eq_abs] using (bound n x).trans_lt hn

theorem tendstoUniformly_fSequence : TendstoUniformly fSequence (fun _ => 0) atTop :=
  uniform_limit_of_inv_bound fSequence fSequence_abs_le_inv_N

theorem tendstoUniformly_wSequence : TendstoUniformly wSequence (fun _ => 0) atTop :=
  uniform_limit_of_inv_bound wSequence wSequence_abs_le_inv_N

end AnalysisFormalization.CubicFrequencies
