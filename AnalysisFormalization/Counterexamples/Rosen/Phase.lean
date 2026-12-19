module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # The two-scale phase and its oscillatory primitive -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.RosenMultiscale

open Filter Set Metric
open scoped Topology ContDiff

def scaledSine (frequency u : ℝ) : ℝ := Real.sin (frequency * u) / frequency

def phase (slow fast u : ℝ) : ℝ := scaledSine slow u + scaledSine fast u

def oscillationPrimitive (slow fast u : ℝ) : ℝ :=
  scaledSine (2 * slow) u / 2 + scaledSine (2 * fast) u / 2 +
    scaledSine (slow - fast) u + scaledSine (slow + fast) u

theorem scaledSine_hasDerivAt (frequency u : ℝ) (hne : frequency ≠ 0) :
    HasDerivAt (scaledSine frequency) (Real.cos (frequency * u)) u := by
  have linear : HasDerivAt (fun v : ℝ => frequency * v) frequency u := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul frequency
  have sine : HasDerivAt (fun v => Real.sin (frequency * v)) (Real.cos (frequency * u) * frequency) u :=
    (Real.hasDerivAt_sin (frequency * u)).comp u linear
  have quotient := sine.div_const frequency
  rw [mul_div_cancel_right₀ _ hne] at quotient
  exact quotient

theorem phase_hasDerivAt (slow fast u : ℝ) (hslow : slow ≠ 0) (hfast : fast ≠ 0) :
    HasDerivAt (phase slow fast) (Real.cos (slow * u) + Real.cos (fast * u)) u :=
  (scaledSine_hasDerivAt slow u hslow).add (scaledSine_hasDerivAt fast u hfast)

theorem oscillationPrimitive_hasDerivAt (slow fast u : ℝ)
    (hslow : 0 < slow) (hfast : 2 * slow ≤ fast) :
    HasDerivAt (oscillationPrimitive slow fast) ((deriv (phase slow fast) u) ^ 2 - 1) u := by
  have fast_pos : 0 < fast := by linarith
  have first := (scaledSine_hasDerivAt (2 * slow) u (by positivity)).div_const 2
  have second := (scaledSine_hasDerivAt (2 * fast) u (by positivity)).div_const 2
  have difference := scaledSine_hasDerivAt (slow - fast) u (by linarith)
  have sum := scaledSine_hasDerivAt (slow + fast) u (by linarith)
  have primitive : HasDerivAt (oscillationPrimitive slow fast)
      (Real.cos ((2 * slow) * u) / 2 + Real.cos ((2 * fast) * u) / 2 +
        Real.cos ((slow - fast) * u) + Real.cos ((slow + fast) * u)) u :=
    (((first.add second).add difference).add sum)
  have coefficient :
      Real.cos ((2 * slow) * u) / 2 + Real.cos ((2 * fast) * u) / 2 +
        Real.cos ((slow - fast) * u) + Real.cos ((slow + fast) * u) =
      (deriv (phase slow fast) u) ^ 2 - 1 := by
    rw [(phase_hasDerivAt slow fast u hslow.ne' fast_pos.ne').deriv,
      show (2 * slow) * u = 2 * (slow * u) by ring,
      show (2 * fast) * u = 2 * (fast * u) by ring,
      sub_mul, add_mul, Real.cos_sub, Real.cos_add, Real.cos_two_mul, Real.cos_two_mul]
    ring
  rwa [coefficient] at primitive

theorem abs_scaledSine_le (frequency u : ℝ) : |scaledSine frequency u| ≤ 1 / |frequency| := by
  rw [scaledSine, abs_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)

theorem abs_oscillationPrimitive_le (slow fast u : ℝ)
    (hslow : 0 < slow) (hfast : 2 * slow ≤ fast) :
    |oscillationPrimitive slow fast u| ≤ 3 / slow := by
  have fast_pos : 0 < fast := by linarith
  have bound (frequency : ℝ) (large : slow ≤ |frequency|) : |scaledSine frequency u| ≤ 1 / slow :=
    (abs_scaledSine_le frequency u).trans (one_div_le_one_div_of_le hslow large)
  have first : |scaledSine (2 * slow) u| ≤ 1 / slow := bound _ (by
    rw [abs_of_pos (show 0 < 2 * slow by positivity)]
    linarith)
  have second : |scaledSine (2 * fast) u| ≤ 1 / slow := bound _ (by
    rw [abs_of_pos (show 0 < 2 * fast by positivity)]
    linarith)
  have difference : |scaledSine (slow - fast) u| ≤ 1 / slow := bound _ (by
    rw [abs_of_neg (show slow - fast < 0 by linarith)]
    linarith)
  have sum : |scaledSine (slow + fast) u| ≤ 1 / slow := bound _ (by
    rw [abs_of_pos (show 0 < slow + fast by positivity)]
    linarith)
  let x := scaledSine (2 * slow) u / 2
  let y := scaledSine (2 * fast) u / 2
  let z := scaledSine (slow - fast) u
  let w := scaledSine (slow + fast) u
  change |x + y + z + w| ≤ 3 / slow
  calc
    _ ≤ |x + y + z| + |w| := abs_add_le _ _
    _ ≤ |x + y| + |z| + |w| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |x| + |y| + |z| + |w| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ 3 / slow := by
      dsimp only [x, y, z, w]
      rw [abs_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [div_eq_mul_inv, one_mul] at first second difference sum ⊢
      linarith

theorem two_mul_le_exp_of_nonneg (a : ℝ) (ha : 0 ≤ a) : 2 * a ≤ Real.exp a := by
  have linear := Real.add_one_le_exp (a / 2)
  have square := mul_le_mul linear linear (show 0 ≤ a / 2 + 1 by positivity) (Real.exp_pos _).le
  rw [← Real.exp_add, show a / 2 + a / 2 = a by ring] at square
  nlinarith [sq_nonneg (a / 2 - 1)]

theorem exp_phase_primitive_bound (a u : ℝ) (ha : 0 < a) :
    |oscillationPrimitive a (Real.exp a) u| ≤ 3 / a :=
  abs_oscillationPrimitive_le a (Real.exp a) u ha (two_mul_le_exp_of_nonneg a ha.le)

theorem exp_phase_deriv_sq_mem_Icc (a u : ℝ) (ha : 0 < a) :
    (deriv (phase a (Real.exp a)) u) ^ 2 ∈ Icc (0 : ℝ) 4 := by
  rw [(phase_hasDerivAt a (Real.exp a) u ha.ne' (Real.exp_pos a).ne').deriv]
  let d := Real.cos (a * u) + Real.cos (Real.exp a * u)
  change d ^ 2 ∈ Icc (0 : ℝ) 4
  have abs_bound : |d| ≤ 2 := (abs_add_le _ _).trans (by
    linarith [Real.abs_cos_le_one (a * u), Real.abs_cos_le_one (Real.exp a * u)])
  have bound : |d| ^ 2 ≤ (2 : ℝ) ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr abs_bound
  exact ⟨sq_nonneg _, by simpa only [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using bound⟩

theorem abs_intervalIntegral_phase_deriv_sq_sub_one (a left right : ℝ) (ha : 0 < a) :
    |∫ u in left..right, (deriv (phase a (Real.exp a)) u) ^ 2 - 1| ≤ 6 / a := by
  have continuous_q : Continuous (fun u => (deriv (phase a (Real.exp a)) u) ^ 2 - 1) := by
    simp_rw [(phase_hasDerivAt a (Real.exp a) _ ha.ne' (Real.exp_pos a).ne').deriv]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ =>
    oscillationPrimitive_hasDerivAt a (Real.exp a) u ha (two_mul_le_exp_of_nonneg a ha.le))
    (continuous_q.intervalIntegrable left right)]
  calc
    _ ≤ |oscillationPrimitive a (Real.exp a) right| + |oscillationPrimitive a (Real.exp a) left| := abs_sub _ _
    _ ≤ 3 / a + 3 / a := add_le_add
      (exp_phase_primitive_bound a right ha) (exp_phase_primitive_bound a left ha)
    _ = 6 / a := by ring

private theorem squaredPhase_continuous (a : ℝ) (ha : 0 < a) :
    Continuous (fun u => (deriv (phase a (Real.exp a)) u) ^ 2) := by
  simp_rw [(phase_hasDerivAt a (Real.exp a) _ ha.ne' (Real.exp_pos a).ne').deriv]
  fun_prop

private theorem centeredPhase_continuous (a : ℝ) (ha : 0 < a) :
    Continuous (fun u => (deriv (phase a (Real.exp a)) u) ^ 2 - 1) :=
  (squaredPhase_continuous a ha).sub continuous_const

theorem abs_intervalIntegral_weighted_phase_deriv_sq_sub_one
    (a left right : ℝ) (ha : 0 < a) (hab : left ≤ right)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) :
    |∫ u in left..right, φ u * ((deriv (phase a (Real.exp a)) u) ^ 2 - 1)| ≤
      (3 / a) * (|φ right| + |φ left| + ∫ u in left..right, |deriv φ u|) := by
  let P := oscillationPrimitive a (Real.exp a)
  let q (u : ℝ) := (deriv (phase a (Real.exp a)) u) ^ 2 - 1
  have primitive (u : ℝ) : HasDerivAt P (q u) u :=
    oscillationPrimitive_hasDerivAt a (Real.exp a) u ha (two_mul_le_exp_of_nonneg a ha.le)
  have continuous_P : Continuous P := continuous_iff_continuousAt.mpr fun u => (primitive u).continuousAt
  have continuous_q : Continuous q := centeredPhase_continuous a ha
  have derivative_continuous := hφ.continuous_deriv_one
  have integration_by_parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hφ.continuous.continuousOn continuous_P.continuousOn
    (fun u _ => (hφ.differentiable_one u).hasDerivAt) (fun u _ => primitive u)
    (derivative_continuous.intervalIntegrable left right) (continuous_q.intervalIntegrable left right)
  have product_bound (u t : ℝ) : |t * P u| ≤ (3 / a) * |t| := by
    rw [abs_mul, mul_comm (3 / a)]
    exact mul_le_mul_of_nonneg_left (exp_phase_primitive_bound a u ha) (abs_nonneg t)
  have integral_bound : |∫ u in left..right, deriv φ u * P u| ≤
      (3 / a) * ∫ u in left..right, |deriv φ u| := by
    have continuous_bound : Continuous (fun u : ℝ => (3 / a) * |deriv φ u|) :=
      continuous_const.mul derivative_continuous.abs
    calc
      _ ≤ ∫ u in left..right, |deriv φ u * P u| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := fun u => deriv φ u * P u) hab
      _ ≤ ∫ u in left..right, (3 / a) * |deriv φ u| :=
        intervalIntegral.integral_mono_on hab
          ((derivative_continuous.mul continuous_P).abs.intervalIntegrable _ _)
          (continuous_bound.intervalIntegrable _ _) (fun u _ => product_bound u (deriv φ u))
      _ = _ := intervalIntegral.integral_const_mul (3 / a) _
  change |∫ u in left..right, φ u * q u| ≤ _
  rw [integration_by_parts]
  calc
    _ ≤ |φ right * P right| + |φ left * P left| + |∫ u in left..right, deriv φ u * P u| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (3 / a) * |φ right| + (3 / a) * |φ left| +
          (3 / a) * (∫ u in left..right, |deriv φ u|) :=
      add_le_add (add_le_add (product_bound right (φ right)) (product_bound left (φ left))) integral_bound
    _ = _ := by ring

theorem tendsto_weighted_phase_deriv_sq_sub_one
    (left right : ℝ) (hab : left ≤ right) (φ : ℕ → ℝ → ℝ)
    (hφ : ∀ n, ContDiff ℝ 1 (φ n)) (C : ℝ)
    (hC : ∀ n, |φ n right| + |φ n left| + ∫ u in left..right, |deriv (φ n) u| ≤ C) :
    Tendsto (fun n : ℕ =>
      ∫ u in left..right, φ n u *
        ((deriv (phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))) u) ^ 2 - 1)) atTop (𝓝 0) := by
  apply squeeze_zero_norm
  · intro n
    simp only [Real.norm_eq_abs]
    have positive : 0 < (n : ℝ) + 1 := by positivity
    exact (abs_intervalIntegral_weighted_phase_deriv_sq_sub_one ((n : ℝ) + 1) left right positive
      hab (φ n) (hφ n)).trans (mul_le_mul_of_nonneg_left (hC n) (by positivity))
  · have decay := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 : ℝ)).mul_const C
    simpa only [div_eq_mul_inv, one_mul, mul_zero, zero_mul] using decay

theorem phase_second_deriv (a b u : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    deriv (deriv (phase a b)) u = -(a * Real.sin (a * u) + b * Real.sin (b * u)) := by
  have first_deriv : deriv (phase a b) = fun v => Real.cos (a * v) + Real.cos (b * v) :=
    funext fun v => (phase_hasDerivAt a b v ha hb).deriv
  rw [first_deriv]
  have cosine (c : ℝ) : HasDerivAt (fun v : ℝ => Real.cos (c * v)) (-Real.sin (c * u) * c) u := by
    have linear : HasDerivAt (fun v : ℝ => c * v) c u := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul c
    exact (Real.hasDerivAt_cos (c * u)).comp u linear
  have sum : HasDerivAt (fun v => Real.cos (a * v) + Real.cos (b * v))
      (-Real.sin (a * u) * a + -Real.sin (b * u) * b) u := (cosine a).add (cosine b)
  rw [sum.deriv]
  ring

theorem phase_lower_at_slow_peak (a b : ℝ) (ha : 0 < a) (hab : 2 * a ≤ b) :
    1 / (2 * a) ≤ phase a b (Real.pi / (2 * a)) := by
  have twice : 0 < 2 * a := by positivity
  have hb : 0 < b := twice.trans_le hab
  have angle : a * (Real.pi / (2 * a)) = Real.pi / 2 := by field_simp [ha.ne']
  have lower : -(1 / b) ≤ Real.sin (b * (Real.pi / (2 * a))) / b := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (Real.neg_one_le_sin _) hb.le
  calc
    _ = 1 / a - 1 / (2 * a) := by
      field_simp [ha.ne']
      ring
    _ ≤ 1 / a - 1 / b := sub_le_sub_left (one_div_le_one_div_of_le twice hab) _
    _ = 1 / a + -(1 / b) := by ring
    _ ≤ 1 / a + Real.sin (b * (Real.pi / (2 * a))) / b := add_le_add le_rfl lower
    _ = _ := by simp only [phase, scaledSine, angle, Real.sin_pi_div_two]

theorem abs_phase_second_deriv_lower_at_fast_peak (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    b ≤ |deriv (deriv (phase a b)) (Real.pi / (2 * b))| := by
  have hb : 0 < b := ha.trans_le hab
  have angle : b * (Real.pi / (2 * b)) = Real.pi / 2 := by field_simp [hb.ne']
  have slow_angle : a * (Real.pi / (2 * b)) ≤ Real.pi := by
    have h := mul_le_mul_of_nonneg_right hab (by positivity : 0 ≤ Real.pi / (2 * b))
    rw [angle] at h
    linarith [Real.pi_pos]
  have slow_pos : 0 ≤ a * Real.sin (a * (Real.pi / (2 * b))) :=
    mul_nonneg ha.le (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) slow_angle)
  rw [phase_second_deriv a b _ ha.ne' hb.ne', angle, Real.sin_pi_div_two, mul_one, abs_neg,
    abs_of_nonneg (add_nonneg slow_pos hb.le)]
  linarith

theorem exp_phase_peak_bounds (a : ℝ) (ha : 0 < a) :
    1 / (2 * a) ≤ phase a (Real.exp a) (Real.pi / (2 * a)) ∧
    Real.exp a ≤ |deriv (deriv (phase a (Real.exp a))) (Real.pi / (2 * Real.exp a))| := by
  have bound := two_mul_le_exp_of_nonneg a ha.le
  exact ⟨phase_lower_at_slow_peak a (Real.exp a) ha bound,
    abs_phase_second_deriv_lower_at_fast_peak a (Real.exp a) ha (by linarith)⟩

def odeField (q : ℝ → ℝ) (t : ℝ) (state : ℝ × ℝ) : ℝ × ℝ :=
  (2 * state.2, -(q t * state.1) / 2)

theorem odeField_lipschitz (q : ℝ → ℝ) (t : ℝ) (hq : q t ∈ Icc (0 : ℝ) 4) :
    LipschitzWith 2 (odeField q t) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  have abs_q : |q t| ≤ 4 := by rw [abs_of_nonneg hq.1]; exact hq.2
  have first : |x.1 - y.1| ≤ max |x.1 - y.1| |x.2 - y.2| := le_max_left _ _
  have second : |x.2 - y.2| ≤ max |x.1 - y.1| |x.2 - y.2| := le_max_right _ _
  simp only [odeField, Prod.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
  apply max_le
  · rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left second (by norm_num)
  · have factor : -(q t * x.1) / 2 - -(q t * y.1) / 2 = (-(q t) / 2) * (x.1 - y.1) := by ring
    rw [factor, abs_mul, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ 2 * |x.1 - y.1| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left first (by norm_num)

theorem odeField_norm_le (q : ℝ → ℝ) (t : ℝ) (hq : q t ∈ Icc (0 : ℝ) 4)
    (state : ℝ × ℝ) (hs : state ∈ closedBall ((1 : ℝ), (0 : ℝ)) 2) :
    ‖odeField q t state‖ ≤ 6 := by
  rw [mem_closedBall, Prod.dist_eq] at hs
  have first_shifted : |state.1 - 1| ≤ 2 := by
    simpa only [Real.dist_eq] using (le_max_left _ _).trans hs
  have second : |state.2| ≤ 2 := by
    simpa only [Real.dist_eq, sub_zero] using (le_max_right _ _).trans hs
  have first : |state.1| ≤ 3 := by
    calc
      _ = |(state.1 - 1) + 1| := by ring_nf
      _ ≤ |state.1 - 1| + |(1 : ℝ)| := abs_add_le _ _
      _ ≤ 3 := by rw [abs_one]; linarith
  simp only [odeField, Prod.norm_def, Real.norm_eq_abs, abs_div, abs_neg, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hq.1]
  apply max_le
  · linarith
  · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    calc
      _ ≤ 4 * 3 := mul_le_mul hq.2 first (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num

theorem exists_ode_pair (q : ℝ → ℝ) (hcont : Continuous q)
    (hq : ∀ t ∈ Icc (-(1 / 3) : ℝ) (1 / 3), q t ∈ Icc (0 : ℝ) 4) :
    ∃ state : ℝ → ℝ × ℝ, state 0 = (1, 0) ∧
      ∀ t ∈ Icc (-(1 / 3) : ℝ) (1 / 3),
        HasDerivWithinAt state (odeField q t (state t)) (Icc (-(1 / 3)) (1 / 3)) t := by
  let t₀ : Icc (-(1 / 3) : ℝ) (1 / 3) := ⟨0, by constructor <;> norm_num⟩
  have picard : IsPicardLindelof (odeField q) t₀ ((1 : ℝ), (0 : ℝ)) 2 0 6 2 := by
    constructor
    · intro t ht
      exact (odeField_lipschitz q t (hq t ht)).lipschitzOnWith
    · intro state _
      exact (show Continuous (fun t => odeField q t state) from
        continuous_const.prodMk (((hcont.mul continuous_const).neg).div_const 2)).continuousOn
    · intro t ht state hs
      exact odeField_norm_le q t (hq t ht) state hs
    · change 6 * max ((1 / 3 : ℝ) - 0) (0 - (-(1 / 3) : ℝ)) ≤ 2 - 0
      norm_num
  exact picard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private theorem scalar_derivatives_of_ode_pair {q : ℝ → ℝ} {state : ℝ → ℝ × ℝ}
    {S : Set ℝ} (open_S : IsOpen S)
    (ode : ∀ u ∈ S, HasDerivAt state (odeField q u (state u)) u) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun u => (state u).1) (2 * (state t).2) t ∧
      HasDerivAt (deriv (fun u => (state u).1)) (-(q t * (state t).1)) t := by
  have first (u : ℝ) (hu : u ∈ S) : HasDerivAt (fun v => (state v).1) (2 * (state u).2) u := by
    simpa [odeField] using (ode u hu).hasFDerivAt.fst.hasDerivAt
  have velocity : HasDerivAt (fun u => (state u).2) (-(q t * (state t).1) / 2) t := by
    simpa [odeField] using (ode t ht).hasFDerivAt.snd.hasDerivAt
  have second := velocity.const_mul 2
  rw [show 2 * (-(q t * (state t).1) / 2) = -(q t * (state t).1) by ring] at second
  refine ⟨first t ht, second.congr_of_eventuallyEq ?_⟩
  filter_upwards [open_S.mem_nhds ht] with u hu
  exact (first u hu).deriv

theorem exists_scalar_ode_solution (q : ℝ → ℝ) (hcont : Continuous q)
    (hq : ∀ t ∈ Icc (-(1 / 3) : ℝ) (1 / 3), q t ∈ Icc (0 : ℝ) 4) :
    ∃ B : ℝ → ℝ, B 0 = 1 ∧ deriv B 0 = 0 ∧
      ∀ t ∈ Icc (-(1 / 4) : ℝ) (1 / 4),
        ContDiffAt ℝ 2 B t ∧ deriv (deriv B) t = -(q t * B t) := by
  obtain ⟨state, initial, ode⟩ := exists_ode_pair q hcont hq
  let S := Ioo (-(1 / 3) : ℝ) (1 / 3)
  let B := fun t : ℝ => (state t).1
  let V := fun t : ℝ => (state t).2
  have open_S : IsOpen S := isOpen_Ioo
  have actual (t : ℝ) (ht : t ∈ S) : HasDerivAt state (odeField q t (state t)) t :=
    (ode t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have first (t : ℝ) (ht : t ∈ S) : HasDerivAt B (2 * V t) t :=
    (scalar_derivatives_of_ode_pair open_S actual ht).1
  have second (t : ℝ) (ht : t ∈ S) : HasDerivAt (deriv B) (-(q t * B t)) t :=
    (scalar_derivatives_of_ode_pair open_S actual ht).2
  have diff_B : DifferentiableOn ℝ B S := fun t ht =>
    (first t ht).differentiableAt.differentiableWithinAt
  have second_continuous : ContinuousOn (deriv (deriv B)) S :=
    (hcont.continuousOn.mul diff_B.continuousOn).neg.congr fun t ht => (second t ht).deriv
  have C1 : ContDiffOn ℝ 1 (deriv B) S := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) open_S).2
    exact ⟨fun t ht => (second t ht).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr second_continuous⟩
  have C2 : ContDiffOn ℝ 2 B S :=
    (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) open_S).2 ⟨diff_B, by simp, C1⟩
  have zero_mem : (0 : ℝ) ∈ S := by constructor <;> norm_num
  refine ⟨B, congrArg Prod.fst initial, ?_, ?_⟩
  · rw [(first 0 zero_mem).deriv]
    change 2 * (state 0).2 = 0
    rw [initial, mul_zero]
  · intro t ht
    have mem : t ∈ S := ⟨lt_of_lt_of_le (by norm_num) ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
    exact ⟨C2.contDiffAt (open_S.mem_nhds mem), (second t mem).deriv⟩

theorem exists_phase_ode_solution (a : ℝ) (ha : 0 < a) :
    ∃ B : ℝ → ℝ, B 0 = 1 ∧ deriv B 0 = 0 ∧
      ∀ t ∈ Icc (-(1 / 4) : ℝ) (1 / 4),
        ContDiffAt ℝ 2 B t ∧
        deriv (deriv B) t = -((deriv (phase a (Real.exp a)) t) ^ 2 * B t) := by
  apply exists_scalar_ode_solution
  · simp_rw [(phase_hasDerivAt a (Real.exp a) _ ha.ne' (Real.exp_pos a).ne').deriv]
    fun_prop
  · exact fun t _ => exp_phase_deriv_sq_mem_Icc a t ha

private theorem abs_sub_at_zero_le {f d : ℝ → ℝ} {b C : ℝ}
    (hd : ∀ u ∈ Icc 0 b, HasDerivAt f (d u) u)
    (bound : ∀ u ∈ Icc 0 b, |d u| ≤ C) {t : ℝ} (ht : t ∈ Icc 0 b) :
    |f t - f 0| ≤ C * t := by
  simpa only [Real.norm_eq_abs, sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (hd u hu).hasDerivWithinAt)
      (fun u hu => by simpa only [Real.norm_eq_abs] using bound u (Ico_subset_Icc_self hu)) t ht

private theorem antitoneOn_of_hasDerivAt_nonpos
    {S : Set ℝ} {f d : ℝ → ℝ} (convex : Convex ℝ S)
    (hd : ∀ u ∈ S, HasDerivAt f (d u) u) (nonpos : ∀ u ∈ S, d u ≤ 0) :
    AntitoneOn f S := by
  refine antitoneOn_of_deriv_nonpos convex
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
  intro u hu
  rw [(hd u (interior_subset hu)).deriv]
  exact nonpos u (interior_subset hu)

/-- Positivity and uniform derivative bounds on the positive half of the interval. -/
theorem local_ode_solution_bounds (B q : ℝ → ℝ)
    (hB : ∀ u ∈ Icc (0 : ℝ) (1 / 4), ContDiffAt ℝ 2 B u)
    (hBzero : B 0 = 1) (hDzero : deriv B 0 = 0)
    (hq : ∀ u ∈ Icc (0 : ℝ) (1 / 4), q u ∈ Icc (0 : ℝ) 4)
    (hODE : ∀ u ∈ Icc (0 : ℝ) (1 / 4), deriv (deriv B) u = -(q u * B u)) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 4),
      0 < B t ∧ B t ≤ 1 ∧ |deriv B t| ≤ 1 ∧ |deriv (deriv B) t| ≤ 4 := by
  let K := Icc (0 : ℝ) (1 / 4)
  have zero_mem : (0 : ℝ) ∈ K := by norm_num [K]
  have first (u : ℝ) (hu : u ∈ K) : HasDerivAt B (deriv B u) u :=
    ((hB u hu).differentiableAt (by norm_num)).hasDerivAt
  have second (u : ℝ) (hu : u ∈ K) : HasDerivAt (deriv B) (deriv (deriv B) u) u := by
    have C1 : ContDiffAt ℝ 1 (deriv B) u := (hB u hu).derivWithin (by norm_num)
    exact (C1.differentiableAt (by norm_num)).hasDerivAt
  have continuous_B : ContinuousOn B K := fun u hu =>
    (first u hu).continuousAt.continuousWithinAt
  obtain ⟨m, hm, maximum⟩ := isCompact_Icc.exists_isMaxOn ⟨0, zero_mem⟩ continuous_B.abs
  let M := |B m|
  have M_nonneg : 0 ≤ M := abs_nonneg _
  have abs_B (u : ℝ) (hu : u ∈ K) : |B u| ≤ M := isMaxOn_iff.mp maximum u hu
  have abs_second (u : ℝ) (hu : u ∈ K) : |deriv (deriv B) u| ≤ 4 * M := by
    rw [hODE u hu, abs_neg, abs_mul, abs_of_nonneg (hq u hu).1]
    exact mul_le_mul (hq u hu).2 (abs_B u hu) (abs_nonneg _) (by norm_num)
  have abs_first (u : ℝ) (hu : u ∈ K) : |deriv B u| ≤ M := by
    have distance := abs_sub_at_zero_le second abs_second hu
    rw [hDzero, sub_zero] at distance
    exact distance.trans (by nlinarith [mul_nonneg M_nonneg (sub_nonneg.mpr hu.2)])
  have near_initial (u : ℝ) (hu : u ∈ K) : |B u - 1| ≤ M / 4 := by
    have distance := abs_sub_at_zero_le first abs_first hu
    rw [hBzero] at distance
    exact distance.trans (by nlinarith [mul_nonneg M_nonneg (sub_nonneg.mpr hu.2)])
  have M_upper : M ≤ 4 / 3 := by
    have triangle := abs_add_le (B m - 1) (1 : ℝ)
    rw [sub_add_cancel, abs_one] at triangle
    change M ≤ |B m - 1| + 1 at triangle
    linarith [near_initial m hm]
  have positive (u : ℝ) (hu : u ∈ K) : 0 < B u := by
    linarith [(abs_le.mp (near_initial u hu)).1]
  have concave_derivative (u : ℝ) (hu : u ∈ K) : deriv (deriv B) u ≤ 0 := by
    rw [hODE u hu]
    exact neg_nonpos.mpr (mul_nonneg (hq u hu).1 (positive u hu).le)
  have falling_first := antitoneOn_of_hasDerivAt_nonpos (convex_Icc _ _) second concave_derivative
  have first_nonpos (u : ℝ) (hu : u ∈ K) : deriv B u ≤ 0 := by
    simpa only [hDzero] using falling_first zero_mem hu hu.1
  have falling := antitoneOn_of_hasDerivAt_nonpos (convex_Icc _ _) first first_nonpos
  have upper (u : ℝ) (hu : u ∈ K) : B u ≤ 1 := by
    simpa only [hBzero] using falling zero_mem hu hu.1
  have bounded_second (u : ℝ) (hu : u ∈ K) : |deriv (deriv B) u| ≤ 4 := by
    rw [hODE u hu, abs_neg, abs_mul, abs_of_nonneg (hq u hu).1, abs_of_pos (positive u hu)]
    simpa only [mul_one] using mul_le_mul (hq u hu).2 (upper u hu) (positive u hu).le (by norm_num)
  intro t ht
  have distance := abs_sub_at_zero_le second bounded_second ht
  rw [hDzero, sub_zero] at distance
  exact ⟨positive t ht, upper t ht, distance.trans (by linarith [ht.2]), bounded_second t ht⟩

private theorem monotoneOn_of_hasDerivAt_nonneg
    {S : Set ℝ} {f d : ℝ → ℝ} (convex : Convex ℝ S)
    (hd : ∀ u ∈ S, HasDerivAt f (d u) u) (nonneg : ∀ u ∈ S, 0 ≤ d u) :
    MonotoneOn f S := by
  refine monotoneOn_of_deriv_nonneg convex
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
  intro u hu
  simpa only [(hd u (interior_subset hu)).deriv] using nonneg u (interior_subset hu)

/-- Comparison with the cosine of frequency two on the positive half of the interval. -/
theorem local_ode_cos_lower (B q : ℝ → ℝ)
    (hB : ∀ u ∈ Icc (0 : ℝ) (1 / 4), ContDiffAt ℝ 2 B u)
    (hBzero : B 0 = 1) (hDzero : deriv B 0 = 0)
    (hq : ∀ u ∈ Icc (0 : ℝ) (1 / 4), q u ∈ Icc (0 : ℝ) 4)
    (hODE : ∀ u ∈ Icc (0 : ℝ) (1 / 4), deriv (deriv B) u = -(q u * B u)) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 4), 0 < Real.cos (2 * t) ∧ Real.cos (2 * t) ≤ B t := by
  let K := Icc (0 : ℝ) (1 / 4)
  let C := fun t : ℝ => Real.cos (2 * t)
  let D := fun t : ℝ => (-2) * Real.sin (2 * t)
  let W := fun t : ℝ => C t * deriv B t - D t * B t
  have zero_mem : (0 : ℝ) ∈ K := by norm_num [K]
  have bounds := local_ode_solution_bounds B q hB hBzero hDzero hq hODE
  have cos_pos (t : ℝ) (ht : t ∈ K) : 0 < C t := by
    apply Real.cos_pos_of_mem_Ioo
    exact ⟨by linarith [ht.1, Real.one_le_pi_div_two],
      by linarith [ht.2, Real.one_le_pi_div_two]⟩
  have linear (t : ℝ) : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
  have derivative_C (t : ℝ) : HasDerivAt C (D t) t := by
    have h : HasDerivAt C (-Real.sin (2 * t) * 2) t :=
      (Real.hasDerivAt_cos (2 * t)).comp t (linear t)
    rw [show -Real.sin (2 * t) * 2 = D t by dsimp [D]; ring] at h
    exact h
  have derivative_D (t : ℝ) : HasDerivAt D (-(4 * C t)) t := by
    have h : HasDerivAt D ((-2) * (Real.cos (2 * t) * 2)) t :=
      ((Real.hasDerivAt_sin (2 * t)).comp t (linear t)).const_mul (-2)
    rw [show (-2) * (Real.cos (2 * t) * 2) = -(4 * C t) by dsimp [C]; ring] at h
    exact h
  have first (t : ℝ) (ht : t ∈ K) : HasDerivAt B (deriv B t) t :=
    ((hB t ht).differentiableAt (by norm_num)).hasDerivAt
  have second (t : ℝ) (ht : t ∈ K) : HasDerivAt (deriv B) (deriv (deriv B) t) t := by
    have C1 : ContDiffAt ℝ 1 (deriv B) t := (hB t ht).derivWithin (by norm_num)
    exact (C1.differentiableAt (by norm_num)).hasDerivAt
  have derivative_W (t : ℝ) (ht : t ∈ K) : HasDerivAt W ((4 - q t) * C t * B t) t := by
    have h := ((derivative_C t).mul (second t ht)).sub ((derivative_D t).mul (first t ht))
    convert h using 1
    rw [hODE t ht]
    ring
  have monotone_W := monotoneOn_of_hasDerivAt_nonneg (convex_Icc _ _) derivative_W
    (fun t ht => mul_nonneg (mul_nonneg (sub_nonneg.mpr (hq t ht).2) (cos_pos t ht).le)
      (bounds t ht).1.le)
  have W_zero : W 0 = 0 := by simp [W, C, D, hDzero]
  have nonneg_W (t : ℝ) (ht : t ∈ K) : 0 ≤ W t := by
    simpa only [W_zero] using monotone_W zero_mem ht ht.1
  have derivative_ratio (t : ℝ) (ht : t ∈ K) :
      HasDerivAt (fun u => B u / C u) (W t / (C t) ^ 2) t := by
    have h := (first t ht).fun_div (derivative_C t) (cos_pos t ht).ne'
    have numerator : deriv B t * C t - B t * D t = W t := by
      dsimp only [W]
      ring
    rw [numerator] at h
    exact h
  have monotone_ratio := monotoneOn_of_hasDerivAt_nonneg (convex_Icc _ _) derivative_ratio
    (fun t ht => div_nonneg (nonneg_W t ht) (sq_nonneg _))
  intro t ht
  have h : B 0 / C 0 ≤ B t / C t := monotone_ratio zero_mem ht ht.1
  have initial : B 0 / C 0 = 1 := by simp [C, hBzero]
  rw [initial] at h
  exact ⟨cos_pos t ht, by simpa only [one_mul] using (le_div_iff₀ (cos_pos t ht)).mp h⟩

/-- Reflect the coefficient and solution across zero to treat the entire interval. -/
theorem ode_cos_comparison (B q : ℝ → ℝ)
    (hB : ∀ u ∈ Icc (-(1 / 4) : ℝ) (1 / 4), ContDiffAt ℝ 2 B u)
    (hBzero : B 0 = 1) (hDzero : deriv B 0 = 0)
    (hq : ∀ u ∈ Icc (-(1 / 4) : ℝ) (1 / 4), q u ∈ Icc (0 : ℝ) 4)
    (hODE : ∀ u ∈ Icc (-(1 / 4) : ℝ) (1 / 4), deriv (deriv B) u = -(q u * B u)) :
    ∀ t ∈ Icc (-(1 / 4) : ℝ) (1 / 4),
      0 < Real.cos (2 * t) ∧ Real.cos (2 * t) ≤ B t ∧ B t ≤ 1 ∧
        |deriv B t| ≤ 1 ∧ |deriv (deriv B) t| ≤ 4 := by
  intro t ht
  by_cases ht0 : 0 ≤ t
  · have subset : Icc (0 : ℝ) (1 / 4) ⊆ Icc (-(1 / 4) : ℝ) (1 / 4) :=
      Icc_subset_Icc_left (by norm_num)
    have mem : t ∈ Icc (0 : ℝ) (1 / 4) := ⟨ht0, ht.2⟩
    have regular u hu := hB u (subset hu)
    have coefficient u hu := hq u (subset hu)
    have equation u hu := hODE u (subset hu)
    have lower := local_ode_cos_lower B q regular hBzero hDzero coefficient equation t mem
    have bounds := local_ode_solution_bounds B q regular hBzero hDzero coefficient equation t mem
    exact ⟨lower.1, lower.2, bounds.2⟩
  · let Br := fun u : ℝ => B (-u)
    let qr := fun u : ℝ => q (-u)
    have opposite (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (1 / 4)) :
        -u ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have regular (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (1 / 4)) : ContDiffAt ℝ 2 Br u :=
      (hB (-u) (opposite u hu)).comp u contDiffAt_id.neg
    have value_zero : Br 0 = 1 := by simpa [Br] using hBzero
    have first : deriv Br = fun u => -deriv B (-u) := funext (deriv_comp_neg B)
    have first_zero : deriv Br 0 = 0 := by simp [first, hDzero]
    have second : deriv (deriv Br) = fun u => deriv (deriv B) (-u) := by
      rw [first]
      funext u
      rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    have coefficient (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (1 / 4)) : qr u ∈ Icc (0 : ℝ) 4 :=
      hq (-u) (opposite u hu)
    have equation (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (1 / 4)) :
        deriv (deriv Br) u = -(qr u * Br u) := by
      rw [second]
      exact hODE (-u) (opposite u hu)
    have mem : -t ∈ Icc (0 : ℝ) (1 / 4) := ⟨by linarith, by linarith [ht.1]⟩
    have lower := local_ode_cos_lower Br qr regular value_zero first_zero coefficient equation (-t) mem
    have bounds := local_ode_solution_bounds Br qr regular value_zero first_zero coefficient equation (-t) mem
    have same_cos : Real.cos (2 * -t) = Real.cos (2 * t) := by rw [mul_neg, Real.cos_neg]
    exact ⟨by simpa only [same_cos] using lower.1,
      by simpa only [same_cos, Br, neg_neg] using lower.2,
      by simpa only [Br, neg_neg] using bounds.2.1,
      by simpa only [first, neg_neg, abs_neg] using bounds.2.2.1,
      by simpa only [second, neg_neg] using bounds.2.2.2⟩

theorem exists_phase_ode_solution_with_bounds (a : ℝ) (ha : 0 < a) :
    ∃ B : ℝ → ℝ, B 0 = 1 ∧ deriv B 0 = 0 ∧
      ∀ t ∈ Icc (-(1 / 4) : ℝ) (1 / 4),
        ContDiffAt ℝ 2 B t ∧
        deriv (deriv B) t = -((deriv (phase a (Real.exp a)) t) ^ 2 * B t) ∧
        0 < Real.cos (2 * t) ∧ Real.cos (2 * t) ≤ B t ∧ B t ≤ 1 ∧
        |deriv B t| ≤ 1 ∧ |deriv (deriv B) t| ≤ 4 := by
  obtain ⟨B, initial, slope, solution⟩ := exists_phase_ode_solution a ha
  have bounds := ode_cos_comparison B (fun t => (deriv (phase a (Real.exp a)) t) ^ 2)
    (fun t ht => (solution t ht).1) initial slope (fun t _ => exp_phase_deriv_sq_mem_Icc a t ha)
    (fun t ht => (solution t ht).2)
  exact ⟨B, initial, slope, fun t ht => ⟨(solution t ht).1, (solution t ht).2, bounds t ht⟩⟩

/-- Integration against the oscillation uses only the weight's regularity
on the closed interval between the two endpoints. -/
theorem abs_intervalIntegral_local_weighted_phase
    (a l r : ℝ) (ha : 0 < a) (φ dφ : ℝ → ℝ) (M : ℝ)
    (hφ : ∀ u ∈ uIcc l r, HasDerivAt φ (dφ u) u)
    (hdφ : ContinuousOn dφ (uIcc l r)) (hM : ∀ u ∈ uIcc l r, |dφ u| ≤ M) :
    |∫ u in l..r, φ u * ((deriv (phase a (Real.exp a)) u) ^ 2 - 1)| ≤
      (3 / a) * (|φ l| + |φ r| + M * |r - l|) := by
  let P := oscillationPrimitive a (Real.exp a)
  let Q (u : ℝ) := (deriv (phase a (Real.exp a)) u) ^ 2 - 1
  have derivative_P (u : ℝ) : HasDerivAt P (Q u) u :=
    oscillationPrimitive_hasDerivAt a (Real.exp a) u ha (two_mul_le_exp_of_nonneg a ha.le)
  have continuous_P : ContinuousOn P (uIcc l r) := fun u _ =>
    (derivative_P u).continuousAt.continuousWithinAt
  have continuous_φ : ContinuousOn φ (uIcc l r) := fun u hu =>
    (hφ u hu).continuousAt.continuousWithinAt
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    continuous_φ continuous_P (fun u hu => hφ u (Ioo_subset_Icc_self hu)) (fun u _ => derivative_P u)
    hdφ.intervalIntegrable ((centeredPhase_continuous a ha).intervalIntegrable l r)
  have product_bound (u x : ℝ) : |x * P u| ≤ (3 / a) * |x| := by
    rw [abs_mul, mul_comm (3 / a)]
    exact mul_le_mul_of_nonneg_left (exp_phase_primitive_bound a u ha) (abs_nonneg x)
  have remainder : |∫ u in l..r, dφ u * P u| ≤ ((3 / a) * M) * |r - l| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r)
        (C := (3 / a) * M) (f := fun u => dφ u * P u) (fun u hu => by
          rw [Real.norm_eq_abs]
          exact (product_bound u (dφ u)).trans
            (mul_le_mul_of_nonneg_left (hM u (uIoc_subset_uIcc hu)) (by positivity)))
  change |∫ u in l..r, φ u * Q u| ≤ _
  rw [parts]
  calc
    _ ≤ |φ r * P r| + |φ l * P l| + |∫ u in l..r, dφ u * P u| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (3 / a) * |φ r| + (3 / a) * |φ l| + ((3 / a) * M) * |r - l| :=
      add_le_add (add_le_add (product_bound r (φ r)) (product_bound l (φ l))) remainder
    _ = _ := by ring

/-- Quantitative convergence of the solution and its actual first derivative. -/
theorem rosen_solution_c1_error (a : ℝ) (ha : 0 < a) (B : ℝ → ℝ)
    (hB : ∀ u ∈ Icc (-(1 / 4) : ℝ) (1 / 4), ContDiffAt ℝ 2 B u)
    (hBzero : B 0 = 1) (hDzero : deriv B 0 = 0)
    (hODE : ∀ u ∈ Icc (-(1 / 4) : ℝ) (1 / 4), deriv (deriv B) u =
      -((deriv (phase a (Real.exp a)) u) ^ 2 * B u)) :
    ∀ t ∈ Icc (-(1 / 4) : ℝ) (1 / 4),
      |B t - Real.cos t| ≤ 15 / a ∧ |deriv B t - (-Real.sin t)| ≤ 15 / a := by
  let K := Icc (-(1 / 4) : ℝ) (1 / 4)
  let Q (u : ℝ) := (deriv (phase a (Real.exp a)) u) ^ 2 - 1
  let C (u : ℝ) := B u * Real.cos u - deriv B u * Real.sin u
  let S (u : ℝ) := B u * Real.sin u + deriv B u * Real.cos u
  let weightSin (u : ℝ) := B u * Real.sin u
  let weightCos (u : ℝ) := B u * Real.cos u
  let dSin (u : ℝ) := deriv B u * Real.sin u + B u * Real.cos u
  let dCos (u : ℝ) := deriv B u * Real.cos u + B u * (-Real.sin u)
  have regular (u : ℝ) (hu : u ∈ K) : ContDiffAt ℝ 1 (deriv B) u :=
    (hB u hu).derivWithin (by norm_num)
  have first (u : ℝ) (hu : u ∈ K) : HasDerivAt B (deriv B u) u :=
    ((hB u hu).differentiableAt (by norm_num)).hasDerivAt
  have second (u : ℝ) (hu : u ∈ K) : HasDerivAt (deriv B) (deriv (deriv B) u) u :=
    ((regular u hu).differentiableAt (by norm_num)).hasDerivAt
  have sin_jet (u : ℝ) (hu : u ∈ K) : HasDerivAt weightSin (dSin u) u :=
    (first u hu).mul (Real.hasDerivAt_sin u)
  have cos_jet (u : ℝ) (hu : u ∈ K) : HasDerivAt weightCos (dCos u) u :=
    (first u hu).mul (Real.hasDerivAt_cos u)
  have rotate_C (u : ℝ) (hu : u ∈ K) : HasDerivAt C (weightSin u * Q u) u := by
    have h : HasDerivAt C (dCos u - (deriv (deriv B) u * Real.sin u + deriv B u * Real.cos u)) u :=
      (cos_jet u hu).sub ((second u hu).mul (Real.hasDerivAt_sin u))
    rw [show dCos u - (deriv (deriv B) u * Real.sin u + deriv B u * Real.cos u) = weightSin u * Q u by
      rw [hODE u hu]
      dsimp only [dCos, weightSin, Q]
      ring] at h
    exact h
  have rotate_S (u : ℝ) (hu : u ∈ K) : HasDerivAt S (-(weightCos u * Q u)) u := by
    have h : HasDerivAt S (dSin u + (deriv (deriv B) u * Real.cos u + deriv B u * (-Real.sin u))) u :=
      (sin_jet u hu).add ((second u hu).mul (Real.hasDerivAt_cos u))
    rw [show dSin u + (deriv (deriv B) u * Real.cos u + deriv B u * (-Real.sin u)) = -(weightCos u * Q u) by
      rw [hODE u hu]
      dsimp only [dSin, weightCos, Q]
      ring] at h
    exact h
  have bounds := ode_cos_comparison B (fun u => (deriv (phase a (Real.exp a)) u) ^ 2)
    hB hBzero hDzero (fun u _ => exp_phase_deriv_sq_mem_Icc a u ha) hODE
  have abs_B (u : ℝ) (hu : u ∈ K) : |B u| ≤ 1 := by
    obtain ⟨positive, lower, upper, _, _⟩ := bounds u hu
    rwa [abs_of_pos (positive.trans_le lower)]
  have abs_D (u : ℝ) (hu : u ∈ K) : |deriv B u| ≤ 1 := (bounds u hu).2.2.2.1
  have continuous_B : ContinuousOn B K := fun u hu => (first u hu).continuousAt.continuousWithinAt
  have continuous_D : ContinuousOn (deriv B) K := fun u hu => (regular u hu).continuousAt.continuousWithinAt
  have continuous_dSin : ContinuousOn dSin K :=
    (continuous_D.mul Real.continuous_sin.continuousOn).add (continuous_B.mul Real.continuous_cos.continuousOn)
  have continuous_dCos : ContinuousOn dCos K :=
    (continuous_D.mul Real.continuous_cos.continuousOn).add
      (continuous_B.mul Real.continuous_sin.continuousOn.neg)
  have abs_product (x y k : ℝ) (hx : |x| ≤ k) (hy : |y| ≤ 1) : |x * y| ≤ k := by
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg x).trans hx)).trans_eq (mul_one _)
  have abs_sin_weight (u : ℝ) (hu : u ∈ K) : |weightSin u| ≤ 1 :=
    abs_product _ _ _ (abs_B u hu) (Real.abs_sin_le_one u)
  have abs_cos_weight (u : ℝ) (hu : u ∈ K) : |weightCos u| ≤ 1 :=
    abs_product _ _ _ (abs_B u hu) (Real.abs_cos_le_one u)
  have abs_sin_derivative (u : ℝ) (hu : u ∈ K) : |dSin u| ≤ 2 := by
    exact ((abs_add_le _ _).trans (add_le_add
      (abs_product _ _ _ (abs_D u hu) (Real.abs_sin_le_one u)) (abs_cos_weight u hu))).trans_eq (by norm_num)
  have abs_cos_derivative (u : ℝ) (hu : u ∈ K) : |dCos u| ≤ 2 := by
    have neg_sin : |-Real.sin u| ≤ 1 := by rw [abs_neg]; exact Real.abs_sin_le_one u
    exact ((abs_add_le _ _).trans (add_le_add
      (abs_product _ _ _ (abs_D u hu) (Real.abs_cos_le_one u))
      (abs_product _ _ _ (abs_B u hu) neg_sin))).trans_eq (by norm_num)
  intro t ht
  have zero_mem : (0 : ℝ) ∈ K := by norm_num [K]
  have interval : uIcc 0 t ⊆ K := uIcc_subset_Icc zero_mem ht
  have t_small : |t| ≤ 1 / 4 := abs_le.mpr ht
  have C_zero : C 0 = 1 := by simp [C, hBzero]
  have S_zero : S 0 = 0 := by simp [S, hDzero]
  have continuous_Q : ContinuousOn Q K := (centeredPhase_continuous a ha).continuousOn
  have C_integrand : ContinuousOn (fun u => weightSin u * Q u) K :=
    (continuous_B.mul Real.continuous_sin.continuousOn).mul continuous_Q
  have S_integrand : ContinuousOn (fun u => -(weightCos u * Q u)) K :=
    ((continuous_B.mul Real.continuous_cos.continuousOn).mul continuous_Q).neg
  have C_variation := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => rotate_C u (interval hu)) (C_integrand.mono interval).intervalIntegrable
  have S_variation := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => rotate_S u (interval hu)) (S_integrand.mono interval).intervalIntegrable
  have oscillatory_bound (φ dφ : ℝ → ℝ)
      (d : ∀ u ∈ K, HasDerivAt φ (dφ u) u) (cont : ContinuousOn dφ K)
      (φ_bound : ∀ u ∈ K, |φ u| ≤ 1) (dφ_bound : ∀ u ∈ K, |dφ u| ≤ 2) :
      |∫ u in 0..t, φ u * Q u| ≤ 15 / (2 * a) := by
    calc
      _ ≤ (3 / a) * (|φ 0| + |φ t| + 2 * |t - 0|) :=
        abs_intervalIntegral_local_weighted_phase a 0 t ha φ dφ 2
          (fun u hu => d u (interval hu)) (cont.mono interval) (fun u hu => dφ_bound u (interval hu))
      _ ≤ (3 / a) * (1 + 1 + 2 * (1 / 4)) := by
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (by linarith [φ_bound 0 zero_mem, φ_bound t ht, t_small])
          (by positivity)
      _ = _ := by ring
  have bound_C := oscillatory_bound weightSin dSin sin_jet continuous_dSin abs_sin_weight abs_sin_derivative
  rw [C_variation, C_zero] at bound_C
  have bound_S : |S t| ≤ 15 / (2 * a) := by
    rw [intervalIntegral.integral_neg, S_zero, sub_zero] at S_variation
    rw [← S_variation, abs_neg]
    exact oscillatory_bound weightCos dCos cos_jet continuous_dCos abs_cos_weight abs_cos_derivative
  have value_restore : (C t - 1) * Real.cos t + S t * Real.sin t = B t - Real.cos t := calc
    _ = B t * (Real.sin t ^ 2 + Real.cos t ^ 2) - Real.cos t := by dsimp [C, S]; ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have deriv_restore : S t * Real.cos t - (C t - 1) * Real.sin t = deriv B t - (-Real.sin t) := calc
    _ = deriv B t * (Real.sin t ^ 2 + Real.cos t ^ 2) + Real.sin t := by dsimp [C, S]; ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one, sub_neg_eq_add]
  constructor
  · rw [← value_restore]
    exact ((abs_add_le _ _).trans (add_le_add
      (abs_product _ _ _ bound_C (Real.abs_cos_le_one t))
      (abs_product _ _ _ bound_S (Real.abs_sin_le_one t)))).trans_eq (by ring)
  · rw [← deriv_restore]
    exact ((abs_sub _ _).trans (add_le_add
      (abs_product _ _ _ bound_S (Real.abs_cos_le_one t))
      (abs_product _ _ _ bound_C (Real.abs_sin_le_one t)))).trans_eq (by ring)

theorem rosen_solution_tendsto_uniformly_c1 (B : ℕ → ℝ → ℝ)
    (hB : ∀ n u, u ∈ Icc (-(1 / 4) : ℝ) (1 / 4) → ContDiffAt ℝ 2 (B n) u)
    (hBzero : ∀ n, B n 0 = 1) (hDzero : ∀ n, deriv (B n) 0 = 0)
    (hODE : ∀ n u, u ∈ Icc (-(1 / 4) : ℝ) (1 / 4) → deriv (deriv (B n)) u =
      -((deriv (phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))) u) ^ 2 * B n u)) :
    TendstoUniformlyOn B Real.cos atTop (Icc (-(1 / 4) : ℝ) (1 / 4)) ∧
    TendstoUniformlyOn (fun n => deriv (B n)) (deriv Real.cos) atTop
      (Icc (-(1 / 4) : ℝ) (1 / 4)) := by
  have decay : Tendsto (fun n : ℕ => (15 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, one_mul, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (15 : ℝ)
  have error_bound (n : ℕ) (u : ℝ) (hu : u ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) :=
    rosen_solution_c1_error ((n : ℝ) + 1) (by positivity) (B n)
      (hB n) (hBzero n) (hDzero n) (hODE n) u hu
  constructor
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [decay.eventually_lt_const hε] with n hn u hu
    rw [dist_comm, Real.dist_eq]
    exact (error_bound n u hu).1.trans_lt hn
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [decay.eventually_lt_const hε] with n hn u hu
    rw [dist_comm, Real.dist_eq, (Real.hasDerivAt_cos u).deriv]
    exact (error_bound n u hu).2.trans_lt hn

theorem exists_rosen_sequence_c1 :
    ∃ B : ℕ → ℝ → ℝ,
      (∀ n, B n 0 = 1) ∧ (∀ n, deriv (B n) 0 = 0) ∧
      (∀ n u, u ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
        ContDiffAt ℝ 2 (B n) u ∧
        deriv (deriv (B n)) u =
          -((deriv (phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))) u) ^ 2 * B n u) ∧
        0 < Real.cos (2 * u) ∧ Real.cos (2 * u) ≤ B n u ∧ B n u ≤ 1 ∧
        |deriv (B n) u| ≤ 1 ∧ |deriv (deriv (B n)) u| ≤ 4) ∧
      TendstoUniformlyOn B Real.cos atTop (Icc (-(1 / 4) : ℝ) (1 / 4)) ∧
      TendstoUniformlyOn (fun n => deriv (B n)) (deriv Real.cos) atTop
        (Icc (-(1 / 4) : ℝ) (1 / 4)) := by
  have each (n : ℕ) := exists_phase_ode_solution_with_bounds ((n : ℝ) + 1) (by positivity)
  choose B initial slope equation using each
  exact ⟨B, initial, slope, equation,
    rosen_solution_tendsto_uniformly_c1 B (fun n u hu => (equation n u hu).1)
      initial slope (fun n u hu => (equation n u hu).2.1)⟩

/-- The equation upgrades the solution pair by one derivative at each finite order. -/
theorem ode_pair_contDiffOn_of_hasDerivAt (q : ℝ → ℝ) (state : ℝ → ℝ × ℝ)
    (U : Set ℝ) (hU : IsOpen U) (hq : ContDiffOn ℝ ∞ q U)
    (hstate : ∀ t ∈ U, HasDerivAt state (odeField q t (state t)) t) :
    ContDiffOn ℝ ∞ state U := by
  have differentiable : DifferentiableOn ℝ state U := fun t ht =>
    (hstate t ht).differentiableAt.differentiableWithinAt
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr differentiable.continuousOn
  | succ n regular =>
    have qn := contDiffOn_infty.mp hq n
    have first : ContDiffOn ℝ (n : WithTop ℕ∞) (fun t => 2 * (state t).2) U :=
      contDiffOn_const.mul regular.snd
    have second : ContDiffOn ℝ (n : WithTop ℕ∞) (fun t => -(q t * (state t).1) / 2) U :=
      (qn.mul regular.fst).neg.div_const 2
    have field : ContDiffOn ℝ (n : WithTop ℕ∞) (fun t => odeField q t (state t)) U :=
      first.prodMk second
    rw [Nat.cast_succ]
    exact (contDiffOn_succ_iff_deriv_of_isOpen hU).2
      ⟨differentiable, by simp, field.congr fun t ht => (hstate t ht).deriv⟩

theorem exists_smooth_scalar_ode_solution (q : ℝ → ℝ) (hqsmooth : ContDiff ℝ ∞ q)
    (hq : ∀ t ∈ Icc (-(1 / 3) : ℝ) (1 / 3), q t ∈ Icc (0 : ℝ) 4) :
    ∃ B : ℝ → ℝ, B 0 = 1 ∧ deriv B 0 = 0 ∧
      ContDiffOn ℝ ∞ B (Ioo (-(1 / 3) : ℝ) (1 / 3)) ∧
      ∀ t ∈ Ioo (-(1 / 3) : ℝ) (1 / 3), deriv (deriv B) t = -(q t * B t) := by
  obtain ⟨state, initial, pair_equation⟩ := exists_ode_pair q hqsmooth.continuous hq
  let U := Ioo (-(1 / 3) : ℝ) (1 / 3)
  let B (t : ℝ) := (state t).1
  have open_U : IsOpen U := isOpen_Ioo
  have actual (t : ℝ) (ht : t ∈ U) : HasDerivAt state (odeField q t (state t)) t :=
    (pair_equation t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have smooth := ode_pair_contDiffOn_of_hasDerivAt q state U open_U hqsmooth.contDiffOn actual
  refine ⟨B, congrArg Prod.fst initial, ?_, smooth.fst,
    fun t ht => (scalar_derivatives_of_ode_pair open_U actual ht).2.deriv⟩
  have zero_mem : (0 : ℝ) ∈ U := by norm_num [U]
  change deriv (fun u => (state u).1) 0 = 0
  rw [(scalar_derivatives_of_ode_pair open_U actual zero_mem).1.deriv, initial, mul_zero]

theorem exists_smooth_phase_ode_solution (a : ℝ) (ha : 0 < a) :
    ∃ B : ℝ → ℝ, B 0 = 1 ∧ deriv B 0 = 0 ∧
      ContDiffOn ℝ ∞ B (Ioo (-(1 / 3) : ℝ) (1 / 3)) ∧
      ∀ t ∈ Ioo (-(1 / 3) : ℝ) (1 / 3),
        deriv (deriv B) t = -((deriv (phase a (Real.exp a)) t) ^ 2 * B t) := by
  apply exists_smooth_scalar_ode_solution
  · simp_rw [(phase_hasDerivAt a (Real.exp a) _ ha.ne' (Real.exp_pos a).ne').deriv]
    fun_prop
  · exact fun t _ => exp_phase_deriv_sq_mem_Icc a t ha

theorem exists_smooth_rosen_sequence_c1 :
    ∃ B : ℕ → ℝ → ℝ,
      (∀ n, B n 0 = 1) ∧ (∀ n, deriv (B n) 0 = 0) ∧
      (∀ n, ContDiffOn ℝ ∞ (B n) (Ioo (-(1 / 3) : ℝ) (1 / 3))) ∧
      (∀ n t, t ∈ Ioo (-(1 / 3) : ℝ) (1 / 3) →
        deriv (deriv (B n)) t =
          -((deriv (phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))) t) ^ 2 * B n t)) ∧
      (∀ n u, u ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
        0 < Real.cos (2 * u) ∧ Real.cos (2 * u) ≤ B n u ∧ B n u ≤ 1 ∧
        |deriv (B n) u| ≤ 1 ∧ |deriv (deriv (B n)) u| ≤ 4) ∧
      TendstoUniformlyOn B Real.cos atTop (Icc (-(1 / 4) : ℝ) (1 / 4)) ∧
      TendstoUniformlyOn (fun n => deriv (B n)) (deriv Real.cos) atTop
        (Icc (-(1 / 4) : ℝ) (1 / 4)) := by
  have each (n : ℕ) := exists_smooth_phase_ode_solution ((n : ℝ) + 1) (by positivity)
  choose B initial slope smooth equation using each
  have interior : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ Ioo (-(1 / 3) : ℝ) (1 / 3) :=
    fun _ ht => ⟨lt_of_lt_of_le (by norm_num) ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
  have regular (n : ℕ) (u : ℝ) (hu : u ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) :
      ContDiffAt ℝ 2 (B n) u :=
    (contDiffOn_infty.mp (smooth n) 2).contDiffAt (isOpen_Ioo.mem_nhds (interior hu))
  have equation_closed (n : ℕ) (u : ℝ) (hu : u ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) :=
    equation n u (interior hu)
  refine ⟨B, initial, slope, smooth, equation, ?_,
    rosen_solution_tendsto_uniformly_c1 B regular initial slope equation_closed⟩
  intro n u hu
  exact ode_cos_comparison (B n)
    (fun t => (deriv (phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))) t) ^ 2)
    (regular n) (initial n) (slope n)
    (fun t _ => exp_phase_deriv_sq_mem_Icc ((n : ℝ) + 1) t (by positivity)) (equation_closed n) u hu

open MeasureTheory
open scoped ENNReal

abbrev PhaseAux.rosenOpenInterval : Set ℝ := Ioo (-(1 / 4) : ℝ) (1 / 4)

open PhaseAux

abbrev PhaseAux.rosenIntervalVolume : Measure ℝ := volume.restrict rosenOpenInterval

private theorem rosenIntervalVolume_real_univ :
    rosenIntervalVolume.real Set.univ = (1 / 2 : ℝ) := by
  rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4 - -(1 / 4))]
  norm_num

theorem exists_smooth_L1_approx_rosen_interval (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ioo (-(1 / 4) : ℝ) (1 / 4))) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ IntegrableOn g (Ioo (-(1 / 4) : ℝ) (1 / 4)) ∧
      (∫ u in Ioo (-(1 / 4) : ℝ) (1 / 4), |f u - g u|) ≤ ε := by
  let μ := rosenIntervalVolume
  let extension := rosenOpenInterval.indicator f
  have integrable_extension : Integrable extension (volume : Measure ℝ) :=
    hf.integrable_indicator measurableSet_Ioo
  have half_pos : 0 < ε / 2 := by positivity
  obtain ⟨v, compact, approximates, continuous_v, integrable_v⟩ :=
    integrable_extension.exists_hasCompactSupport_integral_sub_le half_pos
  have approx_first : (∫ u, |f u - v u| ∂μ) ≤ ε / 2 := by
    have same_on_interval : (fun u => |f u - v u|) =ᵐ[μ] (fun u => |extension u - v u|) := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with u hu
      simp only [extension, indicator_of_mem hu]
    rw [integral_congr_ae same_on_interval]
    have integrable_error : Integrable (fun u => |extension u - v u|) (volume : Measure ℝ) :=
      (integrable_extension.sub integrable_v).abs
    exact (setIntegral_le_integral integrable_error
      (Eventually.of_forall fun _ => abs_nonneg _)).trans (by simpa only [Real.norm_eq_abs] using approximates)
  obtain ⟨g, smooth, close⟩ :=
    (compact.uniformContinuous_of_continuous continuous_v).exists_contDiff_dist_le half_pos
  have integrable_g : Integrable g μ :=
    smooth.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have approx_second : (∫ u, |v u - g u| ∂μ) ≤ ε / 4 := by
    let _ : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure rosenIntervalVolume)
    have point (u : ℝ) : |v u - g u| ≤ ε / 2 := by
      simpa only [Real.dist_eq, abs_sub_comm] using (close u).le
    calc
      _ ≤ ∫ _ : ℝ, ε / 2 ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const _) (Eventually.of_forall point)
      _ = ε / 4 := by
        rw [integral_const]
        change rosenIntervalVolume.real Set.univ • (ε / 2) = _
        rw [rosenIntervalVolume_real_univ, smul_eq_mul]
        ring
  have integrable_f : Integrable f μ := hf
  have integrable_v_on : Integrable v μ := integrable_v.mono_measure Measure.restrict_le_self
  have first_error := (integrable_f.sub integrable_v_on).abs
  have second_error := (integrable_v_on.sub integrable_g).abs
  refine ⟨g, smooth, integrable_g, ?_⟩
  change (∫ u, |f u - g u| ∂μ) ≤ ε
  calc
    _ ≤ ∫ u, (|f u - v u| + |v u - g u|) ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (first_error.add second_error)
        (Eventually.of_forall fun u => abs_sub_le (f u) (v u) (g u))
    _ = (∫ u, |f u - v u| ∂μ) + ∫ u, |v u - g u| ∂μ := integral_add first_error second_error
    _ ≤ ε := by linarith

private theorem centeredPhase_norm_le (a u : ℝ) (ha : 0 < a) :
    ‖(deriv (phase a (Real.exp a)) u) ^ 2 - 1‖ ≤ 3 := by
  have ⟨lower, upper⟩ := exp_phase_deriv_sq_mem_Icc a u ha
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem centered_phase_test_integrable (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ)
    (hf : Integrable f rosenIntervalVolume) :
    Integrable (fun u => f u * ((deriv (phase a (Real.exp a)) u)^2 - 1)) rosenIntervalVolume :=
  hf.mul_bdd (centeredPhase_continuous a ha).aestronglyMeasurable
    (Eventually.of_forall fun u => centeredPhase_norm_le a u ha)

private theorem centered_phase_test_bound (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ)
    (hf : Integrable f rosenIntervalVolume) :
    |∫ u, f u * ((deriv (phase a (Real.exp a)) u)^2 - 1) ∂rosenIntervalVolume| ≤
      3 * ∫ u, |f u| ∂rosenIntervalVolume := by
  rw [← integral_const_mul]
  simp only [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hf.norm.const_mul 3) (Eventually.of_forall fun u => ?_)
  rw [norm_mul, mul_comm 3]
  exact mul_le_mul_of_nonneg_left (centeredPhase_norm_le a u ha) (norm_nonneg _)

/-- Smooth test convergence extends to the full real L¹ test class on the interval. -/
theorem tendsto_rosen_centered_phase_all_L1 (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ioo (-(1 / 4) : ℝ) (1 / 4))) :
    Tendsto (fun n : ℕ => ∫ u in Ioo (-(1 / 4) : ℝ) (1 / 4),
      f u * ((deriv (phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))) u)^2 - 1)) atTop (𝓝 0) := by
  let l : ℝ := -(1 / 4)
  let r : ℝ := 1 / 4
  let Q (n : ℕ) (u : ℝ) := (deriv (phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))) u)^2 - 1
  let μ := rosenIntervalVolume
  have ordered : l ≤ r := by norm_num [l, r]
  have integrable_f : Integrable f μ := hf
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨g, smooth, integrable_g, approximation⟩ :=
    exists_smooth_L1_approx_rosen_interval f hf (show 0 < ε / 6 by positivity)
  let C := |g r| + |g l| + ∫ u in l..r, |deriv g u|
  have limit_smooth := tendsto_weighted_phase_deriv_sq_sub_one l r ordered (fun _ => g)
    (fun _ => contDiff_infty.mp smooth 1) C (fun _ => le_rfl)
  have limit_g : Tendsto (fun n : ℕ => ∫ u, g u * Q n u ∂μ) atTop (𝓝 0) := by
    refine limit_smooth.congr' (Eventually.of_forall fun n => ?_)
    change (∫ u in l..r, g u * Q n u) = ∫ u in Ioo l r, g u * Q n u
    rw [intervalIntegral.integral_of_le ordered, integral_Ioc_eq_integral_Ioo]
  filter_upwards [Metric.tendsto_nhds.mp limit_g (ε / 2) (by positivity)] with n hn
  let a : ℝ := (n : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have fQ : Integrable (fun u => f u * Q n u) μ := centered_phase_test_integrable a ha f integrable_f
  have gQ : Integrable (fun u => g u * Q n u) μ := centered_phase_test_integrable a ha g integrable_g
  have difference :
      (∫ u, f u * Q n u ∂μ) - ∫ u, g u * Q n u ∂μ = ∫ u, (f u - g u) * Q n u ∂μ := by
    rw [← integral_sub fQ gQ]
    exact integral_congr_ae (Eventually.of_forall fun u => (sub_mul (f u) (g u) (Q n u)).symm)
  have error : |∫ u, (f u - g u) * Q n u ∂μ| ≤ 3 * (ε / 6) :=
    (centered_phase_test_bound a ha (f - g) (integrable_f.sub integrable_g)).trans
      (mul_le_mul_of_nonneg_left approximation (by norm_num))
  change dist (∫ u, f u * Q n u ∂μ) 0 < ε
  rw [Real.dist_eq, sub_zero] at hn ⊢
  have triangle := abs_sub_le (∫ u, f u * Q n u ∂μ) (∫ u, g u * Q n u ∂μ) 0
  rw [sub_zero, sub_zero, difference] at triangle
  linarith

theorem rosen_phase_LInfinity_weakStar :
    (∀ n : ℕ, eLpNorm (fun u =>
      (deriv (phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))) u)^2) ∞
      (volume.restrict (Ioo (-(1 / 4) : ℝ) (1 / 4))) ≤ ENNReal.ofReal 4) ∧
    ∀ f : ℝ → ℝ, IntegrableOn f (Ioo (-(1 / 4) : ℝ) (1 / 4)) →
      (∀ n : ℕ, IntegrableOn (fun u => f u *
        (deriv (phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))) u)^2)
        (Ioo (-(1 / 4) : ℝ) (1 / 4))) ∧
      Tendsto (fun n : ℕ => ∫ u in Ioo (-(1 / 4) : ℝ) (1 / 4),
        f u * (deriv (phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))) u)^2) atTop
        (𝓝 (∫ u in Ioo (-(1 / 4) : ℝ) (1 / 4), f u)) := by
  let μ := rosenIntervalVolume
  let q (n : ℕ) (u : ℝ) := (deriv (phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))) u)^2
  have measurable_q (n : ℕ) : AEStronglyMeasurable (q n) μ :=
    (squaredPhase_continuous ((n : ℝ) + 1) (by positivity)).aestronglyMeasurable
  have bounded_q (n : ℕ) : ∀ᵐ u ∂μ, ‖q n u‖ ≤ 4 := Eventually.of_forall fun u => by
    have ⟨lower, upper⟩ := exp_phase_deriv_sq_mem_Icc ((n : ℝ) + 1) u (by positivity)
    rwa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ q n u from lower)]
  constructor
  · intro n
    change eLpNorm (q n) ∞ μ ≤ ENNReal.ofReal 4
    rw [eLpNorm_exponent_top (measurable_q n)]
    exact eLpNormEssSup_le_of_ae_bound (bounded_q n)
  · intro f hf
    have integrable_f : Integrable f μ := hf
    refine ⟨fun n => integrable_f.mul_bdd (measurable_q n) (bounded_q n), ?_⟩
    have centered (n : ℕ) : Integrable (fun u => f u * (q n u - 1)) μ :=
      centered_phase_test_integrable ((n : ℝ) + 1) (by positivity) f integrable_f
    have identity (n : ℕ) :
        (∫ u, f u * (q n u - 1) ∂μ) + ∫ u, f u ∂μ = ∫ u, f u * q n u ∂μ := by
      rw [← integral_add (centered n) integrable_f]
      exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp; ring)
    have limit_Q : Tendsto (fun n : ℕ => ∫ u, f u * (q n u - 1) ∂μ) atTop (𝓝 0) :=
      tendsto_rosen_centered_phase_all_L1 f hf
    simpa only [identity, zero_add] using limit_Q.add (tendsto_const_nhds (x := ∫ u, f u ∂μ))

end AnalysisFormalization.RosenMultiscale
