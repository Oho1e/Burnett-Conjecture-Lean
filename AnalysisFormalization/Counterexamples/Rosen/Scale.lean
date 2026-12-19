module

public import AnalysisFormalization.Counterexamples.Rosen.Phase
public import AnalysisFormalization.Counterexamples.Rosen.Coordinates
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Size and derivative bounds for the two-scale metric sequence -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.RosenMultiscale

open Set Filter
open scoped ContDiff Topology

theorem exists_smooth_rosen_sequence_c1_and_zero_source :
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
        (Icc (-(1 / 4) : ℝ) (1 / 4)) ∧
      ∀ (n : ℕ) (point : Fin 4 → ℝ), point 0 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
        let ψ := phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))
        let J := coordinateJacobian (rosenCoordinates (B n)) point
        (J.transpose * originalRosenField (B n) ψ (rosenCoordinates (B n) point) * J =
          pulledRosenField (B n) ψ point) ∧
        ∀ i, contractedSource (B n) ψ point i = 0 := by
  obtain ⟨B, initial, slope, smooth, equation, bounds, limit, limit_deriv⟩ :=
    exists_smooth_rosen_sequence_c1
  refine ⟨B, initial, slope, smooth, equation, bounds, limit, limit_deriv, ?_⟩
  intro n point in_closed
  have in_open : point 0 ∈ Ioo (-(1 / 3) : ℝ) (1 / 3) :=
    ⟨lt_of_lt_of_le (by norm_num) in_closed.1, lt_of_le_of_lt in_closed.2 (by norm_num)⟩
  have differentiable : DifferentiableAt ℝ (B n) (point 0) :=
    (((smooth n).differentiableOn (by simp)) (point 0) in_open).differentiableAt
      (isOpen_Ioo.mem_nhds in_open)
  obtain ⟨cos_positive, lower, _, _, _⟩ := bounds n (point 0) in_closed
  exact rosen_coordinate_pullback_source_zero _ _ _ differentiable (cos_positive.trans_le lower)

theorem cos_half_le_cos_double (u : ℝ) (hu : u ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) :
    Real.cos (1 / 2) ≤ Real.cos (2 * u) := by
  have small : |2 * u| ≤ (1 / 2 : ℝ) := abs_le.mpr
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have below_pi : (1 / 2 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  calc
    Real.cos (1 / 2) ≤ Real.cos |2 * u| := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) below_pi small
    _ = Real.cos (2 * u) := Real.cos_abs _

theorem screen_component_dist_lower (a b limit ψ : ℝ) (ha : 0 < a)
    (hb : Real.cos (1 / 2) ≤ b) (hψ : 1 / (2 * a) ≤ ψ) :
    (Real.cos (1 / 2))^2 / (2 * a) ≤
      max |screenX b ψ - limit| |screenZ b ψ - limit| := by
  have cos_positive : 0 < Real.cos (1 / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
  have b_positive : 0 < b := cos_positive.trans_le hb
  have square_lower : (Real.cos (1 / 2)) ^ 2 ≤ b ^ 2 :=
    (sq_le_sq₀ cos_positive.le b_positive.le).mpr hb
  have ψ_nonneg : 0 ≤ ψ := (by positivity : 0 ≤ 1 / (2 * a)).trans hψ
  have growth : 1 / a ≤ Real.exp (2 * ψ) - Real.exp (-2 * ψ) := by
    have inverse : 1 / a = 2 * (1 / (2 * a)) := by ring
    rw [inverse]
    linarith [Real.add_one_le_exp (2 * ψ), Real.exp_le_one_iff.mpr (by linarith : -2 * ψ ≤ 0)]
  let X := screenX b ψ - limit
  let Z := screenZ b ψ - limit
  let M := max |X| |Z|
  have upper : X - Z ≤ 2 * M := calc
    _ = X + (-Z) := by ring
    _ ≤ M + M := add_le_add ((le_abs_self X).trans (le_max_left _ _))
      ((neg_le_abs Z).trans (le_max_right _ _))
    _ = _ := by ring
  have lower : 2 * ((Real.cos (1 / 2)) ^ 2 / (2 * a)) ≤ X - Z := calc
    _ = (Real.cos (1 / 2)) ^ 2 * (1 / a) := by ring
    _ ≤ b ^ 2 * (1 / a) := mul_le_mul_of_nonneg_right square_lower (by positivity)
    _ ≤ b ^ 2 * (Real.exp (2 * ψ) - Real.exp (-2 * ψ)) :=
      mul_le_mul_of_nonneg_left growth (sq_nonneg _)
    _ = _ := by dsimp [X, Z, screenX, screenZ]; ring
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp (lower.trans upper)

theorem rosen_metric_amplitude_lower_at_peak (a : ℝ) (ha : 0 < a) (B : ℝ → ℝ)
    (hcos : ∀ u ∈ Icc (-(1 / 4) : ℝ) (1 / 4), Real.cos (2 * u) ≤ B u)
    (hu : Real.pi / (2 * a) ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) :
    let u := Real.pi / (2 * a)
    let ψ := phase a (Real.exp a) u
    (Real.cos (1 / 2))^2 / (2 * a) ≤
      max |screenX (B u) ψ - (Real.cos u)^2| |screenZ (B u) ψ - (Real.cos u)^2| := by
  exact screen_component_dist_lower a _ _ _ ha ((cos_half_le_cos_double _ hu).trans (hcos _ hu))
    (exp_phase_peak_bounds a ha).1

theorem screenX_second_deriv (B ψ : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hB : ContDiffOn ℝ 2 B U) (hψ : ContDiffOn ℝ 2 ψ U) (u : ℝ) (hu : u ∈ U) :
    deriv (deriv (fun t => screenX (B t) (ψ t))) u =
      Real.exp (2 * ψ u) *
        (2 * (B u)^2 * deriv (deriv ψ) u + 2 * (deriv B u)^2 +
          2 * B u * deriv (deriv B) u + 8 * B u * deriv B u * deriv ψ u +
          4 * (B u)^2 * (deriv ψ u)^2) := by
  let E (t : ℝ) := Real.exp (2 * ψ t)
  let D (t : ℝ) := 2 * B t * deriv B t + (B t)^2 * (2 * deriv ψ t)
  have B_first (t : ℝ) (ht : t ∈ U) : HasDerivAt B (deriv B t) t :=
    ((hB.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have ψ_first (t : ℝ) (ht : t ∈ U) : HasDerivAt ψ (deriv ψ t) t :=
    ((hψ.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have regular_B : ContDiffOn ℝ 1 (deriv B) U := hB.deriv_of_isOpen hU (by norm_num)
  have regular_ψ : ContDiffOn ℝ 1 (deriv ψ) U := hψ.deriv_of_isOpen hU (by norm_num)
  have B_second : HasDerivAt (deriv B) (deriv (deriv B) u) u :=
    ((regular_B.contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num)).hasDerivAt
  have ψ_second : HasDerivAt (deriv ψ) (deriv (deriv ψ) u) u :=
    ((regular_ψ.contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num)).hasDerivAt
  have exp_derivative (t : ℝ) (ht : t ∈ U) : HasDerivAt E (E t * (2 * deriv ψ t)) t :=
    ((ψ_first t ht).const_mul 2).exp
  have product_at (t : ℝ) (ht : t ∈ U) : deriv (fun v => screenX (B v) (ψ v)) t = E t * D t := by
    have derivative := ((B_first t ht).pow 2).mul (exp_derivative t ht)
    change HasDerivAt (fun v => screenX (B v) (ψ v)) _ t at derivative
    rw [derivative.deriv]
    simp only [Pi.pow_apply, Nat.reduceSub, pow_one]
    unfold D
    ring
  have D_derivative := (((B_first u hu).const_mul 2).mul B_second).add
    (((B_first u hu).pow 2).mul (ψ_second.const_mul 2))
  change HasDerivAt D _ u at D_derivative
  have product_derivative := (exp_derivative u hu).mul D_derivative
  change HasDerivAt (fun t => E t * D t) _ u at product_derivative
  have local_product : (deriv fun t => screenX (B t) (ψ t)) =ᶠ[𝓝 u] fun t => E t * D t := by
    filter_upwards [hU.mem_nhds hu] with t ht
    exact product_at t ht
  rw [local_product.deriv_eq, product_derivative.deriv]
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one]
  unfold D E
  ring

theorem abs_exp_phase_le_two (a u : ℝ) (ha : 1 ≤ a) :
    |phase a (Real.exp a) u| ≤ 2 := by
  have a_positive : 0 < a := by linarith
  have large_exp : 1 ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  have slow : |scaledSine a u| ≤ 1 := (abs_scaledSine_le _ _).trans (by
    rw [abs_of_pos a_positive]
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) ha)
  have fast : |scaledSine (Real.exp a) u| ≤ 1 := (abs_scaledSine_le _ _).trans (by
    rw [abs_of_pos (Real.exp_pos a)]
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) large_exp)
  exact (abs_add_le _ _).trans ((add_le_add slow fast).trans_eq (by norm_num))

theorem abs_exp_phase_deriv_le_two (a u : ℝ) (ha : 0 < a) :
    |deriv (phase a (Real.exp a)) u| ≤ 2 := by
  rw [(phase_hasDerivAt a (Real.exp a) u ha.ne' (Real.exp_pos a).ne').deriv]
  exact (abs_add_le _ _).trans
    ((add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)).trans_eq (by norm_num))

theorem screenX_derivative_remainder_bound (b b1 b2 p1 : ℝ)
    (hb : |b| ≤ 1) (hb1 : |b1| ≤ 1) (hb2 : |b2| ≤ 4) (hp1 : |p1| ≤ 2) :
    |2 * b1^2 + 2 * b * b2 + 8 * b * b1 * p1 + 4 * b^2 * p1^2| ≤ 42 := by
  have square (x K : ℝ) (small : |x| ≤ K) : x ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs x]
    exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg x).trans small)).mpr small
  have first : |2 * b1^2| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]
    linarith [square b1 1 hb1]
  have second : |2 * b * b2| ≤ 8 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have slope : 2 * |b| ≤ 2 := by linarith
    exact (mul_le_mul slope hb2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have third : |8 * b * b1 * p1| ≤ 16 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    have factor : 8 * |b| ≤ 8 := by linarith
    have two : 8 * |b| * |b1| ≤ 8 := by
      simpa only [mul_one] using mul_le_mul factor hb1 (abs_nonneg _) (by norm_num)
    exact (mul_le_mul two hp1 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have fourth : |4 * b^2 * p1^2| ≤ 16 := by
    rw [abs_of_nonneg (by positivity)]
    have b_sq : 4 * b^2 ≤ 4 := by linarith [square b 1 hb]
    have p_sq : p1^2 ≤ 4 := (square p1 2 hp1).trans_eq (by norm_num)
    exact (mul_le_mul b_sq p_sq (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)
  calc
    _ ≤ (|2 * b1^2| + |2 * b * b2|) + |8 * b * b1 * p1| + |4 * b^2 * p1^2| :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ ((2 : ℝ) + 8) + 16 + 16 := add_le_add (add_le_add (add_le_add first second) third) fourth
    _ = _ := by norm_num

theorem screenX_derivative_lower_of_bounds (b b1 b2 p p1 p2 : ℝ)
    (hbc : Real.cos (1 / 2) ≤ b) (hb : |b| ≤ 1)
    (hb1 : |b1| ≤ 1) (hb2 : |b2| ≤ 4) (hp : |p| ≤ 2) (hp1 : |p1| ≤ 2) :
    2 * Real.exp (-4) * (Real.cos (1 / 2))^2 * |p2| - 42 * Real.exp 4 ≤
    |Real.exp (2 * p) * (2 * b^2 * p2 + 2 * b1^2 + 2 * b * b2 + 8 * b * b1 * p1 + 4 * b^2 * p1^2)| := by
  let R := 2 * b1^2 + 2 * b * b2 + 8 * b * b1 * p1 + 4 * b^2 * p1^2
  let E := Real.exp (2 * p)
  have small_R : |R| ≤ 42 := screenX_derivative_remainder_bound b b1 b2 p1 hb hb1 hb2 hp1
  have cos_positive : 0 < Real.cos (1 / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
  have b_positive := cos_positive.trans_le hbc
  have b_sq : (Real.cos (1 / 2))^2 ≤ b^2 := (sq_le_sq₀ cos_positive.le b_positive.le).mpr hbc
  have E_nonneg : 0 ≤ E := (Real.exp_pos _).le
  have E_lo : Real.exp (-4) ≤ E := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hp).1])
  have E_hi : E ≤ Real.exp 4 := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hp).2])
  have coefficient : 2 * Real.exp (-4) * (Real.cos (1 / 2))^2 ≤ E * (2 * b^2) := calc
    _ = 2 * (Real.exp (-4) * (Real.cos (1 / 2))^2) := by ring
    _ ≤ 2 * (E * b^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul E_lo b_sq (sq_nonneg _) E_nonneg) (by norm_num)
    _ = _ := by ring
  have main_triangle : (2 * b^2) * |p2| ≤ |2 * b^2 * p2 + R| + |R| := calc
    _ = |2 * b^2 * p2| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * b^2)]
    _ = |(2 * b^2 * p2 + R) - R| := by rw [add_sub_cancel_right]
    _ ≤ _ := abs_sub _ _
  have weighted_error : E * |R| ≤ 42 * Real.exp 4 := by
    rw [mul_comm 42]
    exact mul_le_mul E_hi small_R (abs_nonneg _) (Real.exp_pos _).le
  have regroup : 2 * b^2 * p2 + R =
      2 * b^2 * p2 + 2 * b1^2 + 2 * b * b2 + 8 * b * b1 * p1 + 4 * b^2 * p1^2 := by unfold R; ring
  rw [← regroup]
  refine sub_le_iff_le_add.mpr ?_
  calc
    _ ≤ (E * (2 * b^2)) * |p2| := mul_le_mul_of_nonneg_right coefficient (abs_nonneg _)
    _ = E * ((2 * b^2) * |p2|) := mul_assoc _ _ _
    _ ≤ E * (|2 * b^2 * p2 + R| + |R|) := mul_le_mul_of_nonneg_left main_triangle E_nonneg
    _ = |E * (2 * b^2 * p2 + R)| + E * |R| := by rw [abs_mul, abs_of_nonneg E_nonneg, mul_add]
    _ ≤ _ := add_le_add le_rfl weighted_error

theorem rosen_metric_hessian_lower_at_fast_peak (a : ℝ) (ha : 1 ≤ a) (B : ℝ → ℝ)
    (U : Set ℝ) (hU : IsOpen U) (hB : ContDiffOn ℝ 2 B U)
    (hJ : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ U)
    (hb : ∀ t ∈ Icc (-(1 / 4) : ℝ) (1 / 4),
      Real.cos (2 * t) ≤ B t ∧ B t ≤ 1 ∧ |deriv B t| ≤ 1 ∧ |deriv (deriv B) t| ≤ 4)
    (hu : Real.pi / (2 * Real.exp a) ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) :
    let u := Real.pi / (2 * Real.exp a)
    let ψ := phase a (Real.exp a)
    2 * Real.exp (-4) * (Real.cos (1/2))^2 * Real.exp a - 42 * Real.exp 4 ≤
      |deriv (deriv (fun t => screenX (B t) (ψ t))) u| := by
  let u := Real.pi / (2 * Real.exp a)
  let ψ := phase a (Real.exp a)
  have positive : 0 < a := by linarith
  have smooth : ContDiff ℝ 2 ψ := by unfold ψ phase scaledSine; fun_prop
  obtain ⟨lower, upper, first, second⟩ := hb u hu
  have min_B : Real.cos (1 / 2) ≤ B u := (cos_half_le_cos_double u hu).trans lower
  have positive_cos : 0 < Real.cos (1 / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
  have abs_B : |B u| ≤ 1 := by rwa [abs_of_pos (positive_cos.trans_le min_B)]
  have field_bound := screenX_derivative_lower_of_bounds (B u) (deriv B u) (deriv (deriv B) u)
    (ψ u) (deriv ψ u) (deriv (deriv ψ) u) min_B abs_B first second
    (abs_exp_phase_le_two a u ha) (abs_exp_phase_deriv_le_two a u positive)
  have peak : Real.exp a ≤ |deriv (deriv ψ) u| := (exp_phase_peak_bounds a positive).2
  change _ ≤ |deriv (deriv (fun t => screenX (B t) (ψ t))) u|
  rw [screenX_second_deriv B ψ U hU hB smooth.contDiffOn u (hJ hu)]
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left peak (by positivity)) _).trans field_bound

theorem no_common_scale_of_separated_growth (c d K : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ¬ ∃ δ : ℕ → ℝ, ∃ C : ℝ, ∀ᶠ n in atTop,
      0 < δ n ∧ c / ((n : ℝ) + 1) ≤ δ n ∧
        d * Real.exp ((n : ℝ) + 1) - K ≤ C / δ n := by
  rintro ⟨δ, C, bounds⟩
  have nat_plus : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have exp_growth : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_exp_atTop.comp nat_plus
  have ratio_growth : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop atTop := by
    simpa only [Function.comp_def, pow_one] using (Real.tendsto_exp_div_pow_atTop 1).comp nat_plus
  have positive_coeff : 0 < d * c / 2 := by positivity
  obtain ⟨n, ⟨δ_pos, lower_δ, upper_inverse⟩, large_exp, large_ratio⟩ :=
    (bounds.and ((exp_growth.eventually_ge_atTop (2 * K / d)).and
      (ratio_growth.eventually_ge_atTop ((C + 1) / (d * c / 2))))).exists
  let a : ℝ := (n : ℝ) + 1
  have overhead : K ≤ d * Real.exp a / 2 := by
    have h := (div_le_iff₀ hd).mp large_exp
    change 2 * K ≤ Real.exp a * d at h
    linarith
  have product_le : (d * Real.exp a / 2) * δ n ≤ C :=
    (le_div_iff₀ δ_pos).mp ((by linarith : d * Real.exp a / 2 ≤ d * Real.exp a - K).trans upper_inverse)
  have impossible : C + 1 ≤ C := calc
    C + 1 ≤ (Real.exp a / a) * (d * c / 2) := (div_le_iff₀ positive_coeff).mp large_ratio
    _ = (d * Real.exp a / 2) * (c / a) := by ring
    _ ≤ (d * Real.exp a / 2) * δ n := mul_le_mul_of_nonneg_left lower_δ (by positivity)
    _ ≤ C := product_le
  linarith

theorem rosen_sampling_points_eventually_mem (left right : ℝ) (hl : left < 0) (hr : 0 < right) :
    ∀ᶠ n : ℕ in atTop,
      Real.pi / (2 * ((n : ℝ) + 1)) ∈ Icc left right ∧
      Real.pi / (2 * Real.exp ((n : ℝ) + 1)) ∈ Icc left right := by
  have nat_plus : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have exp_growth : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_exp_atTop.comp nat_plus
  have slow : Tendsto (fun n : ℕ => Real.pi / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (nat_plus.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have fast : Tendsto (fun n : ℕ => Real.pi / (2 * Real.exp ((n : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (exp_growth.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have neighborhood := Icc_mem_nhds hl hr
  exact (slow.eventually_mem neighborhood).and (fast.eventually_mem neighborhood)

theorem rosen_no_common_metric_scale (B : ℕ → ℝ → ℝ)
    (hB : ∀ n, ContDiffOn ℝ 2 (B n) (Ioo (-(1 / 3) : ℝ) (1 / 3)))
    (hb : ∀ n u, u ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
      Real.cos (2 * u) ≤ B n u ∧ B n u ≤ 1 ∧ |deriv (B n) u| ≤ 1 ∧ |deriv (deriv (B n)) u| ≤ 4)
    (left right : ℝ) (hl : left < 0) (hr : 0 < right)
    (hsub : Icc left right ⊆ Icc (-(1 / 4) : ℝ) (1 / 4)) :
    let ψ := fun (n : ℕ) => phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))
    ¬ ∃ δ : ℕ → ℝ, ∃ C : ℝ, ∀ᶠ n in atTop,
      0 < δ n ∧
      ∀ u ∈ Icc left right,
        max |screenX (B n u) (ψ n u) - (Real.cos u)^2|
            |screenZ (B n u) (ψ n u) - (Real.cos u)^2| ≤ δ n ∧
        |deriv (deriv (fun t => screenX (B n t) (ψ n t))) u| ≤ C / δ n := by
  dsimp only
  rintro ⟨δ, C, controls⟩
  have positive_cos : 0 < Real.cos (1 / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
  have inside : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ Ioo (-(1 / 3) : ℝ) (1 / 3) :=
    fun _ ht => ⟨lt_of_lt_of_le (by norm_num) ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
  apply no_common_scale_of_separated_growth ((Real.cos (1 / 2))^2 / 2)
    (2 * Real.exp (-4) * (Real.cos (1 / 2))^2) (42 * Real.exp 4) (by positivity) (by positivity)
  refine ⟨δ, C, ?_⟩
  filter_upwards [controls, rosen_sampling_points_eventually_mem left right hl hr] with n bound samples
  obtain ⟨slow_mem, fast_mem⟩ := samples
  let a : ℝ := (n : ℝ) + 1
  have positive : 0 < a := by dsimp [a]; positivity
  have large : 1 ≤ a := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have amplitude :=
    (rosen_metric_amplitude_lower_at_peak a positive (B n) (fun t ht => (hb n t ht).1) (hsub slow_mem)).trans
      (bound.2 _ slow_mem).1
  have hessian :=
    (rosen_metric_hessian_lower_at_fast_peak a large (B n) _ isOpen_Ioo (hB n) inside (hb n)
      (hsub fast_mem)).trans (bound.2 _ fast_mem).2
  refine ⟨bound.1, ?_, hessian⟩
  change (Real.cos (1 / 2))^2 / 2 / a ≤ δ n
  rw [div_div]
  exact amplitude

open MeasureTheory

def rosenScaleBox (left right : ℝ) : Set (Fin 4 → ℝ) :=
  Set.pi univ (fun i => if i = 0 then Icc left right else Icc (-1) 1)

theorem rosenScaleBox_subset_closure_interior (left right : ℝ) (hlt : left < right) :
    rosenScaleBox left right ⊆ closure (interior (rosenScaleBox left right)) := by
  let O : Set (Fin 4 → ℝ) := Set.pi univ (fun i => if i = 0 then Ioo left right else Ioo (-1) 1)
  have open_O : IsOpen O := by
    refine isOpen_set_pi finite_univ fun i _ => ?_
    split <;> exact isOpen_Ioo
  have O_subset : O ⊆ rosenScaleBox left right := by
    intro x hx i hi
    have member := hx i hi
    change x i ∈ (if i = 0 then Ioo left right else Ioo (-1) 1) at member
    change x i ∈ (if i = 0 then Icc left right else Icc (-1) 1)
    split_ifs at member ⊢ <;> exact ⟨member.1.le, member.2.le⟩
  have closure_O : closure O = rosenScaleBox left right := by
    dsimp only [O, rosenScaleBox]
    rw [closure_pi_set]
    refine Set.pi_congr rfl fun i _ => ?_
    split_ifs
    · exact closure_Ioo hlt.ne
    · exact closure_Ioo (by norm_num)
  calc
    rosenScaleBox left right = closure O := closure_O.symm
    _ ⊆ closure (interior (rosenScaleBox left right)) :=
      closure_mono (open_O.subset_interior_iff.mpr O_subset)

theorem rosenScaleBox_pointwise_of_essential_bound (left right : ℝ) (hlt : left < right)
    (f : (Fin 4 → ℝ) → ℝ) (hf : ContinuousOn f (rosenScaleBox left right))
    (C : ℝ) (hC : 0 ≤ C)
    (h : eLpNormEssSup f (volume.restrict (rosenScaleBox left right)) ≤ ENNReal.ofReal C) :
    ∀ point ∈ rosenScaleBox left right, |f point| ≤ C := by
  have aeb : ∀ᵐ x ∂(volume.restrict (rosenScaleBox left right)), |f x| ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (rosenScaleBox left right))]
      with x hx
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    simpa only [← Real.norm_eq_abs, ofReal_norm] using hx.trans h
  have aeeq : (fun x => max |f x| C) =ᵐ[volume.restrict (rosenScaleBox left right)] fun _ => C :=
    aeb.mono fun _ hx => max_eq_right hx
  have continuous_max : ContinuousOn (fun x => max |f x| C) (rosenScaleBox left right) :=
    hf.abs.sup continuousOn_const
  have pointwise := Measure.eqOn_of_ae_eq aeeq continuous_max continuousOn_const
    (rosenScaleBox_subset_closure_interior left right hlt)
  exact fun x hx => (le_max_left |f x| C).trans_eq (pointwise hx)

def rosenMetricInCoordinates (pulled : Bool) (B ψ : ℝ → ℝ) (point : Fin 4 → ℝ) : CoordinateMetric :=
  if pulled then pulledRosenField B ψ point else originalRosenField B ψ point

theorem rosenMetricInCoordinates_xx (pulled : Bool) (B ψ : ℝ → ℝ) (point : Fin 4 → ℝ) :
    rosenMetricInCoordinates pulled B ψ point 2 2 = screenX (B (point 0)) (ψ (point 0)) := by
  cases pulled <;> rfl

theorem rosenMetricInCoordinates_zz (pulled : Bool) (B ψ : ℝ → ℝ) (point : Fin 4 → ℝ) :
    rosenMetricInCoordinates pulled B ψ point 3 3 = screenZ (B (point 0)) (ψ (point 0)) := by
  cases pulled <;> rfl

private def axialPoint (u : ℝ) (i : Fin 4) : ℝ := if i = 0 then u else 0

private theorem axialPoint_mem {left right u : ℝ} (hu : u ∈ Icc left right) :
    axialPoint u ∈ rosenScaleBox left right := by
  intro i _
  by_cases hi : i = 0
  · simpa [axialPoint, hi] using hu
  · simp [axialPoint, hi]

private theorem time_mapsTo_box {left right : ℝ} :
    Set.MapsTo (fun x : Fin 4 → ℝ => x 0) (rosenScaleBox left right) (Icc left right) := by
  intro point hp
  simpa using hp 0 (mem_univ 0)

theorem rosen_no_common_essential_metric_scale (B : ℕ → ℝ → ℝ)
    (hB : ∀ n, ContDiffOn ℝ 2 (B n) (Ioo (-(1 / 3) : ℝ) (1 / 3)))
    (hb : ∀ n u, u ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
      Real.cos (2 * u) ≤ B n u ∧ B n u ≤ 1 ∧ |deriv (B n) u| ≤ 1 ∧ |deriv (deriv (B n)) u| ≤ 4)
    (pulled : Bool) (left right : ℝ) (hl : left < 0) (hr : 0 < right)
    (hsub : Icc left right ⊆ Icc (-(1 / 4) : ℝ) (1 / 4)) :
    let F := rosenMetricInCoordinates pulled
    let ψ := fun (n : ℕ) => phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))
    let μ := volume.restrict (rosenScaleBox left right)
    ¬ ∃ δ : ℕ → ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      0 < δ n ∧
      eLpNormEssSup (fun point =>
        max |F (B n) (ψ n) point 2 2 - F Real.cos (fun _ => 0) point 2 2|
            |F (B n) (ψ n) point 3 3 - F Real.cos (fun _ => 0) point 3 3|) μ ≤ ENNReal.ofReal (δ n) ∧
      eLpNormEssSup (fun point => deriv (deriv (fun t =>
        F (B n) (ψ n) (Function.update point 0 t) 2 2)) (point 0)) μ ≤ ENNReal.ofReal (C / δ n) := by
  dsimp only
  rintro ⟨δ, C, nonneg_C, control⟩
  let J := rosenScaleBox left right
  let U := Ioo (-(1 / 3) : ℝ) (1 / 3)
  let F := rosenMetricInCoordinates pulled
  let ψ (n : ℕ) := phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))
  have time_continuous : ContinuousOn (fun x : Fin 4 → ℝ => x 0) J := (continuous_apply 0).continuousOn
  have time_into_U : Set.MapsTo (fun x : Fin 4 → ℝ => x 0) J U := by
    intro x hx
    obtain ⟨lo, hi⟩ := hsub (time_mapsTo_box hx)
    exact ⟨by linarith, by linarith⟩
  apply rosen_no_common_metric_scale B hB hb left right hl hr hsub
  refine ⟨δ, C, ?_⟩
  filter_upwards [control] with n hn
  obtain ⟨positive_δ, amplitude, second_bound⟩ := hn
  let X (u : ℝ) := screenX (B n u) (ψ n u)
  let Z (u : ℝ) := screenZ (B n u) (ψ n u)
  let amp (u : ℝ) := max |X u - (Real.cos u)^2| |Z u - (Real.cos u)^2|
  have regular_ψ : ContDiff ℝ 2 (ψ n) := by unfold ψ phase scaledSine; fun_prop
  have regular_X : ContDiffOn ℝ 2 X U :=
    ((hB n).pow 2).mul ((contDiffOn_const.mul regular_ψ.contDiffOn).exp)
  have regular_Z : ContDiffOn ℝ 2 Z U :=
    ((hB n).pow 2).mul ((contDiffOn_const.mul regular_ψ.contDiffOn).exp)
  have continuous_amp : ContinuousOn amp U := by
    have baseline : ContinuousOn (fun u : ℝ => (Real.cos u)^2) U := Real.continuous_cos.continuousOn.pow 2
    exact (regular_X.continuousOn.sub baseline).abs.sup (regular_Z.continuousOn.sub baseline).abs
  have continuous_second : ContinuousOn (deriv (deriv X)) U :=
    (regular_X.deriv_of_isOpen (m := 1) isOpen_Ioo (by norm_num)).continuousOn_deriv_of_isOpen
      isOpen_Ioo (by norm_num)
  have reduced_amplitude :
      eLpNormEssSup (fun x : Fin 4 → ℝ => amp (x 0)) (volume.restrict J) ≤ ENNReal.ofReal (δ n) := by
    change eLpNormEssSup (fun x => max |F (B n) (ψ n) x 2 2 - F Real.cos (fun _ => 0) x 2 2|
      |F (B n) (ψ n) x 3 3 - F Real.cos (fun _ => 0) x 3 3|) (volume.restrict J) ≤ _ at amplitude
    simpa [F, X, Z, amp, rosenMetricInCoordinates_xx, rosenMetricInCoordinates_zz, screenX, screenZ]
      using amplitude
  have slice (point : Fin 4 → ℝ) :
      (fun u => F (B n) (ψ n) (Function.update point 0 u) 2 2) = X := by
    funext u
    simp only [F, rosenMetricInCoordinates_xx, Function.update_self, X]
  have reduced_second :
      eLpNormEssSup (fun x : Fin 4 → ℝ => deriv (deriv X) (x 0)) (volume.restrict J) ≤
        ENNReal.ofReal (C / δ n) := by
    change eLpNormEssSup (fun x =>
      deriv (deriv (fun u => F (B n) (ψ n) (Function.update x 0 u) 2 2)) (x 0))
      (volume.restrict J) ≤ _ at second_bound
    simpa only [slice] using second_bound
  have pointwise_amp := rosenScaleBox_pointwise_of_essential_bound left right (hl.trans hr)
    _ (continuous_amp.comp time_continuous time_into_U) _ positive_δ.le reduced_amplitude
  have pointwise_second := rosenScaleBox_pointwise_of_essential_bound left right (hl.trans hr)
    _ (continuous_second.comp time_continuous time_into_U) _ (div_nonneg nonneg_C positive_δ.le)
    reduced_second
  refine ⟨positive_δ, fun u hu => ?_⟩
  have in_box := axialPoint_mem hu
  have at_axis : axialPoint u 0 = u := by simp [axialPoint]
  have first := (le_abs_self _).trans (pointwise_amp (axialPoint u) in_box)
  have second := pointwise_second (axialPoint u) in_box
  exact ⟨by simpa only [Function.comp_apply, at_axis] using first,
    by simpa only [Function.comp_apply, at_axis] using second⟩

def rosenCoordinateSecondPartials (F : (Fin 4 → ℝ) → CoordinateMetric)
    (x : Fin 4 → ℝ) (a b i j : Fin 4) : ℝ :=
  deriv (fun t =>
    let y := Function.update x a t
    deriv (fun s => F (Function.update y b s) i j) (y b)) (x a)

theorem rosenCoordinateSecondPartials_same (F : (Fin 4 → ℝ) → CoordinateMetric)
    (x : Fin 4 → ℝ) (a i j : Fin 4) :
    rosenCoordinateSecondPartials F x a a i j =
      deriv (deriv (fun t => F (Function.update x a t) i j)) (x a) := by
  simp only [rosenCoordinateSecondPartials, Function.update_idem, Function.update_self]

private theorem diagonal_max_le_norm (A : Fin 4 → Fin 4 → ℝ) :
    max |A 2 2| |A 3 3| ≤ ‖A‖ := by
  have diagonal (i : Fin 4) : |A i i| ≤ ‖A‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (A i) i).trans (norm_le_pi_norm A i)
  exact max_le (diagonal 2) (diagonal 3)

private theorem hessian_entry_le_norm (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    |H 0 0 2 2| ≤ ‖H‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (H 0 0 2) 2).trans
    ((norm_le_pi_norm (H 0 0) 2).trans ((norm_le_pi_norm (H 0) 0).trans (norm_le_pi_norm H 0)))

private theorem essential_norm_mono_abs {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ} (le_bound : ∀ x, |f x| ≤ g x) (nonnegative : ∀ x, 0 ≤ g x) :
    eLpNormEssSup f μ ≤ eLpNormEssSup g μ := by
  refine eLpNormEssSup_mono_eNorm_ae (Eventually.of_forall fun x => ?_)
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (nonnegative x)]
  exact ENNReal.ofReal_le_ofReal (le_bound x)

theorem rosen_no_common_full_metric_scale (B : ℕ → ℝ → ℝ)
    (hB : ∀ n, ContDiffOn ℝ 2 (B n) (Ioo (-(1 / 3) : ℝ) (1 / 3)))
    (hb : ∀ n u, u ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
      Real.cos (2 * u) ≤ B n u ∧ B n u ≤ 1 ∧ |deriv (B n) u| ≤ 1 ∧ |deriv (deriv (B n)) u| ≤ 4)
    (pulled : Bool) (left right : ℝ) (hl : left < 0) (hr : 0 < right)
    (hsub : Icc left right ⊆ Icc (-(1 / 4) : ℝ) (1 / 4)) :
    let F := rosenMetricInCoordinates pulled
    let ψ := fun (n : ℕ) => phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))
    let μ := volume.restrict (rosenScaleBox left right)
    ¬ ∃ δ : ℕ → ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      0 < δ n ∧
      eLpNormEssSup (fun x => ‖(fun i j => F (B n) (ψ n) x i j - F Real.cos (fun _ => 0) x i j)‖) μ ≤
        ENNReal.ofReal (δ n) ∧
      eLpNormEssSup (fun x => ‖rosenCoordinateSecondPartials (F (B n) (ψ n)) x‖) μ ≤
        ENNReal.ofReal (C / δ n) := by
  dsimp only
  rintro ⟨δ, C, nonneg_C, bounds⟩
  let F := rosenMetricInCoordinates pulled
  let ψ (n : ℕ) := phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))
  let μ := volume.restrict (rosenScaleBox left right)
  apply rosen_no_common_essential_metric_scale B hB hb pulled left right hl hr hsub
  refine ⟨δ, C, nonneg_C, ?_⟩
  filter_upwards [bounds] with n hn
  obtain ⟨positive_δ, amplitude, second_partials⟩ := hn
  let A (x : Fin 4 → ℝ) (i j : Fin 4) := F (B n) (ψ n) x i j - F Real.cos (fun _ => 0) x i j
  let H := rosenCoordinateSecondPartials (F (B n) (ψ n))
  have amplitude_le : eLpNormEssSup (fun x => max |A x 2 2| |A x 3 3|) μ ≤
      eLpNormEssSup (fun x => ‖A x‖) μ := by
    refine essential_norm_mono_abs μ (fun x => ?_) (fun _ => norm_nonneg _)
    rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg _))]
    exact diagonal_max_le_norm (A x)
  have derivative_le : eLpNormEssSup (fun x =>
      deriv (deriv (fun t => F (B n) (ψ n) (Function.update x 0 t) 2 2)) (x 0)) μ ≤
      eLpNormEssSup (fun x => ‖H x‖) μ := by
    refine essential_norm_mono_abs μ (fun x => ?_) (fun _ => norm_nonneg _)
    rw [← rosenCoordinateSecondPartials_same]
    exact hessian_entry_le_norm (H x)
  exact ⟨positive_δ, amplitude_le.trans amplitude, derivative_le.trans second_partials⟩

theorem rosenScaleBox_point_le_essential_norm (left right : ℝ) (hlt : left < right)
    (f : (Fin 4 → ℝ) → ℝ) (hf : ContinuousOn f (rosenScaleBox left right))
    (x : Fin 4 → ℝ) (hx : x ∈ rosenScaleBox left right) :
    ENNReal.ofReal |f x| ≤ eLpNormEssSup f (volume.restrict (rosenScaleBox left right)) := by
  let E := eLpNormEssSup f (volume.restrict (rosenScaleBox left right))
  change ENNReal.ofReal |f x| ≤ E
  by_cases hE : E = ⊤
  · exact hE.symm ▸ le_top
  · have as_real : ENNReal.ofReal E.toReal = E := ENNReal.ofReal_toReal hE
    have bound := rosenScaleBox_pointwise_of_essential_bound left right hlt f hf E.toReal
      ENNReal.toReal_nonneg (le_of_eq as_real.symm) x hx
    exact (ENNReal.ofReal_le_ofReal bound).trans_eq as_real

theorem rosen_full_metric_essential_lower_bounds (B : ℕ → ℝ → ℝ)
    (hB : ∀ n, ContDiffOn ℝ 2 (B n) (Ioo (-(1 / 3) : ℝ) (1 / 3)))
    (hb : ∀ n u, u ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
      Real.cos (2 * u) ≤ B n u ∧ B n u ≤ 1 ∧ |deriv (B n) u| ≤ 1 ∧ |deriv (deriv (B n)) u| ≤ 4)
    (pulled : Bool) (left right : ℝ) (hl : left < 0) (hr : 0 < right)
    (hsub : Icc left right ⊆ Icc (-(1 / 4) : ℝ) (1 / 4)) :
    let F := rosenMetricInCoordinates pulled
    let ψ := fun (n : ℕ) => phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))
    let μ := volume.restrict (rosenScaleBox left right)
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((Real.cos (1/2))^2 / (2 * ((n : ℝ) + 1))) ≤
        eLpNormEssSup (fun x => ‖(fun i j => F (B n) (ψ n) x i j - F Real.cos (fun _ => 0) x i j)‖) μ ∧
      ENNReal.ofReal (2 * Real.exp (-4) * (Real.cos (1/2))^2 * Real.exp ((n : ℝ) + 1) - 42 * Real.exp 4) ≤
        eLpNormEssSup (fun x => ‖rosenCoordinateSecondPartials (F (B n) (ψ n)) x‖) μ := by
  dsimp only
  let F := rosenMetricInCoordinates pulled
  let J := rosenScaleBox left right
  let U := Ioo (-(1 / 3) : ℝ) (1 / 3)
  let μ := volume.restrict J
  have inside : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ U := by
    intro u hu
    exact ⟨lt_of_lt_of_le (by norm_num) hu.1, lt_of_le_of_lt hu.2 (by norm_num)⟩
  have continuous_time : ContinuousOn (fun x : Fin 4 → ℝ => x 0) J :=
    (continuous_apply 0).continuousOn
  have time_into : MapsTo (fun x : Fin 4 → ℝ => x 0) J U :=
    time_mapsTo_box.mono_right (hsub.trans inside)
  filter_upwards [rosen_sampling_points_eventually_mem left right hl hr] with n samples
  obtain ⟨slow_in, fast_in⟩ := samples
  let a : ℝ := (n : ℝ) + 1
  let ψ := phase a (Real.exp a)
  let A (x : Fin 4 → ℝ) (i j : Fin 4) := F (B n) ψ x i j - F Real.cos (fun _ => 0) x i j
  let H := rosenCoordinateSecondPartials (F (B n) ψ)
  let X (u : ℝ) := screenX (B n u) (ψ u)
  let Z (u : ℝ) := screenZ (B n u) (ψ u)
  let amp (u : ℝ) := max |X u - (Real.cos u)^2| |Z u - (Real.cos u)^2|
  let f (x : Fin 4 → ℝ) := amp (x 0)
  let d (x : Fin 4 → ℝ) := deriv (deriv X) (x 0)
  have smooth_ψ : ContDiff ℝ 2 ψ := by unfold ψ phase scaledSine; fun_prop
  have smooth_X : ContDiffOn ℝ 2 X U := ((hB n).pow 2).mul ((contDiffOn_const.mul smooth_ψ.contDiffOn).exp)
  have smooth_Z : ContDiffOn ℝ 2 Z U := ((hB n).pow 2).mul ((contDiffOn_const.mul smooth_ψ.contDiffOn).exp)
  have continuous_f : ContinuousOn f J := by
    have baseline : ContinuousOn (fun u : ℝ => (Real.cos u)^2) U := Real.continuous_cos.continuousOn.pow 2
    have h : ContinuousOn amp U :=
      (smooth_X.continuousOn.sub baseline).abs.sup (smooth_Z.continuousOn.sub baseline).abs
    exact h.comp continuous_time time_into
  have continuous_d : ContinuousOn d J :=
    ((smooth_X.deriv_of_isOpen (m := 1) isOpen_Ioo (by norm_num)).continuousOn_deriv_of_isOpen
      isOpen_Ioo (by norm_num)).comp continuous_time time_into
  have f_le (x : Fin 4 → ℝ) : |f x| ≤ ‖A x‖ := by
    have eq_amp : f x = max |A x 2 2| |A x 3 3| := by
      simp [f, amp, A, F, X, Z, rosenMetricInCoordinates_xx, rosenMetricInCoordinates_zz, screenX, screenZ]
    rw [eq_amp, abs_of_nonneg (le_max_of_le_left (abs_nonneg _))]
    exact diagonal_max_le_norm (A x)
  have d_le (x : Fin 4 → ℝ) : |d x| ≤ ‖H x‖ := by
    have slice : (fun u => F (B n) ψ (Function.update x 0 u) 2 2) = X := by
      funext u
      simp only [F, rosenMetricInCoordinates_xx, Function.update_self, X]
    have eq_d : H x 0 0 2 2 = d x := by
      unfold H
      rw [rosenCoordinateSecondPartials_same, slice]
    rw [← eq_d]
    exact hessian_entry_le_norm (H x)
  let slow := Real.pi / (2 * a)
  let fast := Real.pi / (2 * Real.exp a)
  have slow_time : axialPoint slow 0 = slow := by simp [axialPoint]
  have fast_time : axialPoint fast 0 = fast := by simp [axialPoint]
  have positive_a : 0 < a := by dsimp [a]; positivity
  have large_a : 1 ≤ a := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have amplitude :
      (Real.cos (1/2))^2 / (2 * a) ≤ |f (axialPoint slow)| := by
    change _ ≤ |amp (axialPoint slow 0)|
    rw [slow_time]
    exact (rosen_metric_amplitude_lower_at_peak a positive_a (B n) (fun u hu => (hb n u hu).1)
      (hsub slow_in)).trans (le_abs_self _)
  have second :
      2 * Real.exp (-4) * (Real.cos (1/2))^2 * Real.exp a - 42 * Real.exp 4 ≤
        |d (axialPoint fast)| := by
    change _ ≤ |deriv (deriv X) (axialPoint fast 0)|
    rw [fast_time]
    exact rosen_metric_hessian_lower_at_fast_peak a large_a (B n) U isOpen_Ioo (hB n) inside (hb n) (hsub fast_in)
  exact ⟨(ENNReal.ofReal_le_ofReal amplitude).trans
      ((rosenScaleBox_point_le_essential_norm left right (hl.trans hr) f continuous_f (axialPoint slow)
        (axialPoint_mem slow_in)).trans (essential_norm_mono_abs μ f_le (fun _ => norm_nonneg _))),
    (ENNReal.ofReal_le_ofReal second).trans
      ((rosenScaleBox_point_le_essential_norm left right (hl.trans hr) d continuous_d (axialPoint fast)
        (axialPoint_mem fast_in)).trans (essential_norm_mono_abs μ d_le (fun _ => norm_nonneg _)))⟩

theorem abs_exp_phase_le (a u : ℝ) (ha : 0 < a) :
    |phase a (Real.exp a) u| ≤ 2 / a := by
  have slow : |scaledSine a u| ≤ 1 / a := by
    simpa only [abs_of_pos ha] using abs_scaledSine_le a u
  have order : a ≤ Real.exp a := by linarith [two_mul_le_exp_of_nonneg a ha.le]
  have fast : |scaledSine (Real.exp a) u| ≤ 1 / a := by
    refine (abs_scaledSine_le (Real.exp a) u).trans ?_
    rw [abs_of_pos (Real.exp_pos a)]
    exact one_div_le_one_div_of_le ha order
  exact (abs_add_le _ _).trans ((add_le_add slow fast).trans_eq (by ring))

private theorem polarizedScreen_hasDerivAt (B ψ : ℝ → ℝ) (u σ : ℝ)
    (hB : DifferentiableAt ℝ B u) (hψ : DifferentiableAt ℝ ψ u) :
    HasDerivAt (fun t => (B t)^2 * Real.exp (σ * ψ t))
      ((2 * B u * deriv B u + (B u)^2 * (σ * deriv ψ u)) *
        Real.exp (σ * ψ u)) u := by
  have product := (hB.hasDerivAt.pow 2).mul (hψ.hasDerivAt.const_mul σ).exp
  change HasDerivAt (fun t => (B t)^2 * Real.exp (σ * ψ t)) _ u at product
  convert product using 1
  simp only [Nat.reduceSub, pow_one, Pi.pow_apply]
  ring

private theorem polarizedScreen_first_bound (B : ℝ → ℝ) (u σ : ℝ)
    (n : ℕ) (hσ : |σ| ≤ 2) (hB : |B u| ≤ 1) (hB' : |deriv B u| ≤ 1) :
    let ψ := phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))
    |(2 * B u * deriv B u + (B u)^2 * (σ * deriv ψ u)) *
        Real.exp (σ * ψ u)| ≤ 6 * Real.exp 4 := by
  let a : ℝ := (n : ℝ) + 1
  let ψ := phase a (Real.exp a)
  have large_a : 1 ≤ a := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have positive_a : 0 < a := by linarith
  have small_ψ : |ψ u| ≤ 2 := abs_exp_phase_le_two a u large_a
  have small_deriv : |deriv ψ u| ≤ 2 := abs_exp_phase_deriv_le_two a u positive_a
  have exponent : |σ * ψ u| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul hσ small_ψ (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have exp_bound : Real.exp (σ * ψ u) ≤ Real.exp 4 :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans exponent)
  have square : |B u| ^ 2 ≤ 1 :=
    ((sq_le_sq₀ (abs_nonneg _) zero_le_one).2 hB).trans_eq (by norm_num)
  have first : |2 * B u * deriv B u| ≤ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num)) hB'
      (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have second : |(B u)^2 * (σ * deriv ψ u)| ≤ 4 := by
    rw [abs_mul, abs_pow, abs_mul]
    exact (mul_le_mul square (mul_le_mul hσ small_deriv (abs_nonneg _) (by norm_num))
      (by positivity) zero_le_one).trans_eq (by norm_num)
  change |(2 * B u * deriv B u + (B u)^2 * (σ * deriv ψ u)) * Real.exp (σ * ψ u)| ≤ _
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have total : |2 * B u * deriv B u + (B u)^2 * (σ * deriv ψ u)| ≤ 6 :=
    (abs_add_le _ _).trans (by linarith only [first, second])
  exact mul_le_mul total exp_bound (Real.exp_pos _).le (by norm_num)

private theorem polarizedScreen_uniform (B : ℕ → ℝ → ℝ) (σ : ℝ) (hσ : |σ| ≤ 2)
    (hB : ∀ n u, u ∈ Icc (-(1 / 4) : ℝ) (1 / 4) → |B n u| ≤ 1)
    (hlim : TendstoUniformlyOn B Real.cos atTop (Icc (-(1 / 4) : ℝ) (1 / 4))) :
    TendstoUniformlyOn
      (fun n u => (B n u)^2 * Real.exp (σ * phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1)) u))
      (fun u => (Real.cos u)^2) atTop (Icc (-(1 / 4) : ℝ) (1 / 4)) := by
  rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
  intro ε hε
  have exp_continuous : ContinuousAt Real.exp (0 : ℝ) := Real.continuous_exp.continuousAt
  obtain ⟨δ, positive_δ, exp_close⟩ := Metric.continuousAt_iff.mp exp_continuous (ε / 2) (by positivity)
  have rate : Tendsto (fun n : ℕ => 4 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 : ℝ)
  filter_upwards [hlim (ε / 4) (by positivity), Metric.tendsto_nhds.mp rate δ positive_δ]
    with n hn decay u hu
  let a : ℝ := (n : ℝ) + 1
  let θ := σ * phase a (Real.exp a) u
  let b := B n u
  let c := Real.cos u
  have positive_a : 0 < a := by dsimp [a]; positivity
  have θ_bound : |θ| ≤ 4 * (1 / a) := by
    dsimp only [θ]
    rw [abs_mul]
    exact (mul_le_mul hσ (abs_exp_phase_le a u positive_a) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have θ_small : dist θ 0 < δ := by
    rw [Real.dist_eq, sub_zero]
    have nonneg : 0 ≤ 4 * (1 / ((n : ℝ) + 1)) := by positivity
    exact θ_bound.trans_lt (by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg nonneg] using decay)
  have exp_difference : |Real.exp θ - 1| < ε / 2 := by
    simpa only [Real.dist_eq, Real.exp_zero] using exp_close θ_small
  have b_close : |b - c| < ε / 4 := by
    simpa only [Real.dist_eq, abs_sub_comm, b, c] using hn u hu
  have b_cap := hB n u hu
  have c_cap := Real.abs_cos_le_one u
  have squared_cap : |b ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact ((sq_le_sq₀ (abs_nonneg b) zero_le_one).2 b_cap).trans_eq (by norm_num)
  have square_difference : |b ^ 2 - c ^ 2| ≤ 2 * |b - c| := by
    rw [show b ^ 2 - c ^ 2 = (b - c) * (b + c) by ring, abs_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith [b_cap, c_cap])) (abs_nonneg _)
  have weighted : |b^2 * (Real.exp θ - 1)| ≤ |Real.exp θ - 1| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right squared_cap (abs_nonneg _)).trans_eq (one_mul _)
  change dist (c^2) (b^2 * Real.exp θ) < ε
  rw [dist_comm, Real.dist_eq, show b^2 * Real.exp θ - c^2 =
    b^2 * (Real.exp θ - 1) + (b^2 - c^2) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith)

theorem originalRosen_uniform_metric (B : ℕ → ℝ → ℝ)
    (hB : ∀ n u, u ∈ Icc (-(1 / 4) : ℝ) (1 / 4) → |B n u| ≤ 1)
    (hlim : TendstoUniformlyOn B Real.cos atTop (Icc (-(1 / 4) : ℝ) (1 / 4))) :
    TendstoUniformlyOn
      (fun n (point : Fin 4 → ℝ) (i j : Fin 4) =>
        originalRosenField (B n) (phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))) point i j)
      (fun (point : Fin 4 → ℝ) (i j : Fin 4) => originalRosenField Real.cos (fun _ => 0) point i j)
      atTop {point | point 0 ∈ Icc (-(1 / 4) : ℝ) (1 / 4)} := by
  have X := polarizedScreen_uniform B 2 (by norm_num) hB hlim
  have Z := polarizedScreen_uniform B (-2) (by norm_num) hB hlim
  rw [Metric.tendstoUniformlyOn_iff] at X Z ⊢
  intro ε hε
  have positive : 0 < ε / 2 := by positivity
  filter_upwards [X (ε / 2) positive, Z (ε / 2) positive] with n error_X error_Z p hp
  refine ((dist_pi_le_iff positive.le).2 fun i => (dist_pi_le_iff positive.le).2 fun j => ?_).trans_lt ?_
  · have x := (error_X (p 0) hp).le
    have z := (error_Z (p 0) hp).le
    simp only [neg_mul] at z
    fin_cases i <;> fin_cases j <;> simp [originalRosenField, screenX, screenZ, positive.le, x, z]
  · linarith

private theorem constant_entry_has_bounded_derivative (c t C : ℝ) (hC : 0 ≤ C) :
    ∃ d : ℝ, HasDerivAt (fun _ : ℝ => c) d t ∧ |d| ≤ C :=
  ⟨0, hasDerivAt_const t c, by simpa only [abs_zero] using hC⟩

theorem originalRosen_first_coordinates (B : ℕ → ℝ → ℝ)
    (hB : ∀ n u, u ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
      DifferentiableAt ℝ (B n) u ∧ |B n u| ≤ 1 ∧ |deriv (B n) u| ≤ 1) :
    ∀ (n : ℕ) (point : Fin 4 → ℝ), point 0 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
      ∀ i j k : Fin 4, ∃ d : ℝ,
        HasDerivAt (fun t => originalRosenField (B n)
          (phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))) (Function.update point k t) i j)
          d (point k) ∧ |d| ≤ 6 * Real.exp 4 := by
  intro n p hp i j k
  let a : ℝ := (n : ℝ) + 1
  let ψ := phase a (Real.exp a)
  change ∃ d : ℝ, HasDerivAt (fun t =>
    originalRosenField (B n) ψ (Function.update p k t) i j) d (p k) ∧ |d| ≤ _
  have positive_a : 0 < a := by dsimp [a]; positivity
  have differentiable_ψ : DifferentiableAt ℝ ψ (p 0) :=
    (phase_hasDerivAt a (Real.exp a) (p 0) positive_a.ne' (Real.exp_pos a).ne').differentiableAt
  obtain ⟨differentiable_B, small_B, small_deriv⟩ := hB n (p 0) hp
  have X : ∃ d, HasDerivAt (fun t => screenX (B n t) (ψ t)) d (p 0) ∧
      |d| ≤ 6 * Real.exp 4 :=
    ⟨_, polarizedScreen_hasDerivAt (B n) ψ (p 0) 2 differentiable_B differentiable_ψ,
      polarizedScreen_first_bound (B n) (p 0) 2 n (by norm_num) small_B small_deriv⟩
  have Z : ∃ d, HasDerivAt (fun t => screenZ (B n t) (ψ t)) d (p 0) ∧
      |d| ≤ 6 * Real.exp 4 :=
    ⟨_, polarizedScreen_hasDerivAt (B n) ψ (p 0) (-2) differentiable_B differentiable_ψ,
      polarizedScreen_first_bound (B n) (p 0) (-2) n (by norm_num) small_B small_deriv⟩
  have const (c t : ℝ) := constant_entry_has_bounded_derivative c t (6 * Real.exp 4) (by positivity)
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [originalRosenField, Function.update_of_ne, X, Z, const]

private theorem regular_jet_on_quarter {B : ℝ → ℝ}
    (hB : ContDiffOn ℝ ∞ B (Ioo (-(1 / 3) : ℝ) (1 / 3)))
    {u : ℝ} (hu : u ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) :
    DifferentiableAt ℝ B u ∧ DifferentiableAt ℝ (deriv B) u := by
  have interior : u ∈ Ioo (-(1 / 3) : ℝ) (1 / 3) :=
    ⟨lt_of_lt_of_le (by norm_num) hu.1, lt_of_le_of_lt hu.2 (by norm_num)⟩
  have nhds := isOpen_Ioo.mem_nhds interior
  have smooth := contDiffOn_infty.mp hB 2
  have smooth_derivative := smooth.deriv_of_isOpen (m := 1) isOpen_Ioo (by norm_num)
  exact ⟨(smooth.contDiffAt nhds).differentiableAt (by norm_num),
    (smooth_derivative.contDiffAt nhds).differentiableAt (by norm_num)⟩

theorem exists_smooth_rosen_sequence_c1_zero_source_and_original_metric :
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
        (Icc (-(1 / 4) : ℝ) (1 / 4)) ∧
      let ψ := fun n : ℕ => phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))
      (∀ (n : ℕ) (point : Fin 4 → ℝ), point 0 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
        let J := coordinateJacobian (rosenCoordinates (B n)) point
        (J.transpose * originalRosenField (B n) (ψ n) (rosenCoordinates (B n) point) * J =
          pulledRosenField (B n) (ψ n) point) ∧ ∀ i, contractedSource (B n) (ψ n) point i = 0) ∧
      TendstoUniformlyOn
        (fun n (point : Fin 4 → ℝ) (i j : Fin 4) => originalRosenField (B n) (ψ n) point i j)
        (fun (point : Fin 4 → ℝ) (i j : Fin 4) => originalRosenField Real.cos (fun _ => 0) point i j)
        atTop {point | point 0 ∈ Icc (-(1 / 4) : ℝ) (1 / 4)} ∧
      ∀ (n : ℕ) (point : Fin 4 → ℝ), point 0 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
        ∀ i j k : Fin 4, ∃ d : ℝ,
          HasDerivAt (fun t => originalRosenField (B n) (ψ n) (Function.update point k t) i j)
            d (point k) ∧ |d| ≤ 6 * Real.exp 4 := by
  obtain ⟨B, initial, slope, smooth, equation, bounds, limit, limit_deriv, zero_source⟩ :=
    exists_smooth_rosen_sequence_c1_and_zero_source
  have amplitude (n : ℕ) (u : ℝ) (hu : u ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) : |B n u| ≤ 1 := by
    obtain ⟨positive, lower, upper, _, _⟩ := bounds n u hu
    rwa [abs_of_pos (positive.trans_le lower)]
  exact ⟨B, initial, slope, smooth, equation, bounds, limit, limit_deriv, zero_source,
    originalRosen_uniform_metric B amplitude limit,
    originalRosen_first_coordinates B fun n u hu =>
      ⟨(regular_jet_on_quarter (smooth n) hu).1, amplitude n u hu, (bounds n u hu).2.2.2.1⟩⟩

private theorem pulledMetricAt_dist_le (b b' d d' v s s' t t' e : ℝ) (nonneg_e : 0 ≤ e)
    (b_bound : dist b b' ≤ e) (d_bound : dist (-2 * d * v) (-2 * d' * v) ≤ e)
    (s_bound : dist s s' ≤ e) (t_bound : dist t t' ≤ e) :
    dist (fun i j => pulledMetricAt b d v s t i j)
      (fun i j => pulledMetricAt b' d' v s' t' i j) ≤ e := by
  have diag : dist (2 * d * v) (2 * d' * v) ≤ e := by
    simpa only [neg_mul, dist_neg_neg] using d_bound
  refine (dist_pi_le_iff nonneg_e).2 fun i => (dist_pi_le_iff nonneg_e).2 fun j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [pulledMetricAt, nonneg_e, diag, b_bound, s_bound, t_bound]

theorem pulledRosen_uniform_metric (B : ℕ → ℝ → ℝ)
    (hB : ∀ n u, u ∈ Icc (-(1 / 4) : ℝ) (1 / 4) → |B n u| ≤ 1)
    (hlim : TendstoUniformlyOn B Real.cos atTop (Icc (-(1 / 4) : ℝ) (1 / 4)))
    (hlim' : TendstoUniformlyOn (fun n => deriv (B n)) (deriv Real.cos) atTop
      (Icc (-(1 / 4) : ℝ) (1 / 4))) (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun n (point : Fin 4 → ℝ) (i j : Fin 4) =>
         pulledRosenField (B n) (phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))) point i j)
      (fun (point : Fin 4 → ℝ) (i j : Fin 4) => pulledRosenField Real.cos (fun _ => 0) point i j)
      atTop {point | point 0 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) ∧ |point 1| ≤ R} := by
  have X := polarizedScreen_uniform B 2 (by norm_num) hB hlim
  have Z := polarizedScreen_uniform B (-2) (by norm_num) hB hlim
  rw [Metric.tendstoUniformlyOn_iff] at X Z hlim hlim' ⊢
  intro ε hε
  let e := ε / 2
  let M := 2 * (R + 1)
  have positive_e : 0 < e := by dsimp [e]; positivity
  have positive_M : 0 < M := by dsimp [M]; linarith
  filter_upwards [X e positive_e, Z e positive_e, hlim e positive_e,
    hlim' (e / M) (div_pos positive_e positive_M)] with n close_X close_Z close_B close_deriv p hp
  obtain ⟨time, spatial⟩ := hp
  let ψ := phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))
  have x_bound : dist (screenX (Real.cos (p 0)) 0) (screenX (B n (p 0)) (ψ (p 0))) ≤ e := by
    simpa [screenX, ψ] using (close_X (p 0) time).le
  have z_bound : dist (screenZ (Real.cos (p 0)) 0) (screenZ (B n (p 0)) (ψ (p 0))) ≤ e := by
    simpa [screenZ, ψ] using (close_Z (p 0) time).le
  have derivative_bound : |deriv (B n) (p 0) - deriv Real.cos (p 0)| ≤ e / M := by
    simpa only [Real.dist_eq, abs_sub_comm] using (close_deriv (p 0) time).le
  have uv_bound : dist (-2 * deriv Real.cos (p 0) * p 1) (-2 * deriv (B n) (p 0) * p 1) ≤ e := by
    have factor : 2 * |p 1| ≤ M := by dsimp [M]; linarith
    rw [Real.dist_eq, show -2 * deriv Real.cos (p 0) * p 1 - -2 * deriv (B n) (p 0) * p 1 =
      (deriv (B n) (p 0) - deriv Real.cos (p 0)) * (2 * p 1) by ring,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul derivative_bound factor (by positivity) (by positivity)).trans_eq
      (div_mul_cancel₀ e positive_M.ne')
  have distance := pulledMetricAt_dist_le (Real.cos (p 0)) (B n (p 0)) (deriv Real.cos (p 0))
    (deriv (B n) (p 0)) (p 1) _ _ _ _ e positive_e.le (close_B (p 0) time).le uv_bound x_bound z_bound
  exact distance.trans_lt (half_lt_self hε)

theorem pulledRosen_first_coordinates (B : ℕ → ℝ → ℝ)
    (hB : ∀ n u, u ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
      DifferentiableAt ℝ (B n) u ∧ DifferentiableAt ℝ (deriv (B n)) u ∧
      |B n u| ≤ 1 ∧ |deriv (B n) u| ≤ 1 ∧ |deriv (deriv (B n)) u| ≤ 4)
    (R : ℝ) (hR : 0 ≤ R) :
    ∀ (n : ℕ) (point : Fin 4 → ℝ),
      point 0 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) → |point 1| ≤ R →
      ∀ i j k : Fin 4, ∃ d : ℝ,
        HasDerivAt (fun t => pulledRosenField (B n)
          (phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))) (Function.update point k t) i j)
          d (point k) ∧ |d| ≤ 8 * R + 2 + 6 * Real.exp 4 := by
  let C := 8 * R + 2 + 6 * Real.exp 4
  have one_le : 1 ≤ C := by dsimp [C]; linarith [Real.exp_pos (4 : ℝ)]
  have two_le : 2 ≤ C := by dsimp [C]; linarith [Real.exp_pos (4 : ℝ)]
  have exp_le : 6 * Real.exp 4 ≤ C := by dsimp [C]; linarith
  have R_le : 8 * R ≤ C := by dsimp [C]; linarith [Real.exp_pos (4 : ℝ)]
  intro n p time spatial i j k
  let ψ := phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))
  have original := originalRosen_first_coordinates B (fun m t ht =>
    ⟨(hB m t ht).1, (hB m t ht).2.2.1, (hB m t ht).2.2.2.1⟩) n p time
  obtain ⟨B_diff, deriv_diff, _, B_small, deriv_small⟩ := hB n (p 0) time
  have X : ∃ d, HasDerivAt (fun t => screenX (B n t) (ψ t)) d (p 0) ∧ |d| ≤ C := by
    obtain ⟨d, derivative, bounded⟩ := original 2 2 0
    exact ⟨d, by simpa [originalRosenField] using derivative, bounded.trans exp_le⟩
  have Z : ∃ d, HasDerivAt (fun t => screenZ (B n t) (ψ t)) d (p 0) ∧ |d| ≤ C := by
    obtain ⟨d, derivative, bounded⟩ := original 3 3 0
    exact ⟨d, by simpa [originalRosenField] using derivative, bounded.trans exp_le⟩
  have off_diag : ∃ d, HasDerivAt (fun t => -B n t) d (p 0) ∧ |d| ≤ C :=
    ⟨_, B_diff.hasDerivAt.neg, by rw [abs_neg]; exact B_small.trans one_le⟩
  have along_time : ∃ d, HasDerivAt (fun t => -2 * deriv (B n) t * p 1) d (p 0) ∧ |d| ≤ C := by
    refine ⟨_, (deriv_diff.hasDerivAt.const_mul (-2 : ℝ)).mul_const (p 1), ?_⟩
    rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    calc
      _ ≤ 2 * 4 * R :=
        mul_le_mul (mul_le_mul_of_nonneg_left deriv_small (by norm_num)) spatial (abs_nonneg _) (by norm_num)
      _ = 8 * R := by ring
      _ ≤ C := R_le
  have along_space :
      ∃ d, HasDerivAt (fun t => -2 * deriv (B n) (p 0) * t) d (p 1) ∧ |d| ≤ C := by
    refine ⟨-2 * deriv (B n) (p 0), ?_, ?_⟩
    · simpa only [id_eq, mul_one] using (hasDerivAt_id (p 1)).const_mul (-2 * deriv (B n) (p 0))
    · rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      exact (by linarith : 2 * |deriv (B n) (p 0)| ≤ 2).trans two_le
  have constant (c t : ℝ) := constant_entry_has_bounded_derivative c t C (zero_le_one.trans one_le)
  change ∃ d : ℝ, HasDerivAt (fun t => pulledRosenField (B n) ψ (Function.update p k t) i j)
    d (p k) ∧ |d| ≤ C
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [pulledRosenField, pulledMetricAt, Function.update_of_ne, X, Z, off_diag, constant] <;>
    first | simpa using along_time | simpa using along_space

theorem exists_smooth_rosen_sequence_c1_zero_source_and_both_metrics :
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
        (Icc (-(1 / 4) : ℝ) (1 / 4)) ∧
      let ψ := fun n : ℕ => phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))
      (∀ (n : ℕ) (point : Fin 4 → ℝ), point 0 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
        let J := coordinateJacobian (rosenCoordinates (B n)) point
        (J.transpose * originalRosenField (B n) (ψ n) (rosenCoordinates (B n) point) * J =
          pulledRosenField (B n) (ψ n) point) ∧ ∀ i, contractedSource (B n) (ψ n) point i = 0) ∧
      TendstoUniformlyOn
        (fun n (point : Fin 4 → ℝ) (i j : Fin 4) => originalRosenField (B n) (ψ n) point i j)
        (fun (point : Fin 4 → ℝ) (i j : Fin 4) => originalRosenField Real.cos (fun _ => 0) point i j)
        atTop {point | point 0 ∈ Icc (-(1 / 4) : ℝ) (1 / 4)} ∧
      (∀ (n : ℕ) (point : Fin 4 → ℝ), point 0 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
        ∀ i j k : Fin 4, ∃ d : ℝ,
          HasDerivAt (fun t => originalRosenField (B n) (ψ n) (Function.update point k t) i j)
            d (point k) ∧ |d| ≤ 6 * Real.exp 4) ∧
      ∀ R ≥ 0,
        TendstoUniformlyOn
          (fun n (point : Fin 4 → ℝ) (i j : Fin 4) => pulledRosenField (B n) (ψ n) point i j)
          (fun (point : Fin 4 → ℝ) (i j : Fin 4) => pulledRosenField Real.cos (fun _ => 0) point i j)
          atTop {point | point 0 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) ∧ |point 1| ≤ R} ∧
        ∀ (n : ℕ) (point : Fin 4 → ℝ), point 0 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) → |point 1| ≤ R →
          ∀ i j k : Fin 4, ∃ d : ℝ,
            HasDerivAt (fun t => pulledRosenField (B n) (ψ n) (Function.update point k t) i j)
              d (point k) ∧ |d| ≤ 8 * R + 2 + 6 * Real.exp 4 := by
  obtain ⟨B, initial, slope, smooth, equation, bounds, limit, limit_deriv, zero_source,
    original, original_deriv⟩ := exists_smooth_rosen_sequence_c1_zero_source_and_original_metric
  have amplitude (n : ℕ) (u : ℝ) (hu : u ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) : |B n u| ≤ 1 := by
    obtain ⟨positive, lower, upper, _, _⟩ := bounds n u hu
    rwa [abs_of_pos (positive.trans_le lower)]
  refine ⟨B, initial, slope, smooth, equation, bounds, limit, limit_deriv,
    zero_source, original, original_deriv, ?_⟩
  intro R nonneg_R
  refine ⟨pulledRosen_uniform_metric B amplitude limit limit_deriv R nonneg_R,
    pulledRosen_first_coordinates B (fun n u hu => ?_) R nonneg_R⟩
  exact ⟨(regular_jet_on_quarter (smooth n) hu).1, (regular_jet_on_quarter (smooth n) hu).2,
    amplitude n u hu, (bounds n u hu).2.2.2⟩

end AnalysisFormalization.RosenMultiscale
