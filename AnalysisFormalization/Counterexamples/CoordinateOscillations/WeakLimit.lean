module

public import AnalysisFormalization.Counterexamples.CoordinateOscillations.Stretch
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace AnalysisFormalization.CoordinateOscillations
open MeasureTheory Filter
open scoped ContDiff Topology
open CubicExplicit

open Real
abbrev Test := X02.SobolevTestJet.D

def mode (t : ℝ) (x : Space) := cos (t * x 1)
def pairing (φ : Test) (t : ℝ) := ∫ x, (φ : Space → ℝ) x * mode t x

theorem mode_limit (φ : Test) {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun n => pairing φ (k n)) atTop (𝓝 0) := by
  let A := ∫ x, |fderiv ℝ (φ : Space → ℝ) x (basis 1)|
  refine squeeze_zero_norm' ?_ (show Tendsto (fun n => A / k n) atTop (𝓝 0)
    from tendsto_const_nhds.div_atTop hk)
  filter_upwards [hk.eventually (Ioi_mem_atTop 0)] with n hn
  have hp : 0 < k n := hn
  have h := X02.CompactIBP.cosine_integral_bound φ.property.1 φ.property.2
    (k n • coord 1) (basis 1) (by simp [hp.ne'])
  rw [Real.norm_eq_abs]
  simpa only [pairing, mode, A, smul_apply, smul_eq_mul,coord_apply,basis_apply,
    ite_true,mul_one,abs_of_pos hp] using h

def oscillation (n : ℕ) (x : Space) :=
  4 - 2 * mode (2*n) x - 2 * mode (2*exp n) x +
    4 * mode (exp n - n) x - 4 * mode (exp n + n) x

theorem oscillation_formula (n : ℕ) (x : Space) :
    (2 * accel n (x 1)) ^ 2 = oscillation n x := by
  unfold oscillation mode accel
  rw [sub_mul, add_mul, mul_assoc 2, mul_assoc 2,cos_sub,cos_add,
    cos_two_mul',cos_two_mul']
  linear_combination 2 * (sin_sq_add_cos_sq (n * x 1)) + 2 * (sin_sq_add_cos_sq (exp n * x 1))

theorem mixed_frequency : Tendsto (fun n : ℕ => exp n - n) atTop atTop := by
  have h : Tendsto (fun n : ℕ => exp n / n) atTop atTop := by
    simpa only [Function.comp_def,pow_one] using
      (Real.tendsto_exp_div_pow_atTop 1).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_atTop_mono' _ _ tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (Ioi_mem_atTop 2), eventually_ge_atTop 1] with n hn h1
  have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  linarith [(lt_div_iff₀ hp).mp (show 2 < exp n / n from hn)]

private theorem subInt {f g : Space → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x => f x - g x) := hf.sub hg
private theorem addInt {f g : Space → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x => f x + g x) := hf.add hg

set_option maxHeartbeats 500000 in
theorem oscillation_limit (φ : Test) :
    Tendsto (fun n => ∫ x, (φ : Space → ℝ) x * oscillation n x)
      atTop (𝓝 ((∫ x, (φ : Space → ℝ) x) * 4)) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have he := Real.tendsto_exp_atTop.comp hn
  have h₁ := mode_limit φ (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2) hn)
  have h₂ := mode_limit φ (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2) he)
  have h₃ := mode_limit φ mixed_frequency
  have h₄ := mode_limit φ (show Tendsto (fun n : ℕ => exp n + n) atTop atTop from
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left (exp_pos _).le) hn)
  have h := (((tendsto_const_nhds (x := (∫ x, (φ : Space → ℝ) x) * 4)).sub
    (h₁.const_mul 2)).sub (h₂.const_mul 2)).add (h₃.const_mul 4) |>.sub (h₄.const_mul 4)
  simp only [mul_zero,sub_zero,add_zero] at h
  apply h.congr'
  filter_upwards with n
  have hi := φ.property.1.continuous.integrable_of_hasCompactSupport
    (μ := volume) φ.property.2
  have hj (t : ℝ) : Integrable (fun x => (φ : Space → ℝ) x * mode t x) :=
    (φ.property.1.continuous.mul (by unfold mode; fun_prop : Continuous (mode t))).integrable_of_hasCompactSupport
      φ.property.2.mul_right
  unfold pairing
  simp only [Function.comp_apply]
  rw [← integral_mul_const, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul]
  have t₁ := hi.mul_const (4 : ℝ)
  have t₂ := subInt t₁ ((hj (2*n)).const_mul (2 : ℝ))
  have t₃ := subInt t₂ ((hj (2*exp n)).const_mul (2 : ℝ))
  have t₄ := addInt t₃ ((hj (exp n - n)).const_mul (4 : ℝ))
  rw [← integral_sub t₁ ((hj (2*n)).const_mul (2 : ℝ)),
    ← integral_sub t₂ ((hj (2*exp n)).const_mul (2 : ℝ)),
    ← integral_add t₃ ((hj (exp n - n)).const_mul (4 : ℝ)),
    ← integral_sub t₄ ((hj (exp n + n)).const_mul (4 : ℝ))]
  apply integral_congr_ae
  filter_upwards with x
  unfold oscillation
  ring

theorem raw_square_limit (φ : Test) :
    Tendsto (fun n : ℕ => ∫ x, (φ : Space → ℝ) x * gradient n (x 1) ^ 2)
      atTop (𝓝 ((∫ x, (φ : Space → ℝ) x) * 4)) := by
  let R := fun (n : ℕ) (x : Space) => gradient n (x 1) ^ 2 - oscillation n x
  have ho (n : ℕ) : Continuous (oscillation n) := by unfold oscillation mode; fun_prop
  have hc (n : ℕ) : Continuous (R n) := by
    apply Continuous.sub _ (ho n)
    unfold gradient accel speed
    fun_prop
  have ht : Tendsto (fun n => ∫ x, (φ : Space → ℝ) x * R n x) atTop (𝓝 0) := by
    have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul 96).mul_const
      (∫ x, |(φ : Space → ℝ) x|)
    simp only [mul_zero,zero_mul] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [eventually_ge_atTop 3] with n hn
    rw [Real.norm_eq_abs]
    apply CubicDistribution.test_integral_bound φ.property.1.continuous φ.property.2 (hc n)
    intro x
    obtain ⟨_,h₁,h₂⟩ := bounds hn (x 1)
    unfold R
    rw [← oscillation_formula, sq_sub_sq, abs_mul]
    have hb : |gradient n (x 1) + 2 * accel n (x 1)| ≤ 12 :=
      (abs_add_le _ _).trans (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
                                 linarith [accel_bound n (x 1)])
    change _ ≤ 96 * (n : ℝ)⁻¹
    nlinarith [mul_le_mul h₂ hb (abs_nonneg _) (by positivity)]
  have h := ht.add (oscillation_limit φ)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with n
  erw [← integral_add ((φ.property.1.continuous.mul (hc n)).integrable_of_hasCompactSupport
      φ.property.2.mul_right)
    ((φ.property.1.continuous.mul (ho n)).integrable_of_hasCompactSupport φ.property.2.mul_right)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.mul_apply, R]
  ring

end AnalysisFormalization.CoordinateOscillations
