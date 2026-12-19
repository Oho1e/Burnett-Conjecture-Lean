module

public import AnalysisFormalization.Counterexamples.CoordinateOscillations.Cone
public import AnalysisFormalization.Counterexamples.CoordinateOscillations.WeakLimit

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace AnalysisFormalization.CoordinateOscillations
open MeasureTheory Filter
open scoped ContDiff Topology
open CubicExplicit

open scoped RealInnerProductSpace FourierTransform
open Real

def rate (n : ℕ) : Fin 6 → ℝ :=
  ![n, exp n, 2*n, 2*exp n, exp n + n, exp n - n]

def coeff (n : ℕ) : Fin 6 → ℝ :=
  ![-2, -2, -(n : ℝ)⁻¹, -(exp n)⁻¹,
    -(n : ℝ)⁻¹ - (exp n)⁻¹, -(n : ℝ)⁻¹ + (exp n)⁻¹]

theorem coeff_bound (n : ℕ) (i : Fin 6) : |coeff n i| ≤ 2 := by
  have ha : (n : ℝ)⁻¹ ≤ 1 := by
    by_cases h : n = 0
    · simp [h]
    · apply inv_le_one_of_one_le₀
      exact_mod_cast (by omega : 1 ≤ n)
  have hb : (exp n)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_exp (Nat.cast_nonneg n))
  have hc : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hd : 0 ≤ (exp n)⁻¹ := by positivity
  fin_cases i <;> norm_num [coeff, abs_le]
  all_goals first | linarith | constructor <;> linarith

theorem rate_limit (i : Fin 6) : Tendsto (fun n => rate n i) atTop atTop := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have he := Real.tendsto_exp_atTop.comp hn
  fin_cases i
  · exact hn
  · exact he
  · exact Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2) hn
  · exact Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2) he
  · exact tendsto_atTop_mono (fun n => le_add_of_nonneg_left (exp_pos (n : ℝ)).le) hn
  · exact mixed_frequency

theorem gradient_modes (n : ℕ) (s : ℝ) :
    gradient n s = ∑ i, coeff n i * sin (rate n i * s) := by
  norm_num [Fin.sum_univ_succ, coeff, rate, gradient, speed, accel]
  rw [add_mul (exp n) (n:ℝ), sub_mul (exp n) (n:ℝ), sin_add, sin_sub,
    mul_assoc 2 (n:ℝ), mul_assoc 2 (exp n), sin_two_mul, sin_two_mul]
  ring_nf

abbrev Slot := Fin 6 × Bool
def freq (n : ℕ) (j : Slot) : ℝ :=
  (if j.2 then 1 else -1) * ((2 * π)⁻¹ * rate n j.1)
def weight (n : ℕ) (j : Slot) : ℂ :=
  (if j.2 then -Complex.I else Complex.I) * coeff n j.1 / 2

theorem freq_limit (j : Slot) : Tendsto (fun n => |freq n j|) atTop atTop := by
  apply tendsto_atTop_mono _ (Tendsto.const_mul_atTop
    (by positivity : 0 < (2 * π)⁻¹) (rate_limit j.1))
  intro n
  unfold freq
  split <;> simp only [one_mul, neg_one_mul, abs_neg] <;> exact le_abs_self _

theorem weight_bound (n : ℕ) (j : Slot) : ‖weight n j‖ ≤ 1 := by
  have h := coeff_bound n j.1
  unfold weight
  split <;> simp <;> linarith

theorem signed_pair (χ : Space → ℂ) (n : ℕ) (i : Fin 6) (x : Space) :
    (∑ b : Bool, weight n (i,b) * Fourier.modulate (freq n (i,b) • basis 1) χ x) =
      χ x * ((coeff n i * sin (rate n i * x 1) : ℝ) : ℂ) := by
  have h : ⟪x, basis 1⟫ = x 1 := by
    rw [real_inner_comm]; simp [basis,EuclideanSpace.inner_single_left]
  have ph : 2 * π * ((2 * π)⁻¹ * rate n i * x 1) = rate n i * x 1 := by
    field_simp
  simp only [Fintype.sum_bool, weight, freq, ite_true, Bool.false_eq_true, ite_false,neg_one_mul,one_mul]
  simp only [
    Fourier.modulate,Circle.smul_def,smul_eq_mul,Real.fourierChar_apply,
    inner_smul_right, h,neg_mul,mul_neg,ph,Complex.ofReal_mul,
    Complex.ofReal_sin,Complex.sin]
  push_cast
  ring_nf

/-- Every fixed conic region separated from both longitudinal rays has
vanishing localized Fourier energy, including the low frequencies. -/
theorem off_axis_decay (χ : SchwartzMap Space ℂ) (R : ℝ) :
    Tendsto (fun n : ℕ => ∫ ξ in away R,
      ‖𝓕 (fun x : Space => χ x * (gradient n (x 1) : ℂ)) ξ‖ ^ 2) atTop (𝓝 0) := by
  apply (packets_decay χ R freq weight freq_limit weight_bound).congr'
  filter_upwards with n
  have h : (fun x => ∑ j, weight n j * Fourier.modulate (freq n j • basis 1) (χ : Space → ℂ) x) =
      (fun x : Space => χ x * (gradient n (x 1) : ℂ)) := by
    funext x
    rw [Fintype.sum_prod_type, gradient_modes, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => signed_pair χ n i x
  rw [h]

end AnalysisFormalization.CoordinateOscillations
