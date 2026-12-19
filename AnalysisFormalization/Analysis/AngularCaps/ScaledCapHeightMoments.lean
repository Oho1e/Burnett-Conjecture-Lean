module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! # Level-set integrals at a common scaled height -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Analysis.CapFourier

open Filter MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

theorem integrated_upper_square_at_scaled_height (g : X → ℝ) (hm : Measurable g)
    {k : ℝ} (hk : 0 < k) :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in {x | t < k * g x}, (ENNReal.ofReal (g x)) ^ (2 : ℕ) ∂μ) =
      ENNReal.ofReal k * ∫⁻ x, (ENNReal.ofReal (g x)) ^ (3 : ℕ) ∂μ := by
  let integrand (t : ℝ) (x : X) := if t < k * g x then (ENNReal.ofReal (g x)) ^ (2 : ℕ) else 0
  have measurable : Measurable (Function.uncurry integrand) := by
    apply Measurable.ite (measurableSet_lt measurable_fst ((hm.comp measurable_snd).const_mul k))
    · fun_prop
    · exact measurable_const
  have x_integral (t : ℝ) : (∫⁻ x in {x | t < k * g x}, (ENNReal.ofReal (g x)) ^ (2 : ℕ) ∂μ) =
      ∫⁻ x, integrand t x ∂μ := by
    rw [← lintegral_indicator (measurableSet_lt measurable_const (hm.const_mul k))]
    rfl
  have height_integral (x : X) : (∫⁻ t in Ioi (0 : ℝ), integrand t x) =
      ENNReal.ofReal k * (ENNReal.ofReal (g x)) ^ (3 : ℕ) := by
    change (∫⁻ t in Ioi (0 : ℝ), (Iio (k * g x)).indicator (fun _ => (ENNReal.ofReal (g x)) ^ (2 : ℕ)) t) = _
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_mul hk.le, pow_succ (ENNReal.ofReal (g x)) 2]
    ac_rfl
  simp_rw [x_integral]
  rw [lintegral_lintegral_swap measurable.aemeasurable]
  simp_rw [height_integral]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem integrated_lower_power_at_scaled_height (g : X → ℝ) (hm : Measurable g)
    (hn : ∀ x, 0 ≤ g x) {k q : ℝ} (hk : 0 < k) (hq : 3 < q) :
    (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | k * g x ≤ t}, (ENNReal.ofReal (g x)) ^ q ∂μ) * ENNReal.ofReal (t ^ (2 - q))) =
      ENNReal.ofReal (k ^ (3 - q) / (q - 3)) * ∫⁻ x, (ENNReal.ofReal (g x)) ^ (3 : ℕ) ∂μ := by
  let power (x : X) := (ENNReal.ofReal (g x)) ^ q
  let weight (t : ℝ) := ENNReal.ofReal (t ^ (2 - q))
  let integrand (t : ℝ) (x : X) := if k * g x ≤ t then power x * weight t else 0
  have measurable : Measurable (Function.uncurry integrand) := by
    apply Measurable.ite (measurableSet_le ((hm.comp measurable_snd).const_mul k) measurable_fst)
    · dsimp only [power, weight]
      fun_prop
    · exact measurable_const
  have x_integral (t : ℝ) : (∫⁻ x in {x | k * g x ≤ t}, power x ∂μ) * weight t = ∫⁻ x, integrand t x ∂μ := by
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator (measurableSet_le (hm.const_mul k) measurable_const)]
    rfl
  have height_integral (x : X) : (∫⁻ t in Ioi (0 : ℝ), integrand t x) =
      ENNReal.ofReal (k ^ (3 - q) / (q - 3)) * (ENNReal.ofReal (g x)) ^ (3 : ℕ) := by
    rcases (hn x).eq_or_lt with zero | positive
    · simp [integrand, power, ← zero, ENNReal.zero_rpow_of_pos (by linarith : 0 < q)]
    have height_pos := mul_pos hk positive
    have threshold : Ici (k * g x) ∩ Ioi 0 = Ici (k * g x) :=
      inter_eq_left.mpr (fun _ ht => height_pos.trans_le ht)
    change (∫⁻ t in Ioi (0 : ℝ), (Ici (k * g x)).indicator (fun t => power x * weight t) t) = _
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, threshold,
      ← restrict_Ioi_eq_restrict_Ici, lintegral_const_mul' _ _ (by dsimp only [power]; finiteness)]
    have integrable : IntegrableOn (fun t : ℝ => t ^ (2 - q)) (Ioi (k * g x)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) height_pos
    have weight_pos : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi (k * g x))] (fun t : ℝ => t ^ (2 - q)) := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (height_pos.trans ht).le _
    change (ENNReal.ofReal (g x)) ^ q * (∫⁻ t in Ioi (k * g x), ENNReal.ofReal (t ^ (2 - q))) = _
    rw [← ofReal_integral_eq_lintegral_ofReal integrable weight_pos, integral_Ioi_rpow_of_lt (by linarith) height_pos,
      show 2 - q + 1 = 3 - q by ring, ENNReal.ofReal_rpow_of_nonneg positive.le (by linarith : 0 ≤ q),
      ← ENNReal.ofReal_pow positive.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg positive.le _),
      ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hk.le _) (by linarith))]
    congr 1
    have combine : (g x) ^ q * (k * g x) ^ (3 - q) = k ^ (3 - q) * (g x) ^ 3 := by
      rw [Real.mul_rpow hk.le positive.le, ← mul_left_comm, ← Real.rpow_add positive, show q + (3 - q) = 3 by ring]
      simp
    have denominator : q - 3 ≠ 0 := (sub_pos.mpr hq).ne'
    have negative_denominator : 3 - q ≠ 0 := (sub_neg.mpr hq).ne
    field_simp [denominator, negative_denominator]
    linear_combination (3 - q) * combine
  change (∫⁻ t in Ioi (0 : ℝ), (∫⁻ x in {x | k * g x ≤ t}, power x ∂μ) * weight t) = _
  simp_rw [x_integral]
  rw [lintegral_lintegral_swap measurable.aemeasurable]
  simp_rw [height_integral]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end AnalysisFormalization.Analysis.CapFourier
