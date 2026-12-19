module

public import AnalysisFormalization.Analysis.CenteredMaximal.MaximalDistribution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! # The squared contribution below the interpolation level -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Set
open scoped ENNReal

private theorem integrate_rpow_tail (a p : ℝ) (ha : 0<a) (hp : p<2) :
    (∫⁻ t in Ioi a, ENNReal.ofReal (t^(p-3))) = ENNReal.ofReal ((2-p)⁻¹ * a^(p-2)) := by
  have exponent : p-3 < -1 := by linarith
  have integrable := integrableOn_Ioi_rpow_of_lt exponent ha
  have nonnegative : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi a)] (fun t : ℝ => t^(p-3)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (ha.trans ht).le _
  rw [← ofReal_integral_eq_lintegral_ofReal integrable nonnegative, integral_Ioi_rpow_of_lt exponent ha,
    show p-3+1=p-2 by ring]
  congr 1
  field_simp [ne_of_lt (sub_neg.mpr hp), (sub_pos.mpr hp).ne']
  ring

theorem integrated_lower_square (g : Space → ℝ) (hm : Measurable g) (hn : ∀ x, 0 ≤ g x) (p : ℝ)
    (hp : 1<p) (hp2 : p<2) :
    (∫⁻ t in Ioi (0:ℝ), (∫⁻ x in {x : Space | g x ≤ t}, (ENNReal.ofReal (g x))^2) *
      ENNReal.ofReal (t^(p-3))) =
      ENNReal.ofReal (2-p)⁻¹ * ∫⁻ x, (ENNReal.ofReal (g x))^p := by
  classical
  let weight (t : ℝ) := ENNReal.ofReal (t^(p-3))
  let square (x : Space) := (ENNReal.ofReal (g x))^2
  let F (t : ℝ) (x : Space) := if g x ≤ t then square x * weight t else 0
  have joint : Measurable (Function.uncurry F) := by
    change Measurable (fun z : ℝ × Space => if g z.2 ≤ z.1 then square z.2 * weight z.1 else 0)
    apply Measurable.ite (measurableSet_le (hm.comp measurable_snd) measurable_fst)
    · dsimp only [square, weight]; fun_prop
    · exact measurable_const
  have row (t : ℝ) : (∫⁻ x in {x : Space | g x ≤ t}, square x) * weight t = ∫⁻ x, F t x := by
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator (measurableSet_le hm measurable_const)]
    rfl
  have column (x : Space) : (∫⁻ t in Ioi (0:ℝ), F t x) =
      ENNReal.ofReal (2-p)⁻¹ * (ENNReal.ofReal (g x))^p := by
    rcases (hn x).eq_or_lt with zero|positive
    · simp [F, square, ← zero, ENNReal.zero_rpow_of_pos (by linarith : 0<p)]
    have intersection : (Ici (g x)) ∩ Ioi 0 = Ici (g x) := inter_eq_left.mpr (fun _ ht => positive.trans_le ht)
    have cut (t : ℝ) : F t x = (Ici (g x)).indicator (fun t => square x * weight t) t := rfl
    simp_rw [cut]
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, intersection,
      ← restrict_Ioi_eq_restrict_Ici, lintegral_const_mul' _ _ (by dsimp [square]; finiteness)]
    change (ENNReal.ofReal (g x))^2 * (∫⁻ t in Ioi (g x), ENNReal.ofReal (t^(p-3))) = _
    have exponent : (g x)^2 * (g x)^(p-2) = (g x)^p := by
      rw [← Real.rpow_two, ← Real.rpow_add positive]
      congr 1
      ring
    rw [integrate_rpow_tail (g x) p positive hp2]
    calc
      _ = ENNReal.ofReal ((g x)^2 * ((2-p)⁻¹ * (g x)^(p-2))) := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow positive.le]
      _ = ENNReal.ofReal ((2-p)⁻¹ * (g x)^p) := by rw [mul_left_comm, exponent]
      _ = _ := by rw [ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hp2.le)),
        ENNReal.ofReal_rpow_of_nonneg positive.le (by linarith : 0≤p)]
  change (∫⁻ t in Ioi (0:ℝ), (∫⁻ x in {x : Space | g x ≤ t}, square x) * weight t) = _
  simp_rw [row]
  rw [lintegral_lintegral_swap joint.aemeasurable]
  simp_rw [column]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end AnalysisFormalization.Analysis.SignedFourierWindow
