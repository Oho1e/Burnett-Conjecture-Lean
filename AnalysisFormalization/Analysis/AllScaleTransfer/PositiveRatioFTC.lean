module

public import AnalysisFormalization.Analysis.AllScaleTransfer.LowRatioSplit
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-! # Integral formula for a divided difference on the positive ratio strip -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Analysis.LowRatio

open Filter MeasureTheory Set
open scoped ContDiff Interval

theorem ratioScale_mapsTo_positiveWindow {U : Set Angles} {b t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    MapsTo (ratioScale t) (Window U 0 b) (Window U 0 b) := by
  intro z hz
  rw [ratioScale_apply]
  exact ⟨hz.1, mul_pos ht.1 hz.2.1, (mul_le_of_le_one_left hz.2.1.le ht.2).trans_lt hz.2.2⟩

theorem remainder_eq_integral_on_positive_plateau {U : Set Angles} {b : ℝ} (hU : IsOpen U)
    (M : Point → ℂ) (χ : ℝ → ℝ) (hχ : χ 0 = 1)
    (trace : ContinuousOn M (U ×ˢ Ico (0 : ℝ) b))
    (smooth : ContDiffOn ℝ 1 M (Window U 0 b)) (B : ℝ)
    (bounded : ∀ u ∈ Window U 0 b, ‖ratioDerivative M u‖ ≤ B)
    {z : Point} (hz : z ∈ Window U 0 b) (plateau : χ z.2 = 1) :
    remainder M χ z = ∫ t in (0 : ℝ)..1, ratioDerivative M (ratioScale t z) := by
  let path (t : ℝ) : Point := (z.1, t * z.2)
  have path_continuous : Continuous path := by dsimp only [path]; fun_prop
  have trace_map : MapsTo path (Icc (0 : ℝ) 1) (U ×ˢ Ico (0 : ℝ) b) := by
    intro t ht
    exact ⟨hz.1, mul_nonneg ht.1 hz.2.1.le, (mul_le_of_le_one_left hz.2.1.le ht.2).trans_lt hz.2.2⟩
  have smooth_map : MapsTo path (Ioc (0 : ℝ) 1) (Window U 0 b) := by
    intro t ht
    simpa only [path, ratioScale_apply] using ratioScale_mapsTo_positiveWindow ht hz
  have open_window : IsOpen (Window U 0 b) := hU.prod isOpen_Ioo
  have path_derivative (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun v => M (path v)) (z.2 • ratioDerivative M (path t)) t := by
    have path_in_window := smooth_map (mem_Ioc_of_Ioo ht)
    have at_point := (smooth.differentiableOn (by norm_num) _ path_in_window).differentiableAt
      (open_window.mem_nhds path_in_window)
    have line_derivative : HasDerivAt (fun r : ℝ => (z.1, r)) ((0 : Angles), (1 : ℝ)) (t * z.2) :=
      (hasDerivAt_const (t * z.2) z.1).prodMk (hasDerivAt_id (t * z.2))
    have along_line : HasDerivAt (fun r : ℝ => M (z.1, r)) (ratioDerivative M (path t)) (t * z.2) :=
      at_point.hasFDerivAt.comp_hasDerivAt (t * z.2) line_derivative
    exact along_line.scomp t (hasDerivAt_mul_const z.2)
  have derivative_continuous : ContinuousOn (ratioDerivative M) (Window U 0 b) :=
    ((smooth.fderiv_of_isOpen open_window (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).clm_apply
      contDiffOn_const).continuousOn
  have integrable : IntervalIntegrable (fun t => ratioDerivative M (path t)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have constant : IntegrableOn (fun _ : ℝ => B) (Ioc (0 : ℝ) 1) := integrableOn_const measure_Ioc_lt_top.ne
    refine constant.mono'
      ((derivative_continuous.comp path_continuous.continuousOn smooth_map).aestronglyMeasurable measurableSet_Ioc) ?_
    exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => bounded _ (smooth_map ht)
  have fundamental := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (trace.comp path_continuous.continuousOn trace_map) path_derivative (integrable.smul z.2)
  rw [intervalIntegral.integral_smul] at fundamental
  have integral_eq : z.2 • (∫ t in (0 : ℝ)..1, ratioDerivative M (ratioScale t z)) = M z - M (z.1, 0) := by
    simpa only [path, ratioScale_apply, Function.comp_apply, one_mul, zero_mul, Prod.mk.eta] using fundamental
  have nonzero : z.2 ≠ 0 := hz.2.1.ne'
  have quotient_eq : z.2 • remainder M χ z = M z - M (z.1, 0) := by
    rw [remainder_eq_quotient M χ hχ nonzero, numerator, plateau, one_smul]
    exact mul_div_cancel₀ (M z - M (z.1, 0)) (Complex.ofReal_ne_zero.mpr nonzero)
  exact (smul_right_injective ℂ nonzero) (quotient_eq.trans integral_eq.symm)

end AnalysisFormalization.Analysis.LowRatio
