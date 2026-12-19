module

public import AnalysisFormalization.Analysis.CenteredMaximal.MaximalDistribution

@[expose] public section

/-! # The integrated distribution estimate for bounded inputs -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.CenteredMaximal

open MeasureTheory Filter Set Metric
open scoped ENNReal

theorem centeredMax_le_const (g : Space → ℝ≥0∞) (c : ℝ≥0∞) (hc : ∀ y, g y ≤ c) (x : Space) :
    centeredMax g x ≤ c := by
  apply iSup_le
  intro r
  apply (ENNReal.div_le_iff_le_mul (.inl (measure_closedBall_pos volume x r.2).ne')
    (.inl measure_closedBall_lt_top.ne)).mpr
  calc
    _ ≤ ∫⁻ y in closedBall x r, c := lintegral_mono hc
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

/-- Integrating the truncated weak estimate at every positive height. -/
theorem maximal_layer_bound (g : Space → ℝ) (hg : Measurable g) (hn : ∀ x,0≤g x)
    (H : ℝ) (hH : ∀ x, g x ≤ H) (p : ℝ) (hp : 1<p) :
    (∫⁻ x, ENNReal.ofReal (((centeredMax (fun y => ENNReal.ofReal (g y)) x).toReal / 2)^p / p)) ≤
      256 * ∫⁻ x, ENNReal.ofReal (g x)*ENNReal.ofReal ((g x)^(p-1)/(p-1)) := by
  let G (y : Space) := ENNReal.ofReal (g y)
  let M := centeredMax G
  let f (x : Space) := (M x).toReal / 2
  have finite (x : Space) : M x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (centeredMax_le_const G (ENNReal.ofReal H) (fun y => ENNReal.ofReal_le_ofReal (hH y)) x)
  have measurable : Measurable f := (centeredMax_measurable G).ennreal_toReal.div_const _
  have nonnegative (x : Space) : 0 ≤ f x := div_nonneg ENNReal.toReal_nonneg (by norm_num)
  change (∫⁻ x, ENNReal.ofReal ((f x)^p / p)) ≤ _
  rw [power_distribution volume f measurable nonnegative p (by linarith),
    ← integrated_tail_power g hg hn (p-1) (by linarith),
    ← lintegral_const_mul' (256:ℝ≥0∞) _ (by norm_num)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  have tpos : 0 < t := ht
  have level_eq : {x | t < f x} = {x | 2 * ENNReal.ofReal t < M x} := by
    ext x
    change t < (M x).toReal / 2 ↔ 2 * ENNReal.ofReal t < M x
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (finite x)]
    constructor <;> intro h <;> linarith
  have power : ENNReal.ofReal (t^(p-1)) = ENNReal.ofReal t * ENNReal.ofReal (t^(p-1-1)) := by
    have real_power : t^(p-1) = t^(p-1-1) * t := by
      rw [← Real.rpow_add_one tpos.ne', sub_add_cancel]
    rw [real_power, ENNReal.ofReal_mul (Real.rpow_nonneg tpos.le _), mul_comm]
  rw [level_eq, power]
  calc
    _ = (ENNReal.ofReal t * volume {x | 2 * ENNReal.ofReal t < M x}) *
        ENNReal.ofReal (t^(p-1-1)) := by ac_rfl
    _ ≤ (256 * (∫⁻ y, upperTail G (ENNReal.ofReal t) y)) * ENNReal.ofReal (t^(p-1-1)) :=
      mul_le_mul_left (centeredMax_tail G (ENNReal.ofReal t)) _
    _ = _ := by ac_rfl

end AnalysisFormalization.Analysis.CenteredMaximal
