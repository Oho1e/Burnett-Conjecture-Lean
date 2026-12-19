module

public import AnalysisFormalization.Analysis.CenteredMaximal.MaximalMeasurable
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! # Layer cake identities for powers and truncated integrals -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.CenteredMaximal

open MeasureTheory Set
open scoped ENNReal

theorem power_distribution {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) (q : ℝ) (hq : 0<q) :
    (∫⁻ x, ENNReal.ofReal ((f x)^q / q) ∂μ) =
    ∫⁻ t in Ioi (0:ℝ), μ {x | t < f x} * ENNReal.ofReal (t^(q-1)) := by
  have exponent : -1 < q - 1 := by linarith
  have positive_weight : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi (0 : ℝ))] fun t => t^(q-1) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (le_of_lt ht) _
  have layer := lintegral_comp_eq_lintegral_meas_lt_mul (g := fun t : ℝ => t^(q-1)) μ
    (Filter.Eventually.of_forall hn) hm.aemeasurable
    (fun _ _ => intervalIntegral.intervalIntegrable_rpow' exponent) positive_weight
  simpa only [integral_rpow (Or.inl exponent), sub_add_cancel,
    Real.zero_rpow hq.ne', sub_zero] using layer

/-- Apply the distribution identity to the measure with density `g`. -/
theorem integrated_tail_power (g : Space → ℝ) (hm : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (q : ℝ) (hq : 0<q) :
    (∫⁻ t in Ioi (0:ℝ), (∫⁻ x, upperTail (fun y => ENNReal.ofReal (g y)) (ENNReal.ofReal t) x) *
        ENNReal.ofReal (t^(q-1))) =
      ∫⁻ x, ENNReal.ofReal (g x) * ENNReal.ofReal ((g x)^q / q) := by
  let G (x : Space) := ENNReal.ofReal (g x)
  let ν := (volume : Measure Space).withDensity G
  have density_measurable : Measurable G := ENNReal.measurable_ofReal.comp hm
  have tail_mass (t : ℝ) (ht : 0 < t) : ν {x | t < g x} = ∫⁻ x, upperTail G (ENNReal.ofReal t) x := by
    have measurable_level : MeasurableSet {x | t < g x} := measurableSet_lt measurable_const hm
    rw [show ν = (volume : Measure Space).withDensity G from rfl,
      withDensity_apply _ measurable_level, ← lintegral_indicator measurable_level]
    apply lintegral_congr
    intro x
    by_cases h : t < g x
    · have hgx : ENNReal.ofReal t < G x := (ENNReal.ofReal_lt_ofReal_iff (ht.trans h)).2 h
      simp [upperTail, hgx, h]
    · have hgx : ¬ ENNReal.ofReal t < G x := not_lt_of_ge (ENNReal.ofReal_le_ofReal (le_of_not_gt h))
      simp [upperTail, hgx, h]
  calc
    _ = ∫⁻ t in Ioi (0:ℝ), ν {x | t < g x} * ENNReal.ofReal (t^(q-1)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      rw [tail_mass t ht]
    _ = ∫⁻ x, ENNReal.ofReal ((g x)^q / q) ∂ν := (power_distribution ν g hm hn q hq).symm
    _ = _ := lintegral_withDensity_eq_lintegral_mul _ density_measurable (by fun_prop)

end AnalysisFormalization.Analysis.CenteredMaximal
