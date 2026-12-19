module

public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonBadSum

@[expose] public section

/-! # Convolution on Lᵖ by exhaustion of the input -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

theorem kernel_integrand_Lp (K : Space → ℂ) (hK : Continuous K) (hi : Integrable K)
    (D : ℝ) (hD : ∀ z, ‖K z‖ ≤ D) (p : ℝ) (hp : 1≤p) (f : Space → ℂ)
    (hf : MemLp f (ENNReal.ofReal p) volume) (x : Space) :
    Integrable (fun y => K (x-y)*f y) := by
  have positive : 0<p := by linarith
  have translated : Integrable (fun y : Space => K (x-y)) :=
    ((volume.measurePreserving_sub_left x).integrable_comp hi.aestronglyMeasurable).2 hi
  have moment : Integrable (fun y : Space => ‖f y‖^p) := by
    simpa only [ENNReal.toReal_ofReal positive.le] using
      hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr positive).ne' ENNReal.ofReal_ne_top
  have nonnegative : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have measurable : AEStronglyMeasurable (fun y => K (x-y)*f y) (volume : Measure Space) :=
    (hK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  refine (translated.norm.add (moment.const_mul D)).mono' measurable ?_
  filter_upwards with y
  change ‖K (x-y)*f y‖ ≤ ‖K (x-y)‖+D*‖f y‖^p
  rw [norm_mul]
  by_cases small : ‖f y‖ ≤ 1
  · exact (mul_le_of_le_one_right (norm_nonneg _) small).trans
      (le_add_of_nonneg_right (mul_nonneg nonnegative (Real.rpow_nonneg (norm_nonneg _) _)))
  · have power_bound := Real.self_le_rpow_of_one_le (not_le.mp small).le hp
    exact (mul_le_mul (hD _) power_bound (norm_nonneg _) nonnegative).trans
      (le_add_of_nonneg_left (norm_nonneg _))

theorem kernelLp_exhaustion (K : Space → ℂ) (hK : Continuous K) (hi : Integrable K) (D : ℝ)
    (hD : ∀ z, ‖K z‖ ≤ D) (p : ℝ) (hp : 1≤p) (C : ℝ≥0∞)
    (test : ∀ g : Space → ℂ, Measurable g → Integrable g →
      eLpNorm (kernelApply K g) (ENNReal.ofReal p) volume ≤ C*eLpNorm g (ENNReal.ofReal p) volume)
    (f : Space → ℂ) (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (kernelApply K f) (ENNReal.ofReal p) volume ≤ C*eLpNorm f (ENNReal.ofReal p) volume := by
  let g := hf.aestronglyMeasurable.mk f
  have equal_ae : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have measurable_g : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have mem_g := hf.ae_eq equal_ae
  let balls (n : ℕ) := closedBall (0:Space) (n:ℝ)
  let truncated (n : ℕ) := (balls n).indicator g
  have measurable_ball (n : ℕ) : MeasurableSet (balls n) := measurableSet_closedBall
  have increasing : Monotone balls := fun i j h => closedBall_subset_closedBall (by exact_mod_cast h)
  have union_eq : (⋃ n, balls n) = univ := iUnion_closedBall_nat _
  have measurable_truncation (n : ℕ) : Measurable (truncated n) := measurable_g.indicator (measurable_ball n)
  have exponent : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have integral_truncation (n : ℕ) : Integrable (truncated n) := by
    let _ : IsFiniteMeasure ((volume : Measure Space).restrict (balls n)) :=
      isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
    exact (integrable_indicator_iff (measurable_ball n)).mpr ((mem_g.restrict (balls n)).integrable exponent)
  have convergence (x : Space) : Tendsto (fun n => kernelApply K (truncated n) x) atTop (𝓝 (kernelApply K f x)) := by
    have integrable_input := kernel_integrand_Lp K hK hi D hD p hp g mem_g x
    have on_ball (n : ℕ) : kernelApply K (truncated n) x = ∫ y in balls n, K (x-y)*g y := by
      rw [← integral_indicator (measurable_ball n)]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ balls n <;> simp [truncated, hy]
    have full : kernelApply K f x = ∫ y, K (x-y)*g y := integral_congr_ae
      (equal_ae.mono fun y hy => congrArg (fun z => K (x-y)*z) hy)
    simp_rw [on_ball, full]
    simpa only [union_eq, Measure.restrict_univ] using
      tendsto_setIntegral_of_monotone measurable_ball increasing integrable_input.integrableOn
  have measurable_output (n : ℕ) : AEStronglyMeasurable (kernelApply K (truncated n)) (volume : Measure Space) :=
    (measurable_kernelApply K (truncated n) hK (measurable_truncation n)).aestronglyMeasurable
  have limit_ae : ∀ᵐ x ∂(volume : Measure Space),
      Tendsto (fun n => kernelApply K (truncated n) x) atTop (𝓝 (kernelApply K f x)) :=
    Eventually.of_forall convergence
  have measurable_limit := aestronglyMeasurable_of_tendsto_ae atTop measurable_output limit_ae
  have lower := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p) measurable_output
    (kernelApply K f) measurable_limit limit_ae
  have upper (n : ℕ) := (test (truncated n) (measurable_truncation n) (integral_truncation n)).trans
    (mul_le_mul_right (eLpNorm_indicator_le (p := ENNReal.ofReal p) g (measurable_ball n).nullMeasurableSet) C)
  rw [eLpNorm_congr_ae equal_ae]
  exact lower.trans ((Filter.liminf_le_liminf (Eventually.of_forall upper)).trans_eq (liminf_const _))

end AnalysisFormalization.Analysis.SignedFourierWindow
