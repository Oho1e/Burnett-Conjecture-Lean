module

public import AnalysisFormalization.Analysis.CubicEnergy.FrequencySplit
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

/-! # Differentiating averages and estimating their spatial jets -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit.SymbolSeminorm

open MeasureTheory Set
open scoped ContDiff Interval Topology

private abbrev Time := Icc (0 : ℝ) 1
private abbrev TimeWindow := Ioo (-2 : ℝ) 2

private theorem time_subset : Time ⊆ TimeWindow := fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem interval_average_contDiffOn {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {U : Set P} (hU : IsOpen U) (F : P × ℝ → V)
    (hf : ContDiffOn ℝ ∞ F (U ×ˢ Ioo (-2 : ℝ) 2)) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, F (x, t)) U := by
  have restricted : ContDiffOn ℝ ∞ (Function.uncurry fun x t => F (x, t)) (U ×ˢ uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hf.mono (prod_mono_right time_subset)
  exact restricted.parametric_intervalIntegral hU

section Jets

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def firstDerivative (F : P × ℝ → V) (z : P × ℝ) : P →L[ℝ] V :=
  fderiv ℝ (fun y => F (y, z.2)) z.1

private theorem derivative_smooth {U : Set P} (hU : IsOpen U) (F : P × ℝ → V)
    (hf : ContDiffOn ℝ ∞ F (U ×ˢ TimeWindow)) :
    ContDiffOn ℝ ∞ (firstDerivative F) (U ×ˢ TimeWindow) := by
  have smooth : ContDiffOn ℝ (∞ + 1) (Function.uncurry fun x t => F (x, t)) (U ×ˢ TimeWindow) := by
    change ContDiffOn ℝ (∞ + 1) F (U ×ˢ TimeWindow)
    simpa using hf
  exact smooth.fderiv_left hU

private theorem derivative_under_integral {U : Set P} (hU : IsOpen U) (F : P × ℝ → V)
    (hf : ContDiffOn ℝ ∞ F (U ×ˢ TimeWindow)) {x : P} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t in Time, F (y, t)) (∫ t in Time, firstDerivative F (x, t)) x := by
  have smooth : ContDiffOn ℝ 1 (Function.uncurry fun x t => F (x, t)) (U ×ˢ Time) :=
    (hf.mono (prod_mono_right time_subset)).of_le (by simp)
  exact hasFDerivAt_integral_of_contDiffOn (hU.mem_nhds hx) isCompact_Icc measure_Icc_lt_top.ne Subset.rfl smooth

private theorem jet_bound (n : ℕ) {U : Set P} (hU : IsOpen U) (F : P × ℝ → V)
    (hf : ContDiffOn ℝ ∞ F (U ×ˢ TimeWindow)) (x : P) (hx : x ∈ U) (D : ℝ)
    (bound : ∀ t ∈ Time, ‖iteratedFDeriv ℝ n (fun y => F (y, t)) x‖ ≤ D) :
    ‖iteratedFDeriv ℝ n (fun y => ∫ t in Time, F (y, t)) x‖ ≤ D := by
  induction n generalizing V with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at bound ⊢
    have volume_time : (volume : Measure ℝ).real Time = 1 := by simp [Time, Measure.real, Real.volume_Icc]
    simpa only [volume_time, mul_one] using norm_setIntegral_le_of_norm_le_const
      (μ := (volume : Measure ℝ)) (s := Time) (f := fun t => F (x, t)) measure_Icc_lt_top bound
  | succ n ih =>
    have derivative_eq : EqOn (fderiv ℝ (fun y => ∫ t in Time, F (y, t)))
        (fun y => ∫ t in Time, firstDerivative F (y, t)) U :=
      fun y hy => (derivative_under_integral hU F hf hy).fderiv
    have jets_eq {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : P → W} (same : EqOn f g U) :
        iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
      rw [← iteratedFDerivWithin_of_isOpen n hU hx, ← iteratedFDerivWithin_of_isOpen n hU hx]
      exact iteratedFDerivWithin_congr same hx n
    rw [← norm_iteratedFDeriv_fderiv, jets_eq derivative_eq]
    refine ih (firstDerivative F) (derivative_smooth hU F hf) fun t ht => ?_
    change ‖iteratedFDeriv ℝ n (fderiv ℝ (fun y => F (y, t))) x‖ ≤ D
    rw [norm_iteratedFDeriv_fderiv]
    exact bound t ht

end Jets

theorem interval_jet_norm_le {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (n : ℕ) {U : Set P} (hU : IsOpen U) (F : P × ℝ → V)
    (hf : ContDiffOn ℝ ∞ F (U ×ˢ Ioo (-2 : ℝ) 2)) (x : P) (hx : x ∈ U) (D : ℝ)
    (bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ n (fun y => F (y, t)) x‖ ≤ D) :
    ‖iteratedFDeriv ℝ n (fun y => ∫ t in (0 : ℝ)..1, F (y, t)) x‖ ≤ D := by
  simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc] using
    jet_bound n hU F hf x hx D bound

end AnalysisFormalization.A02.FrequencySplit.SymbolSeminorm
