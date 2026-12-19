module

public import AnalysisFormalization.Analysis.CubicEnergy.FrequencySplit
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace AnalysisFormalization.A02.FrequencySplit
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology Interval

private abbrev P := E × E
private abbrev I := Icc (0:ℝ) 1
private abbrev J := Ioo (-2:ℝ) 2
private theorem subset_time : I ⊆ J := fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
private def firstDerivative (F : P × ℝ → V) (z : P × ℝ) :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ P ℝ)

omit [CompleteSpace V] in
private theorem smooth_first {U : Set P} (hU : IsOpen U) (F : P × ℝ → V)
    (hf : ContDiffOn ℝ ∞ F (U ×ˢ J)) : ContDiffOn ℝ ∞ (firstDerivative F) (U ×ˢ J) :=
  (hf.fderiv_of_isOpen (hU.prod isOpen_Ioo) (by simp)).clm_comp contDiffOn_const

omit [CompleteSpace V] in
private theorem smooth_integral_deriv {U : Set P} (hU : IsOpen U) (F : P × ℝ → V)
    (hf : ContDiffOn ℝ ∞ F (U ×ˢ J)) {p : P} (hp : p ∈ U) :
    HasFDerivAt (fun q => ∫ t in I, F (q,t)) (∫ t in I, firstDerivative F (p,t)) p := by
  have restrict_domain : U ×ˢ I ⊆ U ×ˢ J := Set.prod_mono subset_rfl subset_time
  have derivative (q : P) (hq : q ∈ U) (t : ℝ) (ht : t ∈ I) :
      HasFDerivAt (fun x => F (x, t)) (firstDerivative F (q, t)) q := by
    have point : (q, t) ∈ U ×ˢ J := restrict_domain ⟨hq, ht⟩
    have d := ((hf.differentiableOn (by simp)) (q, t) point).differentiableAt
      ((hU.prod isOpen_Ioo).mem_nhds point)
    exact d.hasFDerivAt.comp q (hasFDerivAt_prodMk_left (𝕜 := ℝ) q t)
  have continuous_derivative :
      ContinuousOn (fun z : P × ℝ => fderiv ℝ (fun q => F (q, z.2)) z.1) (U ×ˢ I) :=
    ((smooth_first hU F hf).continuousOn.mono restrict_domain).congr fun z hz =>
      (derivative z.1 hz.1 z.2 hz.2).fderiv
  have under_integral :=
    hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := volume) (F := fun q t => F (q, t))
      (hU.mem_nhds hp) (k := I) (s := I) isCompact_Icc measurableSet_Icc measure_Icc_lt_top.ne
      subset_rfl (hf.continuousOn.mono restrict_domain)
      (fun t ht q hq => (derivative q hq t ht).differentiableAt.differentiableWithinAt)
      continuous_derivative
  have integral_derivative : (∫ t in I, fderiv ℝ (fun q => F (q, t)) p) =
      ∫ t in I, firstDerivative F (p, t) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
    exact (derivative p hp t ht).fderiv
  rwa [← integral_derivative]

private theorem smooth_integral_nat (n : ℕ) {U : Set P} (hU : IsOpen U) (F : P × ℝ → V)
    (hf : ContDiffOn ℝ ∞ F (U ×ˢ J)) : ContDiffOn ℝ n (fun q => ∫ t in I, F (q,t)) U := by
  induction n generalizing V with
  | zero =>
    apply contDiffOn_zero.mpr
    exact fun p hp => (smooth_integral_deriv hU F hf hp).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ]
    apply (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr
    refine ⟨fun p hp => (smooth_integral_deriv hU F hf hp).differentiableAt.differentiableWithinAt,by simp,?_⟩
    apply (ih (firstDerivative F) (smooth_first hU F hf)).congr
    intro p hp
    exact (smooth_integral_deriv hU F hf hp).fderiv

theorem smooth_segment_average {U : Set (E × E)} (hU : IsOpen U) (F : (E × E) × ℝ → V)
    (hf : ContDiffOn ℝ ∞ F (U ×ˢ Ioo (-2:ℝ) 2)) :
    ContDiffOn ℝ ∞ (fun q => ∫ t in (0:ℝ)..1, F (q,t)) U := by
  apply (contDiffOn_infty.mpr (fun n => smooth_integral_nat n hU F hf)).congr
  intro p _
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]

end AnalysisFormalization.A02.FrequencySplit
