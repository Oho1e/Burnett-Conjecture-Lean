module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import AnalysisFormalization.Analysis.Cubic.Explicit
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-! # Compactly supported cutoffs and spatial scaling -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.RotatingNullMoments.ScaledCutoffs

open Set Metric MeasureTheory
open scoped ContDiff Topology BigOperators

theorem exists_time_cutoff (I : Set ℝ) (hI : IsOpen I) (h0 : (0 : ℝ) ∈ I) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ I ∩ {t | 0 < Real.cos (2*t)} ∧
      (∀ t, 0 ≤ χ t) ∧ (∫ t, χ t) > 0 ∧ (∫ t, χ t * Real.cos (2*t)) > 0 := by
  let U : Set ℝ := I ∩ {t | 0 < Real.cos (2*t)}
  have continuousWeight : Continuous (fun t : ℝ => Real.cos (2*t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have openU : IsOpen U := hI.inter (isOpen_lt continuous_const continuousWeight)
  have zeroInU : (0 : ℝ) ∈ U := ⟨h0, by norm_num⟩
  obtain ⟨ε, hε, contained⟩ := Metric.mem_nhds_iff.mp (openU.mem_nhds zeroInU)
  let cutoff : ContDiffBump (0 : ℝ) := ⟨ε/4, ε/2, by positivity, by linarith⟩
  have support : tsupport (cutoff : ℝ → ℝ) ⊆ U := by
    rw [cutoff.tsupport_eq]
    exact (closedBall_subset_ball (by dsimp [cutoff]; linarith)).trans contained
  have atZero : cutoff 0 = 1 := cutoff.one_of_mem_closedBall (Metric.mem_closedBall_self cutoff.rIn_pos.le)
  have weightedNonneg (t : ℝ) : 0 ≤ cutoff t * Real.cos (2*t) := by
    by_cases inside : t ∈ tsupport (cutoff : ℝ → ℝ)
    · exact mul_nonneg cutoff.nonneg (support inside).2.le
    · rw [image_eq_zero_of_notMem_tsupport inside, zero_mul]
  have weightedPositive : 0 < ∫ t : ℝ, cutoff t * Real.cos (2*t) :=
    (cutoff.continuous.mul continuousWeight).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (x := 0) cutoff.hasCompactSupport.mul_right weightedNonneg (by simp [atZero])
  exact ⟨cutoff, cutoff.contDiff, cutoff.hasCompactSupport, support,
    cutoff.nonneg', cutoff.integral_pos, weightedPositive⟩

abbrev Space := EuclideanSpace ℝ (Fin 3)

def spatialBump : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩
def majorantBump : ContDiffBump (0 : Space) := ⟨2, 3, by norm_num, by norm_num⟩

def directional (j : Fin 3) (f : Space → ℝ) (x : Space) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

def derivativeSum (f : Space → ℝ) (x : Space) : ℝ := ∑ j, |directional j f x|

theorem continuous_derivativeSum (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (derivativeSum f) := by
  unfold derivativeSum
  apply continuous_finsetSum
  intro j _
  exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).abs

theorem majorant_one_on_support (x : Space) (hx : x ∈ tsupport (spatialBump : Space → ℝ)) :
    majorantBump x = 1 := by
  apply majorantBump.one_of_mem_closedBall
  rw [spatialBump.tsupport_eq] at hx
  exact hx

theorem derivativeSum_zero_outside (x : Space) (hx : x ∉ tsupport (spatialBump : Space → ℝ)) :
    derivativeSum spatialBump x = 0 := by
  unfold derivativeSum directional
  rw [fderiv_of_notMem_tsupport ℝ hx]
  simp

theorem exists_spatial_derivative_majorant : ∃ C : ℝ, 0 < C ∧
    ∀ x : Space, derivativeSum spatialBump x ≤ C * majorantBump x := by
  have continuous := continuous_derivativeSum spatialBump spatialBump.contDiff
  obtain ⟨B, bound⟩ := spatialBump.hasCompactSupport.bddAbove_image continuous.continuousOn
  have constantPositive : 0 < max B 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨max B 1, constantPositive, fun x => ?_⟩
  by_cases inside : x ∈ tsupport (spatialBump : Space → ℝ)
  · rw [majorant_one_on_support x inside, mul_one]
    exact (bound (mem_image_of_mem _ inside)).trans (le_max_left _ _)
  · rw [derivativeSum_zero_outside x inside]
    exact mul_nonneg constantPositive.le majorantBump.nonneg

theorem exists_spatial_cutoffs : ∃ (η θ : Space → ℝ) (C : ℝ),
    ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ x, 0 ≤ η x) ∧ (∫ x, η x) > 0 ∧
    ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ (∀ x, 0 ≤ θ x) ∧ (∫ x, θ x) > 0 ∧
    0 < C ∧ ∀ x, derivativeSum η x ≤ C * θ x := by
  obtain ⟨C, hC, bound⟩ := exists_spatial_derivative_majorant
  exact ⟨spatialBump, majorantBump, C, spatialBump.contDiff, spatialBump.hasCompactSupport,
    spatialBump.nonneg', spatialBump.integral_pos, majorantBump.contDiff, majorantBump.hasCompactSupport,
    majorantBump.nonneg', majorantBump.integral_pos, hC, bound⟩

def scale (R : ℝ) (f : Space → ℝ) (x : Space) : ℝ := f (R⁻¹ • x)

theorem smooth_scale (R : ℝ) (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (scale R f) := by
  have dilation : ContDiff ℝ ∞ (fun x : Space => R⁻¹ • x) :=
    (R⁻¹ • ContinuousLinearMap.id ℝ Space).contDiff
  exact hf.comp dilation

theorem compactSupport_scale (R : ℝ) (hR : R ≠ 0) (f : Space → ℝ) (hf : HasCompactSupport f) :
    HasCompactSupport (scale R f) :=
  hf.comp_smul (inv_ne_zero hR)

theorem integral_scale (R : ℝ) (hR : 0 ≤ R) (f : Space → ℝ) :
    (∫ x, scale R f x) = R^3 * ∫ x, f x := by
  simpa [scale, Space, smul_eq_mul] using
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Space) f hR

theorem integrable_scale (R : ℝ) (hR : R ≠ 0) (f : Space → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Integrable (scale R f) :=
  (smooth_scale R f hf).continuous.integrable_of_hasCompactSupport (compactSupport_scale R hR f hc)

theorem directional_scale (R : ℝ) (f : Space → ℝ) (hf : Differentiable ℝ f)
    (j : Fin 3) (x : Space) :
    directional j (scale R f) x = R⁻¹ * directional j f (R⁻¹ • x) := by
  let dilation : Space →L[ℝ] Space := R⁻¹ • ContinuousLinearMap.id ℝ Space
  have derivative : HasFDerivAt (fun y : Space => R⁻¹ • y) dilation x := dilation.hasFDerivAt
  have chain : HasFDerivAt (scale R f) ((fderiv ℝ f (R⁻¹ • x)).comp dilation) x :=
    (hf (R⁻¹ • x)).hasFDerivAt.comp x derivative
  simp only [directional, chain.fderiv, ContinuousLinearMap.comp_apply, dilation]
  simp

theorem derivativeSum_scale (R : ℝ) (hR : 0 < R) (f : Space → ℝ) (hf : Differentiable ℝ f)
    (x : Space) : derivativeSum (scale R f) x = R⁻¹ * derivativeSum f (R⁻¹ • x) := by
  unfold derivativeSum
  simp_rw [directional_scale R f hf, abs_mul, abs_of_pos (inv_pos.mpr hR)]
  exact (Finset.mul_sum _ _ _).symm

theorem scaled_spatial_derivative_majorant : ∃ C : ℝ, 0 < C ∧
    ∀ (R : ℝ), 0 < R → ∀ x : Space,
      derivativeSum (scale R spatialBump) x ≤ (C/R) * scale R majorantBump x := by
  obtain ⟨C, hC, bound⟩ := exists_spatial_derivative_majorant
  refine ⟨C, hC, fun R hR x => ?_⟩
  have smooth : ContDiff ℝ ∞ (spatialBump : Space → ℝ) := spatialBump.contDiff
  rw [derivativeSum_scale R hR spatialBump (smooth.differentiable (by simp))]
  calc
    _ ≤ R⁻¹ * (C * majorantBump (R⁻¹ • x)) :=
      mul_le_mul_of_nonneg_left (bound _) (inv_nonneg.mpr hR.le)
    _ = (C/R) * scale R majorantBump x := by unfold scale; ring

end AnalysisFormalization.RotatingNullMoments.ScaledCutoffs
