module

public import AnalysisFormalization.Analysis.TransportPatches.ProjectedRemainderScale
public import AnalysisFormalization.Analysis.GaugeProjection.LocalizedProjectedFiniteLp
public import AnalysisFormalization.Analysis.GaugeProjection.ProjectedDefectLocalizationError

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 3800
set_option maxHeartbeats 4400000

noncomputable section

namespace AnalysisFormalization.C03

open Set MeasureTheory AnalysisFormalization.P01 AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry.ConnectionDifference
open AnalysisFormalization.A07 (coordinateDerivative)
open scoped ContDiff ENNReal

open PatchDerivativeEstimates (norm_scalarPartial_le_first)

private theorem projectionMatrixLpNorm_le_of_support
    (w : ProjectionSchwartzMatrix) (K : Set CoordinateSpace) (hK : MeasurableSet K)
    (p : ℝ) (hp : 0 < p) (M : ℝ) (hM : 0 ≤ M)
    (hZero : ∀ x i j, x ∉ K → w i j x = 0)
    (hBound : ∀ x i j, ‖w i j x‖ ≤ M) :
    projectionMatrixLpNorm p w ≤ ENNReal.ofReal M * volume K ^ (1 / p) := by
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  calc
    _ ≤ eLpNorm (K.indicator fun _ => M) (ENNReal.ofReal p) volume := by
      refine eLpNorm_mono_real
        (continuous_pi (fun i => continuous_pi (fun j => (w i j).continuous))).aestronglyMeasurable
        (fun x => ?_)
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact (pi_norm_le_iff_of_nonneg hM).2 fun i =>
          (pi_norm_le_iff_of_nonneg hM).2 fun j => hBound x i j
      · rw [indicator_of_notMem hx]
        have hfield : (fun i j => w i j x) = (0 : Fin 4 → Fin 4 → ℂ) := by
          funext i j
          exact hZero x i j hx
        rw [hfield, norm_zero]
    _ = _ := by
      rw [eLpNorm_indicator_const hK.nullMeasurableSet hp₀ ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hp.le, Real.eNorm_of_nonneg hM]

private theorem coordinateDerivative_zero_outside
    (f : SchwartzMap CoordinateSpace ℂ) (K : Set CoordinateSpace)
    (hK : tsupport (f : CoordinateSpace → ℂ) ⊆ K)
    (b : Index) (x : CoordinateSpace) (hx : x ∉ K) :
    coordinateDerivative b f x = 0 := by
  have hr : fderiv ℝ (f : CoordinateSpace → ℂ) x = 0 := by
    by_contra h
    exact hx (hK (support_fderiv_subset ℝ h))
  rw [coordinateDerivative, LineDeriv.lineDerivOpCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, hr, zero_apply]

/-- The original localized fluctuation and all four coordinate derivatives
have the same compact patch-volume factor at every finite exponent. -/
theorem localizedMetricSchwartz_patchLp
    (g g₀ : CoordinateSpace → Tensor2) (hg : SmoothCoordinateComponents g)
    (hg₀ : SmoothCoordinateComponents g₀)
    (χ : CoordinateSpace → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (K : Set CoordinateSpace) (hK : IsCompact K) (hSupp : tsupport χ ⊆ K)
    (A B D e : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (he : 0 ≤ e)
    (hχ₀ : ∀ x ∈ tsupport χ, ‖χ x‖ ≤ A)
    (hχ₁ : ∀ x ∈ tsupport χ, ‖iteratedFDeriv ℝ 1 χ x‖ ≤ B)
    (hField : ∀ x ∈ tsupport χ, ‖g x - g₀ x‖ ≤ e ∧
      ‖coordinateJet g x - coordinateJet g₀ x‖ ≤ D)
    (p : ℝ) (hp : 0 < p) :
    let z := localizedMetricSchwartz g g₀ χ hχ hc hg hg₀
    projectionMatrixLpNorm p z ≤ ENNReal.ofReal (A * e) * volume K ^ (1 / p) ∧
      ∀ a : Index, projectionMatrixLpNorm p (projectionMatrixDerivative a z) ≤
        ENNReal.ofReal (A * D + B * e) * volume K ^ (1 / p) := by
  let z := localizedMetricSchwartz g g₀ χ hχ hc hg hg₀
  have hSupport (i j : Index) : tsupport (z i j : CoordinateSpace → ℂ) ⊆ K :=
    (localizedMetricSchwartz_tsupport_subset g g₀ χ hχ hc hg hg₀ i j).trans hSupp
  have hValue (x : CoordinateSpace) (hx : x ∈ tsupport χ) (i j : Index) :
      ‖g x i j - g₀ x i j‖ ≤ e :=
    ((norm_le_pi_norm ((g x - g₀ x) i) j).trans
      (norm_le_pi_norm (g x - g₀ x) i)).trans (hField x hx).1
  have hDerivative (x : CoordinateSpace) (hx : x ∈ tsupport χ) (a i j : Index) :
      ‖coordinateJet g x a i j - coordinateJet g₀ x a i j‖ ≤ D := by
    let d := coordinateJet g x - coordinateJet g₀ x
    exact ((norm_le_pi_norm (d a i) j).trans
      ((norm_le_pi_norm (d a) i).trans (norm_le_pi_norm d a))).trans (hField x hx).2
  have hZero (w : ProjectionSchwartzMatrix)
      (hw : ∀ x i j, x ∉ tsupport χ → w i j x = 0) :
      ∀ x i j, x ∉ K → w i j x = 0 :=
    fun x i j hx => hw x i j (fun hxχ => hx (hSupp hxχ))
  have hz (x : CoordinateSpace) (i j : Index) (hx : x ∉ tsupport χ) : z i j x = 0 := by
    have hχzero := image_eq_zero_of_notMem_tsupport hx
    change ((χ x * (g x i j - g₀ x i j) : ℝ) : ℂ) = 0
    simp [hχzero]
  refine ⟨projectionMatrixLpNorm_le_of_support z K hK.isClosed.measurableSet p hp
    (A * e) (mul_nonneg hA he) (hZero z hz) ?_, ?_⟩
  · intro x i j
    by_cases hx : x ∈ tsupport χ
    · change ‖((χ x * (g x i j - g₀ x i j) : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real, norm_mul]
      exact mul_le_mul (hχ₀ x hx) (hValue x hx i j) (norm_nonneg _) hA
    · rw [hz x i j hx, norm_zero]
      exact mul_nonneg hA he
  · intro a
    have hzD (x : CoordinateSpace) (i j : Index) (hx : x ∉ K) :
        projectionMatrixDerivative a z i j x = 0 :=
      coordinateDerivative_zero_outside (z i j) K (hSupport i j) a x hx
    apply projectionMatrixLpNorm_le_of_support (projectionMatrixDerivative a z) K
      hK.isClosed.measurableSet p hp _ (add_nonneg (mul_nonneg hA hD) (mul_nonneg hB he)) hzD
    intro x i j
    rw [projectionMatrixDerivative, localizedMetricSchwartz_coordinateDerivative_real, Complex.norm_real]
    by_cases hx : x ∈ tsupport χ
    · refine (norm_add_le _ _).trans ?_
      simp only [norm_mul]
      exact add_le_add (mul_le_mul (hχ₀ x hx) (hDerivative x hx a i j) (norm_nonneg _) hA)
        (mul_le_mul ((norm_scalarPartial_le_first χ x a).trans (hχ₁ x hx))
          (hValue x hx i j) (norm_nonneg _) hB)
    · have hχzero := image_eq_zero_of_notMem_tsupport hx
      have hχD : scalarPartial χ a x = 0 := by
        simp only [scalarPartial, fderiv_of_notMem_tsupport ℝ hx, zero_apply]
      simp only [hχzero, hχD, zero_mul, add_zero, norm_zero]
      exact add_nonneg (mul_nonneg hA hD) (mul_nonneg hB he)

end AnalysisFormalization.C03
