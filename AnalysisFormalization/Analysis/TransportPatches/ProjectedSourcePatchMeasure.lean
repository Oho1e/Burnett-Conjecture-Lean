module

public import AnalysisFormalization.Analysis.GaugeProjection.ProjectedVacuumSourceOnChart

@[expose] public section

/-! Propagate an explicit pointwise remainder bound through the actual
whole-space projection, retaining the measure of the same patch. -/
set_option autoImplicit false
set_option maxRecDepth 3800
set_option maxHeartbeats 4300000

noncomputable section

namespace AnalysisFormalization.C03

open Set MeasureTheory AnalysisFormalization.P01 AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry.ConnectionDifference AnalysisFormalization.Geometry.CurvatureDifference
open AnalysisFormalization.A07 (coordinateDerivative)
open scoped ENNReal ContDiff BigOperators

private theorem partial_smooth (f : CoordinateSpace → ℝ) (a : Index)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (scalarPartial f a) := by
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem partial_tsupport (f : CoordinateSpace → ℝ) (a : Index) :
    tsupport (scalarPartial f a) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  apply support_fderiv_subset ℝ
  intro hz
  apply hx
  simp [scalarPartial, hz]

private def complexCompactSchwartz (f : CoordinateSpace → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : SchwartzMap CoordinateSpace ℂ :=
  (hc.mono' (by
    intro x hx
    apply subset_tsupport f
    intro h
    simp [h] at hx)).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)

private theorem complexCompactSchwartz_partial (f : CoordinateSpace → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (a : Index) (x : CoordinateSpace) :
    coordinateDerivative a (complexCompactSchwartz f hf hc) x = (scalarPartial f a x : ℂ) := by
  rw [coordinateDerivative, LineDeriv.lineDerivOpCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h := (Complex.ofRealCLM.hasFDerivAt.comp x
    (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => (f y : ℂ)) x = _ at h
  change fderiv ℝ (fun y => (f y : ℂ)) x (EuclideanSpace.single a 1) = _
  rw [h]
  rfl

private theorem smooth_gauge (inv g : CoordinateSpace → Tensor2)
    (hi : SmoothCoordinateComponents inv) (hg : SmoothCoordinateComponents g) (j : Index) :
    ContDiff ℝ ∞ (fun x => coordinateGaugeCovector inv g x j) := by
  have h : (fun x => coordinateGaugeCovector inv g x j) = (fun x =>
      (∑ a, ∑ b, inv x a b * scalarPartial (fun y => g y b j) a x) -
      (∑ a, ∑ b, inv x a b * scalarPartial (fun y => g y a b) j x) / 2) := rfl
  rw [h]
  unfold SmoothCoordinateComponents at hi
  have hp (a b c : Index) : ContDiff ℝ ∞ (scalarPartial (fun x => g x b c) a) :=
    partial_smooth _ a (hg b c)
  fun_prop

private theorem metricMixedJet_symmetric (g : CoordinateSpace → Tensor2)
    (hg : SmoothCoordinateComponents g) (x : CoordinateSpace) (a b : Index) :
    coordinateSecondMetricJet g x a b = coordinateSecondMetricJet g x b a := by
  funext i j
  let f : CoordinateSpace → ℝ := fun y => g y i j
  have h := ((hg i j).contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hg i j).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h' := h.eq (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
  change scalarPartial (scalarPartial f b) a x = scalarPartial (scalarPartial f a) b x
  have eval (v : CoordinateSpace) :
      fderiv ℝ (fun y => fderiv ℝ f y v) x = (fderiv ℝ (fderiv ℝ f) x).flip v := by
    have hD := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)).fderiv
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using hD
  unfold scalarPartial
  rw [eval, eval]
  exact h'

private theorem metricSecondJet_symmetric (g : CoordinateSpace → Tensor2)
    (hs : ∀ x, IsSymmetricTensor (g x)) (x : CoordinateSpace) (a b : Index) :
    IsSymmetricTensor (coordinateSecondMetricJet g x a b) := by
  intro i j
  have h : (fun y => g y i j) = (fun y => g y j i) := funext fun y => hs y i j
  change scalarPartial (scalarPartial (fun y => g y i j) b) a x =
    scalarPartial (scalarPartial (fun y => g y j i) b) a x
  rw [h]

/-- A pointwise bound on the explicit localized vacuum remainder gives
the same volume factor for the actual projected full-space source. -/
theorem norm_projectedLocalizedSource_le_patch_measure
    (g inv g₀ : CoordinateSpace → Tensor2) (χ : CoordinateSpace → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hg : SmoothCoordinateComponents g) (hi : SmoothCoordinateComponents inv)
    (hg₀ : SmoothCoordinateComponents g₀)
    (hInvSym : ∀ x ∈ tsupport χ, IsSymmetricTensor (inv x))
    (hSym : ∀ x, IsSymmetricTensor (g x))
    (hVac : ∀ x ∈ tsupport χ, ∀ i j, coordinateRicci
      (fun y => christoffel (inv y) (coordinateJet g y)) x i j = 0)
    (K : Set CoordinateSpace) (hK : IsCompact K) (hχK : tsupport χ ⊆ K)
    (M : ℝ) (hM : 0 ≤ M)
    (hR : ∀ x ∈ tsupport χ, ∀ i j, ‖localizedVacuumSourceRemainder inv g g₀ χ x i j‖ ≤ M) :
    ‖projectionFullL2 (projectionMatrixToL2
      (localizedWaveSourceSchwartz inv g g₀ χ hχ hc hi hg hg₀))‖ ≤
      ‖projectionFullL2‖ * (ENNReal.ofReal M * volume K ^ ((1 : ℝ) / 2)).toReal := by
  let Q := localizedWaveSourceSchwartz inv g g₀ χ hχ hc hi hg hg₀
  let V := localizedGaugeSchwartz inv g χ hχ hc hi hg
  let R : ProjectionSchwartzMatrix := fun i j =>
    Q i j - (coordinateDerivative i (V j) + coordinateDerivative j (V i))
  have hDecomp (i j : Index) (x : CoordinateSpace) :
      Q i j x = coordinateDerivative i (V j) x + coordinateDerivative j (V i) x + R i j x := by
    simp only [R, sub_apply, add_apply]
    ring
  have hMajorant (i j : Index) (x : CoordinateSpace) :
      ‖R i j x‖ ≤ K.indicator (fun _ => M) x := by
    have hv (a b : Index) : coordinateDerivative a (V b) x =
        (scalarPartial (fun y => χ y * coordinateGaugeCovector inv g y b) a x : ℂ) :=
      complexCompactSchwartz_partial _ (hχ.mul (smooth_gauge inv g hi hg b)) hc.mul_right a x
    change ‖Q i j x - (coordinateDerivative i (V j) x + coordinateDerivative j (V i) x)‖ ≤ _
    rw [hv, hv]
    by_cases hx : x ∈ tsupport χ
    · have hId := localizedVacuumSource_eq_symmetrizedGauge_add_remainder inv g g₀ χ x i j
        (hχ.differentiable (by simp)) (fun a => (partial_smooth χ a hχ).differentiable (by simp) x)
        (fun a b => (hg a b).differentiable (by simp))
        (fun a b => (hg₀ a b).differentiable (by simp))
        (fun d a b => (partial_smooth _ d (hg a b)).differentiable (by simp) x)
        (fun d a b => (partial_smooth _ d (hg₀ a b)).differentiable (by simp) x)
        (fun a b => (hi a b).differentiable (by simp) x) (hInvSym x hx)
        (metricMixedJet_symmetric g hg x) (metricSecondJet_symmetric g hSym x)
        (fun b => (smooth_gauge inv g hi hg b).differentiable (by simp) x) (hVac x hx i j)
      change ‖(scalarWaveAt (inv x) (fun y => χ y * (g y i j - g₀ y i j)) x : ℂ) - _‖ ≤ _
      rw [hId, Complex.ofReal_add, Complex.ofReal_add, add_sub_cancel_left, Complex.norm_real,
        indicator_of_mem (hχK hx)]
      exact hR x hx i j
    · let z (y : CoordinateSpace) := χ y * (g y i j - g₀ y i j)
      have hz : tsupport z ⊆ tsupport χ := tsupport_mul_subset_left
      have hZero (a b : Index) : scalarPartial (scalarPartial z b) a x = 0 :=
        image_eq_zero_of_notMem_tsupport
          (fun h => hx (hz (partial_tsupport z b (partial_tsupport (scalarPartial z b) a h))))
      have hvZero (a b : Index) : scalarPartial (fun y => χ y * coordinateGaugeCovector inv g y b) a x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_mul_subset_left (partial_tsupport _ a h)))
      change ‖(scalarWaveAt (inv x) z x : ℂ) - _‖ ≤ _
      simp only [hvZero, scalarWaveAt, hZero, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero,
        add_zero, sub_zero, norm_zero]
      by_cases hxK : x ∈ K
      · rwa [indicator_of_mem hxK]
      · rw [indicator_of_notMem hxK]
  calc
    _ ≤ ‖projectionFullL2‖ * (eLpNorm (K.indicator (fun _ => M)) 2 volume).toReal :=
      norm_projectionFullL2_localized_source_le Q R V hDecomp K hK M hMajorant
    _ = _ := by
      rw [eLpNorm_indicator_const hK.isClosed.measurableSet.nullMeasurableSet (by norm_num) (by simp),
        ← ofReal_norm, Real.norm_of_nonneg hM]
      norm_num

end AnalysisFormalization.C03
