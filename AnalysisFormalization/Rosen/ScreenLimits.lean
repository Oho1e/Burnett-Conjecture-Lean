module

public import AnalysisFormalization.Analysis.GaugeProjection.StrongCompactness.ReceivingCovariantL2Geometry
public import AnalysisFormalization.Geometry.MaximalChart.VacuumTransfer
public import AnalysisFormalization.Results.CausalTransportStatements
public import AnalysisFormalization.Rosen.Closure

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace AnalysisFormalization.RosenPlaneWave.ScreenChart

open Set Filter MeasureTheory AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry ConnectionDifference BackgroundConnection
open CurvatureDifference AuxiliaryConnection CovariantTensorNorm MaximalChart
open ManifoldMetric ManifoldBilinear ManifoldTensorNorm IntrinsicDhMeasure
open AnalysisFormalization.RosenPlaneWave AdmissibleLocal
open AnalysisFormalization.CausalTransportResults
open scoped Topology ContDiff ENNReal Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace CoordinateSpace M]

/-- Equality of metric components on an open set also identifies the second
coordinate derivatives used in the Ricci tensor. -/
theorem ricciOnChart {U : Set CoordinateSpace} (op : IsOpen U)
    {f k : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace}
    (same : EqOn (metricComponents f) (metricComponents k) U)
    {x : CoordinateSpace} (hx : x ∈ U) (i j : Index) :
    coordinateRicci (computedConnection f) x i j =
      coordinateRicci (computedConnection k) x i j := by
  have conn : EqOn (computedConnection f) (computedConnection k) U := by
    intro y hy
    have jets := coordinateJet_congr (metricComponents f) (metricComponents k) y
      (same.eventuallyEq_of_mem (op.mem_nhds hy))
    rw [computedConnection, computedConnection, same hy, jets]
  have deriv : coordinateConnectionJet (computedConnection f) x =
      coordinateConnectionJet (computedConnection k) x := by
    funext d a b c
    have near : (fun y => computedConnection f y a b c) =ᶠ[𝓝 x]
        (fun y => computedConnection k y a b c) := by
      filter_upwards [op.mem_nhds hx] with y hy using
        congrFun (congrFun (congrFun (conn hy) a) b) c
    exact DFunLike.congr_fun near.fderiv_eq (EuclideanSpace.single d 1)
  rw [coordinateRicci, coordinateRicci, conn hx, deriv]

/-- The fixed chart gives the Rosen matrices on the slab. All values
outside this open set are immaterial. -/
def ScreenCoordinates (I : Set ℝ) (c : AtlasChart M) (B : Field (M := M)) (γ : ℝ → Screen) : Prop :=
  EqOn (metricComponents (fixedForm B c)) (fun x => screenMetric (γ (x 0))) (screenSlab I)

variable {I : Set ℝ} {c : AtlasChart M} {B G : Field (M := M)} {γ δ : ℝ → Screen}

theorem ScreenCoordinates.components (h : ScreenCoordinates I c B γ) :
    EqOn (metricComponents (fixedForm B c)) (metricComponents (screenBilinear γ)) (screenSlab I) := by
  rw [screenBilinear_components]
  exact h

theorem screenDifference (hB : ScreenCoordinates I c B γ) (hG : ScreenCoordinates I c G δ) :
    EqOn (metricComponents (fixedForm (G - B) c))
      (fun y => metricComponents (screenBilinear δ) y - metricComponents (screenBilinear γ) y)
      (screenSlab I) := by
  intro x hx
  change metricComponents (fixedForm G c) x - metricComponents (fixedForm B c) x = _
  rw [hG.components hx,hB.components hx]

theorem screenJet [IsManifold Model ∞ M] (hI : IsOpen I) (r : Metric (M := M))
    (hB : ScreenCoordinates I c B γ) (hG : ScreenCoordinates I c G δ)
    {x : CoordinateSpace} (hx : x ∈ screenSlab I) :
    fixedCovariantJet r.inner (G - B) c x =
      auxiliaryPerturbationJet (fixedForm r.inner c) (screenBilinear γ) (screenBilinear δ) x := by
  have same := screenDifference hB hG
  have jets := coordinateJet_congr _ _ x (same.eventuallyEq_of_mem ((screenSlab_isOpen hI).mem_nhds hx))
  unfold fixedCovariantJet auxiliaryPerturbationJet
  rw [same hx, jets]

end AnalysisFormalization.RosenPlaneWave.ScreenChart

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace AnalysisFormalization.RosenPlaneWave.ScreenChart

open Set Filter MeasureTheory AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry ConnectionDifference BackgroundConnection
open CurvatureDifference AuxiliaryConnection CovariantTensorNorm MaximalChart
open ManifoldMetric ManifoldBilinear ManifoldTensorNorm IntrinsicDhMeasure
open AnalysisFormalization.RosenPlaneWave AdmissibleLocal
open AnalysisFormalization.CausalTransportResults
open scoped Topology ContDiff ENNReal Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace CoordinateSpace M]
  [IsManifold Model ∞ M]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
variable {r : Metric (M := M)} {B : Field (M := M)} {g : ℕ → Field (M := M)}
variable {I : Set ℝ} {c : AtlasChart M} {γn : ℕ → ℝ → Screen} {γ : ℝ → Screen}

open AnalysisFormalization.Microlocal.AtlasVolumeGradient (normScalar_eq_fixedCovariantJet)

omit [T2Space M] in
/-- Enlarge a compact set before applying the essential bound. This also
covers compact sets of zero volume, uniformly over the whole sequence. -/
theorem compactDhPointwise (h : Admissible r B g) (K : Set M) (ck : IsCompact K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n, ∀ x ∈ K, ‖normScalar r (g n - B) x‖ ≤ D := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace CoordinateSpace M
  let μ := ManifoldVolume.geometricMeasure B
  let _ : μ.IsOpenPosMeasure :=
    ManifoldVolumeRegularity.geometricMeasure_isOpenPosMeasure B h.smoothLimit h.lorentzLimit.isNondegenerate
  obtain ⟨L, cl, inside, _⟩ := exists_compact_between ck isOpen_univ (subset_univ K)
  obtain ⟨D, pos, bound⟩ := h.compactFirstDerivative L cl
  refine ⟨D, pos, fun n => ?_⟩
  have sm := IntrinsicCov2.isSmooth_difference (g n) B (h.smoothSequence n) h.smoothLimit
  exact AnalysisFormalization.Analysis.LocalAeBound.norm_le_on_of_eLpNorm_top_le μ
    isOpen_interior inside interior_subset (continuous_normScalar r _ sm).norm.continuousOn
    pos (bound n)

omit [T2Space M] in
/-- The full covariant derivative norm on the slab has a common pointwise
bound, hence the required essential bound with any coordinate measure. -/
theorem screenDerivativeBound (h : Admissible r B g) (hI : IsOpen I)
    (inside : screenSlab I ⊆ c.chart.target)
    (limit : ScreenCoordinates I c B γ) (seq : ∀ n, ScreenCoordinates I c (g n) (γn n))
    (K : Set CoordinateSpace) (ck : IsCompact K) (sub : K ⊆ screenSlab I) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n, ∀ μ : Measure CoordinateSpace,
      eLpNorm (fun x => norm3 (metricComponents (fixedForm r.inner c) x)
        (auxiliaryPerturbationJet (fixedForm r.inner c) (screenBilinear γ) (screenBilinear (γn n)) x))
          ⊤ (μ.restrict K) ≤ ENNReal.ofReal D := by
  have cont := c.chart.continuousOn_symm.mono (sub.trans inside)
  obtain ⟨D, pos, bound⟩ := compactDhPointwise h _ (ck.image_of_continuousOn cont)
  refine ⟨D, pos, ?_⟩
  intro n μ
  let f := fun x => norm3 (metricComponents (fixedForm r.inner c) x)
    (auxiliaryPerturbationJet (fixedForm r.inner c) (screenBilinear γ) (screenBilinear (γn n)) x)
  have eq (x : CoordinateSpace) (hx : x ∈ K) : f x = normScalar r (g n - B) (c.chart.symm x) := by
    have sm := IntrinsicCov2.isSmooth_difference (g n) B (h.smoothSequence n) h.smoothLimit
    rw [normScalar_eq_fixedCovariantJet r (g n - B) sm c (inside (sub hx)),
      screenJet hI r limit (seq n) (sub hx)]
  have sm := IntrinsicCov2.isSmooth_difference (g n) B (h.smoothSequence n) h.smoothLimit
  have cf : ContinuousOn f K :=
    ((continuous_normScalar r (g n - B) sm).comp_continuousOn cont).congr (fun x hx => eq x hx)
  have ae : AEStronglyMeasurable f (μ.restrict K) := cf.aestronglyMeasurable ck.measurableSet
  rw [eLpNorm_exponent_top ae]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [ae_restrict_mem ck.measurableSet] with x hx
  rw [eq x hx]
  exact bound n _ (mem_image_of_mem _ hx)

/-- On any fixed Rosen chart, the manifold hypotheses supply all the
coordinate convergence, derivative and vacuum assumptions of the closure theorem. -/
theorem screenPhysicalSequence (h : Admissible r B g) (hI : IsOpen I)
    (inside : screenSlab I ⊆ c.chart.target)
    (limit : ScreenCoordinates I c B γ) (seq : ∀ n, ScreenCoordinates I c (g n) (γn n))
    (smooth : ∀ i j, ContDiffOn ℝ ∞ (fun u => γ u i j) I)
    (smoothSeq : ∀ n i j, ContDiffOn ℝ ∞ (fun u => γn n u i j) I)
    (positive : ∀ u ∈ I, (γ u).PosDef) (positiveSeq : ∀ n u, u ∈ I → (γn n u).PosDef) :
    ScreenPhysicalSequence I γn γ (fixedForm r.inner c) := by
  refine ⟨smooth, smoothSeq, positive, positiveSeq, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact ((fixedForm_components_smooth r.inner (isSmooth_inner r) c i j).mono inside).of_le (by simp)
  · exact fun _ hx => fixedRiemannian_posDef r c (inside hx)
  · intro K ck sub
    have cp := ck.image_of_continuousOn (c.chart.continuousOn_symm.mono (sub.trans inside))
    refine Metric.tendstoUniformlyOn_iff.mpr ?_
    intro ε pos
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.locallyUniform _ cp) ε pos] with n hn
    intro x hx
    have small := hn _ (mem_image_of_mem _ hx)
    rw [physicalNorm2_eq_fixed r (g n - B) c (inside (sub hx)),
      screenDifference limit (seq n) (sub hx)] at small
    exact small
  · intro K ck sub
    obtain ⟨D, pos, estimate⟩ := screenDerivativeBound h hI inside limit seq K ck sub
    exact ⟨D, pos, fun n => estimate n (screenLimitMeasure γ)⟩
  · intro n x hx i j
    rw [← ricciOnChart (screenSlab_isOpen hI) (seq n).components hx i j]
    exact fixedForm_coordinateVacuum_of_intrinsic (g n) (h.smoothSequence n)
      (h.lorentzSequence n).isSymmetric (h.lorentzSequence n).isNondegenerate
      (h.vacuum n) c x (inside hx) i j

end AnalysisFormalization.RosenPlaneWave.ScreenChart

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace AnalysisFormalization.RosenPlaneWave.ScreenChart

open Set Filter MeasureTheory AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry ConnectionDifference BackgroundConnection
open CurvatureDifference AuxiliaryConnection CovariantTensorNorm MaximalChart
open ManifoldMetric ManifoldBilinear ManifoldTensorNorm IntrinsicDhMeasure
open AnalysisFormalization.RosenPlaneWave AdmissibleLocal
open AnalysisFormalization.CausalTransportResults
open scoped Topology ContDiff ENNReal Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace CoordinateSpace M]
  [IsManifold Model ∞ M]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
variable {r : Metric (M := M)} {B : Field (M := M)} {g : ℕ → Field (M := M)}
variable {I : Set ℝ} {c : AtlasChart M} {γn : ℕ → ℝ → Screen} {γ : ℝ → Screen}

open AnalysisFormalization.RosenGeneral.Transport (phaseMeasure)

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- Recover every entry of the screen along the coordinate line v=y¹=y²=0. -/
theorem screenSmooth (inside : screenSlab I ⊆ c.chart.target)
    (shape : ScreenCoordinates I c B γ) (smooth : IsSmooth B) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun u => γ u i j) I := by
  have axis : ContDiff ℝ ∞ screenAxis := by
    have eq : screenAxis = fun u : ℝ => u • (EuclideanSpace.single 0 1 : CoordinateSpace) := by
      funext u
      ext k
      by_cases hk : k = 0 <;> simp [screenAxis, hk, PiLp.smul_apply, smul_eq_mul]
    rw [eq]
    exact contDiff_id.smul contDiff_const
  have maps : MapsTo screenAxis I (screenSlab I) := by
    intro u hu
    change screenAxis u 0 ∈ I
    rwa [screenAxis_zero]
  have entry := fixedForm_components_smooth B smooth c (screenIndex i) (screenIndex j)
  refine (((entry.mono inside).comp axis.contDiffOn maps)).congr ?_
  intro u hu
  change γ u i j =
    metricComponents (fixedForm B c) (screenAxis u) (screenIndex i) (screenIndex j)
  rw [shape (maps hu)]
  change γ u i j = screenMetric (γ (screenAxis u 0)) (screenIndex i) (screenIndex j)
  rw [screenAxis_zero, screenMetric_screenEntry]

/-- The only additional data are the Rosen coordinate form on a common
open slab and positivity of the two-dimensional screens. -/
theorem screenSequenceOfAdmissible (h : Admissible r B g) (hI : IsOpen I)
    (inside : screenSlab I ⊆ c.chart.target)
    (limit : ScreenCoordinates I c B γ) (seq : ∀ n, ScreenCoordinates I c (g n) (γn n))
    (positive : ∀ u ∈ I, (γ u).PosDef) (positiveSeq : ∀ n u, u ∈ I → (γn n u).PosDef) :
    ScreenPhysicalSequence I γn γ (fixedForm r.inner c) :=
  screenPhysicalSequence h hI inside limit seq
    (screenSmooth inside limit h.smoothLimit)
    (fun n => screenSmooth inside (seq n) (h.smoothSequence n)) positive positiveSeq

/-- The geometric sequence gives the full phase measure on the Rosen slab.
The density and both kinetic identities use the same limit screen. -/
theorem screenClosureOfAdmissible (h : Admissible r B g) (hI : IsOpen I)
    (inside : screenSlab I ⊆ c.chart.target)
    (limit : ScreenCoordinates I c B γ) (seq : ∀ n, ScreenCoordinates I c (g n) (γn n))
    (positive : ∀ u ∈ I, (γ u).PosDef) (positiveSeq : ∀ n u, u ∈ I → (γn n u).PosDef) :
    (∀ u ∈ I, 0 ≤ screenDefectDensity γ u) ∧
      ScreenFullKineticRepresentation I γ (phaseMeasure I (screenKineticWeight γ)) := by
  have data := screenSequenceOfAdmissible h hI inside limit seq positive positiveSeq
  exact ⟨data.density_nonneg hI, two_polarization_rosen_closure I hI γn γ _ data⟩

end AnalysisFormalization.RosenPlaneWave.ScreenChart

end
