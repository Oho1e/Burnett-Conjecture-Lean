module

public import AnalysisFormalization.Rosen.ScreenLimits

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace AnalysisFormalization.RosenPlaneWave.Intrinsic

open Set Filter MeasureTheory AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry ConnectionDifference ManifoldMetric ManifoldBilinear
open MaximalChart UnitNullCompactness CotangentAngularExtension ActualTestLift RadialHamilton
open UnitNullAngular (Phase chartInverse)
open AnalysisFormalization.RosenMultiscale.Transport (Coordinate du P)
open AnalysisFormalization.RosenGeneral.Transport
open AnalysisFormalization.RosenPlaneWave AdmissibleLocal
open AnalysisFormalization.RosenPlaneWave.ScreenChart
open scoped Topology ContDiff ENNReal Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace CoordinateSpace M]
  [IsManifold Model ∞ M]
variable {I : Set ℝ} {c : M} {B : Field (M := M)} {γ : ℝ → Screen}
attribute [local instance] puncturedMeasurable puncturedBorel

def rosenBase : Coordinate ≃L[ℝ] CoordinateSpace :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Index => ℝ)).symm

def rosenPhase : (Coordinate × Coordinate) ≃L[ℝ] Phase :=
  rosenBase.prodCongr (ContinuousLinearEquiv.refl ℝ Coordinate)

def RosenInside (I : Set ℝ) (c : M) : Prop :=
  screenSlab I ⊆ (chartAt CoordinateSpace c).target

def RosenCovers (I : Set ℝ) (c : M) : Prop :=
  ∀ x : M, x ∈ (chartAt CoordinateSpace c).source ∧ (chartAt CoordinateSpace c x) 0 ∈ I

omit [IsManifold Model ∞ M] in
theorem rosenTarget (h : RosenInside I c) {z : Coordinate × Coordinate} (hz : z ∈ phaseDomain I) :
    rosenPhase z ∈ puncturedPhaseTarget c :=
  ⟨⟨h (show rosenBase z.1 ∈ screenSlab I from hz.1), trivial⟩, hz.2⟩

def rosenInto (h : RosenInside I c) (p : phaseDomain I) : puncturedCotangent (M := M) :=
  ⟨cotangentChartInverse c (rosenPhase p.val), cotangentChartInverse_mem_punctured (rosenTarget h p.property)⟩

theorem rosenInto_continuous (h : RosenInside I c) : Continuous (rosenInto h) := by
  have f := rosenPhase.continuous.comp (continuous_subtype_val (p := fun z => z ∈ phaseDomain I))
  exact ((contMDiffOn_cotangentChartInverse c).continuousOn.comp_continuous f
    (fun p => (rosenTarget h p.property).1)).subtype_mk _

theorem rosenInto_measurable (h : RosenInside I c) : Measurable (rosenInto h) :=
  (rosenInto_continuous h).measurable

theorem rosenInto_source (h : RosenInside I c) (p : phaseDomain I) :
    (rosenInto h p).val ∈ cotangentSource c :=
  cotangentChartInverse_mapsTo c (rosenTarget h p.property).1

theorem rosenInto_chart (h : RosenInside I c) (p : phaseDomain I) :
    cotangentChart c (rosenInto h p).val = rosenPhase p.val :=
  cotangentChart_right_inv c (rosenTarget h p.property).1

theorem rosenInto_injective (h : RosenInside I c) : Function.Injective (rosenInto h) := by
  intro p q e
  apply Subtype.ext
  apply rosenPhase.injective
  rw [← rosenInto_chart h p, ← rosenInto_chart h q, e]

def rosenMeasure (h : RosenInside I c) (γ : ℝ → Screen) : Measure (puncturedCotangent (M := M)) :=
  (phaseMeasure I (screenKineticWeight γ)).map (rosenInto h)

def rosenBack (all : RosenCovers I c) (p : puncturedCotangent (M := M)) : phaseDomain I :=
  ⟨rosenPhase.symm (cotangentChart c p.val), (all p.val.1).2,
    (cotangentChart_mem_puncturedPhaseTarget c (all p.val.1).1 p.property).2⟩

theorem rosenBack_continuous (all : RosenCovers I c) : Continuous (rosenBack all) := by
  have t : Continuous (fun p : puncturedCotangent (M := M) => cotangentChart c p.val) :=
    (contMDiffOn_cotangentChart c).continuousOn.comp_continuous continuous_subtype_val
      (fun p => (all p.val.1).1)
  exact (rosenPhase.symm.continuous.comp t).subtype_mk _

def rosenHomeomorph (h : RosenInside I c) (all : RosenCovers I c) :
    phaseDomain I ≃ₜ puncturedCotangent (M := M) where
  toFun := rosenInto h
  invFun := rosenBack all
  left_inv p := Subtype.ext (by
    change rosenPhase.symm (cotangentChart c (rosenInto h p).val) = p.val
    rw [rosenInto_chart, ContinuousLinearEquiv.symm_apply_apply])
  right_inv p := Subtype.ext (by
    change cotangentChartInverse c (rosenPhase (rosenPhase.symm (cotangentChart c p.val))) = p.val
    rw [ContinuousLinearEquiv.apply_symm_apply, cotangentChart_left_inv c (all p.val.1).1])
  continuous_toFun := rosenInto_continuous h
  continuous_invFun := rosenBack_continuous all

end AnalysisFormalization.RosenPlaneWave.Intrinsic

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace AnalysisFormalization.RosenPlaneWave.Intrinsic

open Set Filter MeasureTheory AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry ConnectionDifference ManifoldMetric ManifoldBilinear
open ManifoldMetricTransition MaximalChart UnitNullCompactness CotangentAngularExtension ActualTestLift RadialHamilton
open UnitNullAngular (Phase chartInverse)
open AnalysisFormalization.RosenMultiscale.Transport (Coordinate du P)
open AnalysisFormalization.RosenGeneral.Transport
open AnalysisFormalization.RosenPlaneWave AdmissibleLocal
open AnalysisFormalization.RosenPlaneWave.ScreenChart
open scoped Topology ContDiff ENNReal Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace CoordinateSpace M]
  [IsManifold Model ∞ M]
variable {I : Set ℝ} {c : M} {B : Field (M := M)} {γ : ℝ → Screen}
attribute [local instance] puncturedMeasurable puncturedBorel

theorem rosenP (h : RosenInside I c) (shape : ScreenCoordinates I (.atPoint c) B γ)
    (x : CoordinateSpace) (hx : x ∈ screenSlab I) (ξ : Covector) :
    coordinateP (chartInverse B c) (x, ξ) = P (screenField γ) (rosenBase.symm x) ξ := by
  have eq : metricComponents (coordinateBilinear B c) x = screenMetric (γ (x 0)) :=
    (fixedForm_eq_preferred_components B c (h hx)).symm.trans (shape hx)
  unfold coordinateP chartInverse
  rw [eq]
  rfl

theorem rosenNullPoint (h : RosenInside I c) (shape : ScreenCoordinates I (.atPoint c) B γ)
    (hn : IsNondegenerate B) (hs : IsSymmetric B) (pos : ∀ u ∈ I, (γ u).PosDef)
    (p : phaseDomain I) (hp : p.val.2 = du) :
    dualEnergy B hn (rosenInto h p).val = 0 := by
  have e := coordinateP_cotangentChart B hn hs c (rosenInto_source h p)
  rw [rosenInto_chart] at e
  change coordinateP _ (rosenBase p.val.1, p.val.2) = _ at e
  rw [rosenP h shape _ p.property.1, hp, ContinuousLinearEquiv.symm_apply_apply,
    screenHamilton_du γ _ (isUnit_iff_ne_zero.mpr (pos _ p.property.1).det_pos.ne')] at e
  linarith

theorem rosenNull (hI : IsOpen I) (h : RosenInside I c) (shape : ScreenCoordinates I (.atPoint c) B γ)
    (hg : IsSmooth B) (hn : IsNondegenerate B) (hs : IsSymmetric B) (pos : ∀ u ∈ I, (γ u).PosDef) :
    rosenMeasure h γ {p | dualEnergy B hn p.val ≠ 0} = 0 := by
  have hc : Continuous (fun p : puncturedCotangent (M := M) => dualEnergy B hn p.val) :=
    (contMDiff_dualEnergy B hg hn hs).continuous.comp continuous_subtype_val
  have ms : MeasurableSet {p : puncturedCotangent (M := M) | dualEnergy B hn p.val ≠ 0} :=
    (isClosed_eq hc (continuous_const (y := (0 : ℝ)))).isOpen_compl.measurableSet
  rw [rosenMeasure, Measure.map_apply (rosenInto_measurable h) ms]
  apply measure_mono_null _ (phaseMeasure_closed_graph_carrier I hI (screenKineticWeight γ)).2
  exact fun p hp hd => hp (rosenNullPoint h shape hn hs pos p hd)

theorem rosenVelocity (hI : IsOpen I) (h : RosenInside I c) (shape : ScreenCoordinates I (.atPoint c) B γ)
    (pos : ∀ u ∈ I, (γ u).PosDef) (x : Coordinate) (hx : x ∈ baseSlab I) :
    hamiltonVector (chartInverse B c) (rosenBase x, du) =
      -(rosenBase (Pi.single 1 1), (0 : Covector)) := by
  have unit (u : ℝ) (hu : u ∈ I) := isUnit_iff_ne_zero.mpr (pos u hu).det_pos.ne'
  have eq : (fun ξ => coordinateP (chartInverse B c) (rosenBase x, ξ)) = P (screenField γ) x := by
    funext ξ
    rw [rosenP h shape (rosenBase x) hx, ContinuousLinearEquiv.symm_apply_apply]
  have near : (fun y => coordinateP (chartInverse B c) (y, du)) =ᶠ[𝓝 (rosenBase x)]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [(screenSlab_isOpen hI).mem_nhds (show rosenBase x ∈ screenSlab I from hx)] with y hy
    rw [rosenP h shape _ hy]
    exact screenHamilton_du γ (rosenBase.symm y) (unit _ hy)
  apply Prod.ext
  · ext i
    change fderiv ℝ (fun ξ => coordinateP (chartInverse B c) (rosenBase x, ξ)) du (Pi.single i 1) =
      -((Pi.single 1 (1 : ℝ) : Coordinate) i)
    rw [eq, (screenHamilton_momentum_fderiv_du γ x (unit _ hx)).fderiv]
    fin_cases i <;> simp
  · funext i
    change -fderiv ℝ (fun y => coordinateP (chartInverse B c) (y, du)) (rosenBase x) (coordinateBasis i) =
      -(0 : ℝ)
    rw [near.fderiv_eq]
    simp

end AnalysisFormalization.RosenPlaneWave.Intrinsic

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace AnalysisFormalization.RosenPlaneWave.Intrinsic

open Set Filter MeasureTheory AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry ConnectionDifference ManifoldMetric ManifoldBilinear
open ManifoldMetricTransition MaximalChart UnitNullCompactness CotangentAngularExtension ActualTestLift RadialHamilton
open UnitNullAngular (Phase chartInverse)
open AnalysisFormalization.RosenMultiscale.Transport (Coordinate du P)
open AnalysisFormalization.RosenGeneral.Transport
open AnalysisFormalization.RosenPlaneWave AdmissibleLocal
open AnalysisFormalization.RosenPlaneWave.ScreenChart
open scoped Topology ContDiff ENNReal Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace CoordinateSpace M]
  [IsManifold Model ∞ M]
variable {I : Set ℝ} {c : M} {B : Field (M := M)} {γ : ℝ → Screen}
attribute [local instance] puncturedMeasurable puncturedBorel

/-- In a global product chart the graph of the actual covector du is closed
in the punctured cotangent bundle and carries all of the pushed measure. -/
theorem rosenGraph (hI : IsOpen I) (h : RosenInside I c) (all : RosenCovers I c)
    (shape : ScreenCoordinates I (.atPoint c) B γ)
    (hn : IsNondegenerate B) (hs : IsSymmetric B) (pos : ∀ u ∈ I, (γ u).PosDef) :
    let K := {p : puncturedCotangent (M := M) | cotangentCoords c p.val = du}
    IsClosed K ∧ rosenMeasure h γ Kᶜ = 0 ∧ ∀ p ∈ K, dualEnergy B hn p.val = 0 := by
  intro K
  have co : Continuous (fun p : puncturedCotangent (M := M) => cotangentCoords c p.val) :=
    (continuousOn_cotangentCoords c).comp_continuous continuous_subtype_val (fun p => (all p.val.1).1)
  have cl : IsClosed K := isClosed_eq co continuous_const
  refine ⟨cl, ?_, ?_⟩
  · rw [rosenMeasure, Measure.map_apply (rosenInto_measurable h) cl.isOpen_compl.measurableSet]
    apply measure_mono_null _ (phaseMeasure_closed_graph_carrier I hI (screenKineticWeight γ)).2
    intro p hp he
    exact hp ((congrArg Prod.snd (rosenInto_chart h p)).trans he)
  · intro p hp
    have eq : rosenInto h (rosenBack all p) = p := (rosenHomeomorph h all).apply_symm_apply p
    have en := rosenNullPoint h shape hn hs pos (rosenBack all p) hp
    rwa [eq] at en

end AnalysisFormalization.RosenPlaneWave.Intrinsic

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace AnalysisFormalization.RosenPlaneWave.Intrinsic

open Set Filter MeasureTheory AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry ConnectionDifference ManifoldMetric ManifoldBilinear
open ManifoldMetricTransition MaximalChart UnitNullCompactness CotangentAngularExtension ActualTestLift RadialHamilton
open UnitNullAngular (Phase chartInverse)
open AnalysisFormalization.RosenMultiscale.Transport (Coordinate du P)
open AnalysisFormalization.RosenGeneral.Transport
open AnalysisFormalization.RosenPlaneWave AdmissibleLocal
open AnalysisFormalization.RosenPlaneWave.ScreenChart
open scoped Topology ContDiff ENNReal Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace CoordinateSpace M]
  [IsManifold Model ∞ M]
variable {I : Set ℝ} {c : M} {B : Field (M := M)} {γ : ℝ → Screen}
attribute [local instance] puncturedMeasurable puncturedBorel

open AnalysisFormalization.RosenMultiscale.Transport (du_ne_zero)

theorem rosenRegular (h : RosenInside I c) (all : RosenCovers I c)
    (rep : ScreenFullKineticRepresentation I γ (phaseMeasure I (screenKineticWeight γ))) :
    (rosenMeasure h γ).Regular := by
  have := rep.regular
  exact Measure.Regular.map (rosenHomeomorph h all)

def rosenProjected (c : M) (x : M) : Coordinate := rosenBase.symm (chartAt CoordinateSpace c x)

omit [IsManifold Model ∞ M] in
theorem rosenProjected_cont (all : RosenCovers I c) : Continuous (rosenProjected c) :=
  rosenBase.symm.continuous.comp (continuous_iff_continuousAt.mpr fun x =>
    (chartAt CoordinateSpace c).continuousAt (all x).1)

theorem rosenProjected_into (h : RosenInside I c) (p : phaseDomain I) :
    rosenProjected c (rosenInto h p).val.1 = p.val.1 := by
  have e := congrArg Prod.fst (rosenInto_chart h p)
  change chartAt CoordinateSpace c (rosenInto h p).val.1 = rosenBase p.val.1 at e
  rw [rosenProjected, e, ContinuousLinearEquiv.symm_apply_apply]

theorem rosenMass (h : RosenInside I c) (all : RosenCovers I c)
    (rep : ScreenFullKineticRepresentation I γ (phaseMeasure I (screenKineticWeight γ)))
    (K : Set M) (hk : IsCompact K) :
    rosenMeasure h γ {p | p.val.1 ∈ K} < ⊤ := by
  have emb : MeasurableEmbedding (rosenInto h) := (rosenHomeomorph h all).measurableEmbedding
  rw [rosenMeasure, emb.map_apply]
  apply lt_of_le_of_lt _ (rep.locally_finite_over_base _ (hk.image (rosenProjected_cont all)) ?_)
  · exact measure_mono (fun p hp => ⟨(rosenInto h p).val.1, hp, rosenProjected_into h p⟩)
  · rintro _ ⟨x, _, rfl⟩
    exact (all x).2

theorem rosenMoment (hI : IsOpen I) (h : RosenInside I c) (all : RosenCovers I c)
    (hw : ContinuousOn (screenKineticWeight γ) I) (hp : ∀ u ∈ I, 0 ≤ screenKineticWeight γ u)
    (r : Metric (M := M)) (K : Set M) (hk : IsCompact K) :
    let Q := {p : puncturedCotangent (M := M) | p.val.1 ∈ K}
    (∫⁻ p, ENNReal.ofReal (Q.indicator (fun q => (cotangentNorm r q.val)^2) p) ∂rosenMeasure h γ) < ⊤ := by
  intro Q
  let L := rosenProjected c '' K
  have ck : IsCompact L := hk.image (rosenProjected_cont all)
  have sub : L ⊆ baseSlab I := by
    rintro _ ⟨x, _, rfl⟩
    exact (all x).2
  let F := fun q : Coordinate × Coordinate => (cotangentNorm r (cotangentChartInverse c (rosenPhase q)))^2
  have cont : ContinuousOn (fun x : Coordinate => F (x,du)) L := by
    have t : MapsTo (fun x => rosenPhase (x,du)) L (puncturedPhaseTarget c) :=
      fun _ hx => rosenTarget h ⟨sub hx, du_ne_zero⟩
    have φ := rosenPhase.continuous.comp (continuous_id.prodMk (continuous_const (y := du)))
    exact ((contMDiffOn_cotangentNorm r).continuousOn.comp
      ((contMDiffOn_cotangentChartInverse c).continuousOn.comp φ.continuousOn
        (fun _ hx => (t hx).1)) (fun _ hx => cotangentChartInverse_mem_punctured (t hx))).pow 2
  have bound := phaseMeasure_compact_continuous_fiber_weight I hI _ hw hp ck sub F cont
  have emb : MeasurableEmbedding (rosenInto h) := (rosenHomeomorph h all).measurableEmbedding
  have ms : MeasurableSet {p : phaseDomain I | p.val.1 ∈ L} :=
    ck.isClosed.measurableSet.preimage (measurable_fst.comp measurable_subtype_coe)
  rw [rosenMeasure, emb.lintegral_map]
  rw [← lintegral_indicator ms] at bound
  refine lt_of_le_of_lt (lintegral_mono ?_) bound
  intro p
  change ENNReal.ofReal (Q.indicator (fun q => (cotangentNorm r q.val)^2) (rosenInto h p)) ≤ _
  by_cases e : rosenInto h p ∈ Q
  · have inside : p ∈ {p : phaseDomain I | p.val.1 ∈ L} :=
      ⟨(rosenInto h p).val.1, e, rosenProjected_into h p⟩
    rw [indicator_of_mem inside, indicator_of_mem e]
    exact le_rfl
  · rw [indicator_of_notMem e, ENNReal.ofReal_zero]
    exact bot_le

end AnalysisFormalization.RosenPlaneWave.Intrinsic

end
