module

public import AnalysisFormalization.Rosen.CotangentGraph
public import AnalysisFormalization.Rosen.Lorentz

@[expose] public section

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

open ManifoldVolume

omit [IsManifold Model ∞ M] in
theorem rosenTarget_eq (h : RosenInside I c) (all : RosenCovers I c) :
    (chartAt CoordinateSpace c).target = screenSlab I := by
  apply Subset.antisymm _ h
  intro y hy
  have hy' := (all ((chartAt CoordinateSpace c).symm y)).2
  rw [(chartAt CoordinateSpace c).right_inv hy] at hy'
  exact hy'

variable [MeasurableSpace M] [BorelSpace M]

omit [IsManifold Model ∞ M] in
theorem rosenChartEmbedding (all : RosenCovers I c) :
    MeasurableEmbedding (chartAt CoordinateSpace c) := by
  let e := chartAt CoordinateSpace c
  let f : M ≃ₜ e.target := {
    toFun := fun x => ⟨e x, e.mapsTo (all x).1⟩
    invFun := fun y => e.symm y.val
    left_inv := fun x => e.left_inv (all x).1
    right_inv := fun y => Subtype.ext (e.right_inv y.property)
    continuous_toFun := (continuous_iff_continuousAt.mpr fun x => e.continuousAt (all x).1).subtype_mk _
    continuous_invFun := e.continuousOn_symm.comp_continuous continuous_subtype_val (fun y => y.property) }
  exact (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).comp f.measurableEmbedding

theorem rosenVolume [SecondCountableTopology M] (hI : IsOpen I) (h : RosenInside I c) (all : RosenCovers I c)
    (shape : ScreenCoordinates I (.atPoint c) B γ) (hg : IsSmooth B) (F : CoordinateSpace → ℝ) :
    let G := fun x => Real.sqrt |(screenField γ x).det| * F (rosenBase x)
    (Integrable (fun x => F (chartAt CoordinateSpace c x)) (geometricMeasure B) ↔
      Integrable G (slabVolume I)) ∧
    (∫ x, F (chartAt CoordinateSpace c x) ∂geometricMeasure B) = ∫ x, G x ∂slabVolume I := by
  intro G
  let E := chartAt CoordinateSpace c
  let J := metricComponents (coordinateBilinear B c)
  let R := (volume : Measure CoordinateSpace).restrict (screenSlab I)
  have ms := (screenSlab_isOpen hI).measurableSet
  have eq := map_chart_geometricMeasure B c
  have src : E.source = univ := eq_univ_of_forall fun x => (all x).1
  rw [src, Measure.restrict_univ, rosenTarget_eq h all] at eq
  change (geometricMeasure B).map E =
    ((volume : Measure CoordinateSpace).withDensity (LorentzVolume.density J)).restrict (screenSlab I) at eq
  rw [restrict_withDensity ms] at eq
  have con : ContinuousOn J (screenSlab I) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      (ManifoldBilinear.contDiffOn_metricComponents B hg c i j).continuousOn.mono h
  have hm := LorentzVolume.aemeasurable_density_restrict volume J _ ms con
  have fin : ∀ᵐ y ∂R, LorentzVolume.density J y < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have pres : MeasurePreserving rosenBase (slabVolume I) R :=
    (PiLp.volume_preserving_toLp (Fin 4)).restrict_preimage ms
  let T := fun y => (LorentzVolume.density J y).toReal • F y
  have cmp : T ∘ rosenBase =ᵐ[slabVolume I] G := by
    filter_upwards [slabVolume_ae_mem I hI] with x hx
    have same : J (rosenBase x) = screenField γ x :=
      (fixedForm_eq_preferred_components B c (h (show rosenBase x ∈ screenSlab I from hx))).symm.trans
        (shape hx)
    simp only [T, Function.comp_apply, LorentzVolume.density, same,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul, G]
  have emb := rosenChartEmbedding all
  have e := rosenBase.toHomeomorph.measurableEmbedding
  have a : Integrable F ((geometricMeasure B).map E) ↔ Integrable (F ∘ E) (geometricMeasure B) :=
    emb.integrable_map_iff
  have b := emb.integral_map (μ := geometricMeasure B) F
  rw [eq, integrable_withDensity_iff_integrable_smul₀' hm fin] at a
  rw [eq, integral_withDensity_eq_integral_toReal_smul₀ hm fin] at b
  exact ⟨a.symm.trans ((pres.integrable_comp_emb e).symm.trans (integrable_congr cmp)),
    b.symm.trans ((pres.integral_comp e T).symm.trans (integral_congr_ae cmp))⟩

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

open ContravariantTensor IntrinsicScalarEinstein CurvatureDifference BackgroundConnection
open AnalysisFormalization.RosenMultiscale (CoordinateMetric)

def rosenTensor (I : Set ℝ) (c : M) (Q : ContravariantTwoTensor M) (x : baseSlab I) : CoordinateMetric :=
  fun i j => contravariantComponents Q c (rosenBase x.val) i j

theorem rosenTensor_tests (hI : IsOpen I) (h : RosenInside I c) (all : RosenCovers I c)
    (Q : ContravariantTwoTensor M) (test : IsTensorTest Q) :
    (∀ i j, HasLocalSmoothBaseTests (fun x => rosenTensor I c Q x i j)) ∧
      HasCompactSupport (rosenTensor I c Q) := by
  constructor
  · intro i j x
    exact ⟨baseSlab I, fun z => contravariantComponents Q c (rosenBase z) i j, baseSlab_isOpen hI,
      x.property, (test.2.2 c i j).comp rosenBase.contDiff.contDiffOn (fun z hz => h hz), fun _ _ => rfl⟩
  · let f : M → baseSlab I := fun x => ⟨rosenProjected c x, (all x).2⟩
    have cf : Continuous f := (rosenProjected_cont all).subtype_mk _
    have cp := test.2.1.image cf
    apply cp.of_isClosed_subset (isClosed_tsupport _) (closure_minimal _ cp.isClosed)
    intro x hx
    have xt : rosenBase x.val ∈ (chartAt CoordinateSpace c).target := h x.property
    refine ⟨(chartAt CoordinateSpace c).symm (rosenBase x.val), subset_closure ?_, Subtype.ext ?_⟩
    · intro zero
      apply hx
      ext i j
      simp only [rosenTensor, contravariantComponents, zero]
      rfl
    · change rosenBase.symm (chartAt CoordinateSpace c ((chartAt CoordinateSpace c).symm (rosenBase x.val))) = _
      rw [(chartAt CoordinateSpace c).right_inv xt, ContinuousLinearEquiv.symm_apply_apply]

theorem rosenTensor_phase (h : RosenInside I c) (Q : ContravariantTwoTensor M) (p : phaseDomain I) :
    intrinsicTensorPhase Q (rosenInto h p).val =
      ∑ k : Index × Index, rosenTensor I c Q (screenPhaseBase p) k.1 k.2 * p.val.2 k.1 * p.val.2 k.2 := by
  have eq := rosenInto_chart h p
  have base : chartAt CoordinateSpace c (rosenInto h p).val.1 = rosenBase p.val.1 := congrArg Prod.fst eq
  have fiber : cotangentCoords c (rosenInto h p).val = p.val.2 := congrArg Prod.snd eq
  rw [intrinsicTensorPhase_eq_components Q c _ (rosenInto_source h p), Fintype.sum_prod_type]
  simp only [base, fiber, rosenTensor, screenPhaseBase, mul_assoc]

theorem rosenEinstein_matrix (hI : IsOpen I) (h : RosenInside I c)
    (shape : ScreenCoordinates I (.atPoint c) B γ) (x : Coordinate) (hx : x ∈ baseSlab I) :
    chartEinstein B c (rosenBase x) = screenEinstein γ x := by
  have eq : EqOn (metricComponents (coordinateBilinear B c)) (metricComponents (screenBilinear γ))
      (screenSlab I) := fun y hy => (fixedForm_eq_preferred_components B c (h hy)).symm.trans (shape.components hy)
  have ric : coordinateRicci (computedConnection (coordinateBilinear B c)) (rosenBase x) = screenRicci γ x :=
    funext fun i => funext fun j => ricciOnChart (screenSlab_isOpen hI) eq hx i j
  have metric : metricComponents (coordinateBilinear B c) (rosenBase x) = screenField γ x :=
    (eq hx).trans (screenField_eq_metricComponents γ x).symm
  unfold chartEinstein chartScalarCurvature
  rw [ric, metric]
  rfl

def rosenChartPair (B : Field (M := M)) (c : M) (Q : ContravariantTwoTensor M) (y : CoordinateSpace) : ℝ :=
  ∑ i, ∑ j, contravariantComponents Q c y i j * chartEinstein B c y i j

theorem rosenTensor_base (hI : IsOpen I) (h : RosenInside I c)
    (shape : ScreenCoordinates I (.atPoint c) B γ) (Q : ContravariantTwoTensor M) (x : baseSlab I) :
    Real.sqrt |(screenField γ x.val).det| * rosenChartPair B c Q (rosenBase x.val) =
      ∑ k : Index × Index, rosenTensor I c Q x k.1 k.2 * screenEinstein γ x.val k.1 k.2 *
        Real.sqrt |(screenField γ x.val).det| := by
  rw [rosenChartPair, rosenEinstein_matrix hI h shape x.val x.property, Fintype.sum_prod_type, mul_comm]
  simp only [rosenTensor, Finset.sum_mul]

end AnalysisFormalization.RosenPlaneWave.Intrinsic

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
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

def rosenTest (h : RosenInside I c) (a : CotangentBundle M → ℝ) (p : phaseDomain I) : ℝ :=
  a (rosenInto h p).val

theorem rosenTest_smooth (hI : IsOpen I) (h : RosenInside I c) (a : CotangentBundle M → ℝ)
    (ha : ContMDiffOn CotangentModelWithCorners 𝓘(ℝ) ∞ a puncturedCotangent) :
    HasLocalSmoothRepresentatives (rosenTest h a) := by
  intro p
  exact ⟨phaseDomain I, (a ∘ cotangentChartInverse c) ∘ rosenPhase, phaseDomain_isOpen hI,
    p.property, (contDiffOn_cotangent_test_chart c a ha).comp rosenPhase.contDiff.contDiffOn
      (fun _ hz => rosenTarget h hz), fun _ _ => rfl⟩

theorem rosenTest_compact (h : RosenInside I c) (all : RosenCovers I c) (a : CotangentBundle M → ℝ)
    (hc : HasCompactSupport (fun p : puncturedCotangent (M := M) => a p.val)) :
    HasCompactSupport (rosenTest h a) := by
  have cp := hc.isCompact.image (rosenBack_continuous all)
  apply cp.of_isClosed_subset (isClosed_tsupport _) (closure_minimal _ cp.isClosed)
  intro p hp
  exact ⟨rosenInto h p, subset_closure hp, (rosenHomeomorph h all).symm_apply_apply p⟩

theorem rosenDerivative (hI : IsOpen I) (h : RosenInside I c) (shape : ScreenCoordinates I (.atPoint c) B γ)
    (hg : IsSmooth B) (hn : IsNondegenerate B) (hs : IsSymmetric B) (pos : ∀ u ∈ I, (γ u).PosDef)
    (a : CotangentBundle M → ℝ)
    (ha : ContMDiffOn CotangentModelWithCorners 𝓘(ℝ) ∞ a puncturedCotangent)
    (p : phaseDomain I) (hd : p.val.2 = du) :
    actualHamiltonDerivative B a (rosenInto h p).val =
      intrinsicHamilton (screenField γ) (rosenTest h a) p := by
  let F := a ∘ cotangentChartInverse c
  have diff : DifferentiableAt ℝ F (rosenBase p.val.1, du) := by
    have ht := rosenTarget h p.property
    change (rosenBase p.val.1, p.val.2) ∈ puncturedPhaseTarget c at ht
    rw [hd] at ht
    exact ((contDiffOn_cotangent_test_chart c a ha).contDiffAt
      ((isOpen_puncturedPhaseTarget c).mem_nhds ht)).differentiableAt (by simp)
  rw [actualHamiltonDerivative_in_chart B hg hn hs a ha c (rosenInto_source h p) (rosenInto h p).property,
    chartHamiltonDerivative, rosenInto_chart,
    intrinsicHamilton_eq_representative hI (screenField γ) (rosenTest h a) p (phaseDomain I) (F ∘ rosenPhase)
      (phaseDomain_isOpen hI) p.property (fun _ _ => rfl)]
  change fderiv ℝ F (rosenBase p.val.1, p.val.2) (hamiltonVector (chartInverse B c) (rosenBase p.val.1, p.val.2)) =
    AnalysisFormalization.RosenMultiscale.Transport.canonicalHamilton (screenField γ)
      (fun x ξ => F (rosenBase x, ξ)) p.val.1 p.val.2
  rw [hd, rosenVelocity hI h shape pos p.val.1 p.property.1, map_neg,
    screenHamilton_canonical_du γ I hI (fun u hu => isUnit_iff_ne_zero.mpr (pos u hu).det_pos.ne')
      _ p.val.1 p.property.1]
  let J : Coordinate →L[ℝ] Phase := rosenBase.toContinuousLinearMap.prod 0
  have hj : HasFDerivAt (fun x => (rosenBase x, du)) J p.val.1 :=
    rosenBase.hasFDerivAt.prodMk (hasFDerivAt_const _ _)
  have df := diff.hasFDerivAt.comp p.val.1 hj
  unfold AnalysisFormalization.RosenMultiscale.Transport.basePartial
  change _ = -fderiv ℝ (F ∘ (fun x => (rosenBase x, du))) p.val.1 (Pi.single 1 1)
  rw [df.fderiv]
  rfl

theorem rosenTransport (hI : IsOpen I) (h : RosenInside I c) (shape : ScreenCoordinates I (.atPoint c) B γ)
    (hg : IsSmooth B) (hn : IsNondegenerate B) (hs : IsSymmetric B) (pos : ∀ u ∈ I, (γ u).PosDef)
    (rep : ScreenFullKineticRepresentation I γ (phaseMeasure I (screenKineticWeight γ)))
    (all : RosenCovers I c) (a : CotangentBundle M → ℝ)
    (ha : ContMDiffOn CotangentModelWithCorners 𝓘(ℝ) ∞ a puncturedCotangent)
    (hc : HasCompactSupport (fun p : puncturedCotangent (M := M) => a p.val)) :
    Integrable (fun p => actualHamiltonDerivative B a p.val) (rosenMeasure h γ) ∧
      (∫ p, actualHamiltonDerivative B a p.val ∂rosenMeasure h γ) = 0 := by
  have emb : MeasurableEmbedding (rosenInto h) := (rosenHomeomorph h all).measurableEmbedding
  have transfer := rep.transport _ (rosenTest_smooth hI h a ha) (rosenTest_compact h all a hc)
  have eq : (fun p => actualHamiltonDerivative B a (rosenInto h p).val) =ᵐ[phaseMeasure I (screenKineticWeight γ)]
      intrinsicHamilton (screenField γ) (rosenTest h a) :=
    (phaseMeasure_ae_du I hI _).mono fun p hd => rosenDerivative hI h shape hg hn hs pos a ha p hd
  rw [rosenMeasure, emb.integrable_map_iff, emb.integral_map]
  exact ⟨transfer.1.congr eq.symm, (integral_congr_ae eq).trans transfer.2⟩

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

open ManifoldVolume IntrinsicScalarEinstein ContravariantTensor
open AnalysisFormalization.CausalTransportResults
variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem rosenEinstein (hI : IsOpen I) (h : RosenInside I c) (all : RosenCovers I c)
    (shape : ScreenCoordinates I (.atPoint c) B γ) (hg : IsSmooth B)
    (hn : IsNondegenerate B) (hs : IsSymmetric B)
    (rep : ScreenFullKineticRepresentation I γ (phaseMeasure I (screenKineticWeight γ)))
    (Q : ContravariantTwoTensor M) (test : IsTensorTest Q) :
    Integrable (einsteinPair B hn Q) (geometricMeasure B) ∧
    Integrable (fun p => intrinsicTensorPhase Q p.val) (rosenMeasure h γ) ∧
    (∫ x, einsteinPair B hn Q x ∂geometricMeasure B) =
      ∫ p, intrinsicTensorPhase Q p.val ∂rosenMeasure h γ := by
  obtain ⟨sm, cp⟩ := rosenTensor_tests hI h all Q test
  have identity := rep.einstein_moments _ sm cp
  let F := rosenChartPair B c Q
  let G := fun x => Real.sqrt |(screenField γ x).det| * F (rosenBase x)
  have vol := rosenVolume hI h all shape hg F
  have eq : einsteinPair B hn Q = fun x => F (chartAt CoordinateSpace c x) :=
    funext fun x => einsteinPair_eq_components B hg hs hn Q c x (all x).1
  have emb : MeasurableEmbedding (rosenInto h) := (rosenHomeomorph h all).measurableEmbedding
  have sub := MeasurableEmbedding.subtype_coe (baseSlab_isOpen hI).measurableSet
  have ig : Integrable G ((screenSlabMeasure I).map Subtype.val) := by
    apply sub.integrable_map_iff.mpr
    exact identity.2.1.congr (Eventually.of_forall fun x => (rosenTensor_base hI h shape Q x).symm)
  have jg := sub.integral_map (μ := screenSlabMeasure I) G
  rw [screenSlabMeasure_map I hI] at ig jg
  rw [eq, rosenMeasure, emb.integrable_map_iff, emb.integral_map]
  refine ⟨vol.1.mpr ig, identity.1.congr (Eventually.of_forall fun p => (rosenTensor_phase h Q p).symm), ?_⟩
  exact vol.2.trans (jg.trans ((integral_congr_ae (Eventually.of_forall (rosenTensor_base hI h shape Q))).trans
    (identity.2.2.symm.trans (integral_congr_ae (Eventually.of_forall fun p => (rosenTensor_phase h Q p).symm)))))

/-- Intrinsic equations on the entire product spacetime, for the explicit Rosen pushforward. -/
theorem rosenIntrinsic {r : Metric (M := M)} {g : ℕ → Field (M := M)} {γn : ℕ → ℝ → Screen}
    (data : Admissible r B g) (hI : IsOpen I) (h : RosenInside I c) (all : RosenCovers I c)
    (shape : ScreenCoordinates I (.atPoint c) B γ)
    (seq : ∀ n, ScreenCoordinates I (.atPoint c) (g n) (γn n))
    (pos : ∀ u ∈ I, (γ u).PosDef) (seqpos : ∀ n u, u ∈ I → (γn n u).PosDef) :
    let ν := rosenMeasure h γ
    let hn := data.lorentzLimit.isNondegenerate
    (∀ u ∈ I, 0 ≤ screenDefectDensity γ u) ∧
    ν.Regular ∧ ν {p | dualEnergy B hn p.val ≠ 0} = 0 ∧
    (∀ K : Set M, IsCompact K →
      let Q := {p : puncturedCotangent (M := M) | p.val.1 ∈ K}
      ν Q < ⊤ ∧ ∀ s : Metric (M := M),
        (∫⁻ p, ENNReal.ofReal (Q.indicator (fun q => (cotangentNorm s q.val)^2) p) ∂ν) < ⊤) ∧
    (∀ Q : ContravariantTwoTensor M, IsTensorTest Q →
      Integrable (einsteinPair B hn Q) (geometricMeasure B) ∧
      Integrable (fun p => intrinsicTensorPhase Q p.val) ν ∧
      (∫ x, einsteinPair B hn Q x ∂geometricMeasure B) = ∫ p, intrinsicTensorPhase Q p.val ∂ν) ∧
    ∀ a : CotangentBundle M → ℝ, ContMDiffOn CotangentModelWithCorners 𝓘(ℝ) ∞ a puncturedCotangent →
      HasCompactSupport (fun p : puncturedCotangent (M := M) => a p.val) →
      Integrable (fun p => actualHamiltonDerivative B a p.val) ν ∧
      (∫ p, actualHamiltonDerivative B a p.val ∂ν) = 0 := by
  intro ν hn
  obtain ⟨density, rep⟩ := screenClosureOfAdmissible (c := .atPoint c) data hI h shape seq pos seqpos
  have hg := data.smoothLimit
  have hs := data.lorentzLimit.isSymmetric
  have hw := screenKineticWeight_continuousOn γ I hI (screenSmooth (c := .atPoint c) h shape hg) pos
  have hp : ∀ u ∈ I, 0 ≤ screenKineticWeight γ u :=
    fun u hu => mul_nonneg (density u hu) (Real.sqrt_nonneg _)
  exact ⟨density, rosenRegular h all rep, rosenNull hI h shape hg hn hs pos,
    fun K hk => ⟨rosenMass h all rep K hk, fun s => rosenMoment hI h all hw hp s K hk⟩,
    rosenEinstein hI h all shape hg hn hs rep, rosenTransport hI h shape hg hn hs pos rep all⟩

end AnalysisFormalization.RosenPlaneWave.Intrinsic

end
