module

public import AnalysisFormalization.Geometry.Causality.ContinuousOrientation
public import AnalysisFormalization.Geometry.Cotangent.CausalPulse.AmbientEinsteinLift

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 5200
namespace AnalysisFormalization.CausalOrientation

open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Manifold ENNReal Topology
open AnalysisFormalization.Geometry ConnectionDifference ManifoldMetric ManifoldBilinear
open ManifoldMetricSequence FiniteCausalVolume UnitNullCompactness CotangentAngularExtension
open ActualTestLift OpenRegion CausalOrbitPulse
open AnalysisFormalization.Geometry.UnitCosphere (Cosphere hamiltonian)
open AnalysisFormalization.Microlocal.Overlap AnalysisFormalization.CausalTransportResults

variable {M : Type*} [TopologicalSpace M] [ChartedSpace CoordinateSpace M] [IsManifold Model ∞ M]

/-- The original continuous timelike field restricts to every open region.
This uses the actual preferred tangent charts on the open subtype. -/
def restrictedTime {g : Field (M := M)} (T : ContinuousTime g) (U : Opens M) :
    ContinuousTime (restrictBilinear U g) where
  vector x := T.vector x.val
  timelike x := T.timelike x.val
  continuous := by
    let V : ChartVectorField.Field (M := U) := fun x => T.vector x.val
    apply continuous_iff_continuousAt.mpr
    intro c
    apply (FiberBundle.continuousAt_section CoordinateSpace (s := V) c).mpr
    have ambient : ContinuousAt (ChartVectorField.frameVector T.vector c.val) c.val :=
      (FiberBundle.continuousAt_section CoordinateSpace (s := T.vector) c.val).mp
        T.continuous.continuousAt
    have eq : ChartVectorField.frameVector T.vector c.val ∘ (Subtype.val : U → M)
        =ᶠ[𝓝 c] ChartVectorField.frameVector V c := by
      filter_upwards [(chartAt CoordinateSpace c).open_source.mem_nhds
        (mem_chart_source CoordinateSpace c)] with y hy
      apply tangentFrame_injective c y hy
      rw [ChartVectorField.tangentFrame_frameVector V c y hy, tangentFrame_openSubtype U c y hy]
      exact ChartVectorField.tangentFrame_frameVector T.vector c.val y.val hy.2
    exact (ambient.comp continuous_subtype_val.continuousAt).congr eq

variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
attribute [local instance] puncturedMeasurable puncturedBorel

/-- Full momentum from a continuous time orientation, antisymmetry and compact
diamonds for either convention of piecewise C¹ causal curves. -/
theorem continuousMomentumLift
    (r : Metric (M := M)) (g : Field (M := M)) (hg : IsSmooth g) (hL : HasLorentzSignature g)
    (T : ContinuousTime g) (regular : Bool)
    (order : CausalOrder (continuousEndpoints T regular))
    (diam : CompactDiamonds (continuousEndpoints T regular))
    (μ : Measure (Cosphere r)) [IsLocallyFiniteMeasure μ]
    (hNull : μ {p | hamiltonian g hL.isNondegenerate p ≠ 0} = 0)
    (hMom : HasCosphereEinsteinMoments r g hL.isNondegenerate μ)
    (hTransport : HasCosphereHamiltonTransport r g μ) :
    ∃ ν : Measure (puncturedCotangent (M := M)),
      HasFullMomentumEinsteinEquations r g hL.isNondegenerate μ ν := by
  obtain ⟨o,_,_,gh⟩ := intrinsicOfContinuous hg hL T regular order diam
  exact exists_fullMomentumEinsteinLift_of_intrinsicPiecewise r g hg hL o gh.1 gh.2
    μ hNull hMom hTransport

/-- One subsequence, covariance and measure, followed by the region conclusion
for each open subspacetime. The causal order can use any continuous time field. -/
theorem continuousForwardKineticLimit
    (r : Metric (M := M)) (B : Field (M := M)) (g : ℕ → Field (M := M))
    (hB : IsSmooth B) (hg : ∀ n, IsSmooth (g n))
    (hL : HasLorentzSignature B) (hLg : ∀ n, HasLorentzSignature (g n))
    (T : ContinuousTime B)
    (vacuum : ∀ n, IntrinsicRicciTrace.IsVacuum (g n))
    (loc : LocallyUniformlyConverges r g B)
    (bd : AuxiliaryAdmissibility.CompactDhBound r B g) :
    ∃ (σ : ℕ → ℕ) (μ : Measure (Cosphere r)), StrictMono σ ∧
      (∃ A : IntrinsicAmplitudeCovariance r,
        HasOriginalIntrinsicAmplitude r B g hB hg hL.isNondegenerate σ A ∧
        HasIntrinsicPhysicalContraction r B hL.isNondegenerate A μ) ∧
      QuadraticConclusions r B hL μ ∧ CosphereTransport r B μ ∧
      ∀ (U : Opens M) (S : ContinuousTime (restrictBilinear U B)) (regular : Bool),
        CausalOrder (continuousEndpoints S regular) → CompactDiamonds (continuousEndpoints S regular) →
        ∃ ν : Measure (puncturedCotangent (M := U)), RegionConclusions U r B hL μ ν := by
  obtain ⟨o,_⟩ := smoothTime hB hL T
  have admissible : Admissible r B g :=
    ⟨hB,hg,hL,hLg,⟨o.vector,o.smooth,o.timelike⟩,vacuum,loc,bd⟩
  obtain ⟨σ,μ,monoσ,amp,quad,transport,regions⟩ := forwardKineticLimit r B g admissible
  refine ⟨σ,μ,monoσ,amp,quad,transport,?_⟩
  intro U S reg order diam
  obtain ⟨oU,_,_,gh⟩ := intrinsicOfContinuous (isSmooth_restrictBilinear U B hB)
    (hasLorentzSignature_restrictBilinear U hL) S reg order diam
  exact regions U oU gh

/-- Specialize the preceding result to the inherited time orientation.
There is no further choice of vector field in the region hypotheses. -/
theorem inheritedForwardKineticLimit
    (r : Metric (M := M)) (B : Field (M := M)) (g : ℕ → Field (M := M))
    (hB : IsSmooth B) (hg : ∀ n, IsSmooth (g n))
    (hL : HasLorentzSignature B) (hLg : ∀ n, HasLorentzSignature (g n))
    (T : ContinuousTime B)
    (vacuum : ∀ n, IntrinsicRicciTrace.IsVacuum (g n))
    (loc : LocallyUniformlyConverges r g B)
    (bd : AuxiliaryAdmissibility.CompactDhBound r B g) :
    ∃ (σ : ℕ → ℕ) (μ : Measure (Cosphere r)), StrictMono σ ∧
      (∃ A : IntrinsicAmplitudeCovariance r,
        HasOriginalIntrinsicAmplitude r B g hB hg hL.isNondegenerate σ A ∧
        HasIntrinsicPhysicalContraction r B hL.isNondegenerate A μ) ∧
      QuadraticConclusions r B hL μ ∧ CosphereTransport r B μ ∧
      ∀ (U : Opens M) (regular : Bool),
        CausalOrder (continuousEndpoints (restrictedTime T U) regular) → CompactDiamonds (continuousEndpoints (restrictedTime T U) regular) →
        ∃ ν : Measure (puncturedCotangent (M := U)), RegionConclusions U r B hL μ ν := by
  obtain ⟨σ,μ,monoσ,amp,quad,transport,regions⟩ :=
    continuousForwardKineticLimit r B g hB hg hL hLg T vacuum loc bd
  exact ⟨σ,μ,monoσ,amp,quad,transport,fun U => regions U (restrictedTime T U)⟩

end AnalysisFormalization.CausalOrientation

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 5200
namespace AnalysisFormalization.CausalOrientation

open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Manifold ENNReal Topology
open AnalysisFormalization.Geometry ConnectionDifference ManifoldMetric ManifoldBilinear
open ManifoldMetricSequence FiniteCausalVolume UnitNullCompactness CotangentAngularExtension
open ActualTestLift OpenRegion CausalOrbitPulse
open AnalysisFormalization.Geometry.UnitCosphere (Cosphere hamiltonian)
open AnalysisFormalization.Microlocal.Overlap AnalysisFormalization.CausalTransportResults

variable {M : Type*} [TopologicalSpace M] [ChartedSpace CoordinateSpace M] [IsManifold Model ∞ M]

variable {g : Field (M := M)}

/-- A choice of the timelike component in each fiber, open as a subset
of the total tangent bundle. No reference section is given. -/
structure OpenFuture (g : Field (M := M)) where
  cone : ∀ x : M, Set (TangentSpace Model x)
  opened : IsOpen {p : Bundle.TotalSpace CoordinateSpace (TangentSpace Model : M → Type _) |
    p.2 ∈ cone p.1}
  component : ∀ x : M, ∃ n : TangentSpace Model x, g x n n < 0 ∧
    cone x = {v | g x v v < 0 ∧ g x n v < 0}

/-- Test each tangent velocity against all vectors in the given
future component, without selecting a global time vector. -/
def coneSegment (F : OpenFuture g) (regular : Bool) (p q : M) : Prop :=
  ∃ (a b : ℝ) (γ : ℝ → M), a < b ∧ γ a = p ∧ γ b = q ∧
    ContMDiffOn 𝓘(ℝ) Model 1 γ (Icc a b) ∧
    ∀ t ∈ Icc a b, ∃ v : TangentSpace Model (γ t),
      HasMFDerivWithinAt 𝓘(ℝ) Model γ (Icc a b) t ((1 : ℝ →L[ℝ] ℝ).smulRight v) ∧
      (if regular then v ≠ 0 ∧ g (γ t) v v ≤ 0 ∧ ∀ n ∈ F.cone (γ t), g (γ t) n v < 0
       else g (γ t) v v ≤ 0 ∧ ∀ n ∈ F.cone (γ t), g (γ t) n v ≤ 0)

def coneEndpoints (F : OpenFuture g) (regular : Bool) : Set (M × M) :=
  {z | Relation.ReflTransGen (coneSegment F regular) z.1 z.2}

theorem coneEndpoints_eq (hL : HasLorentzSignature g) (F : OpenFuture g) (T : ContinuousTime g)
    (belongs : ∀ x, T.vector x ∈ F.cone x) (reg : Bool) :
    coneEndpoints F reg = continuousEndpoints T reg := by
  have same (x : M) (v : TangentSpace Model x) (hv : v ∈ F.cone x) :
      g x v v < 0 ∧ g x (T.vector x) v < 0 := by
    obtain ⟨n,hn,eq⟩ := F.component x
    have hT := belongs x
    rw [eq] at hv hT
    exact ⟨hv.1,strictSign hL _ hn hT.1 hT.2 hv.1.le hv.2⟩
  have eq : coneSegment F reg = continuousSegment T reg := by
    funext p q
    apply propext
    constructor
    · rintro ⟨a,b,γ,hab,hp,hq,sm,vel⟩
      refine ⟨a,b,γ,hab,hp,hq,sm,?_⟩
      intro t ht
      obtain ⟨v,der,c⟩ := vel t ht
      refine ⟨v,der,?_⟩
      cases reg <;> simp at c ⊢
      · exact ⟨c.1,c.2 _ (belongs _)⟩
      · exact ⟨c.1,c.2.1,c.2.2 _ (belongs _)⟩
    · rintro ⟨a,b,γ,hab,hp,hq,sm,vel⟩
      refine ⟨a,b,γ,hab,hp,hq,sm,?_⟩
      intro t ht
      obtain ⟨v,der,c⟩ := vel t ht
      refine ⟨v,der,?_⟩
      cases reg <;> simp at c ⊢
      · refine ⟨c.1,fun n h => ?_⟩
        exact weakSign hL _ (T.timelike _) (same _ n h).1 (same _ n h).2 c.1 c.2
      · refine ⟨c.1,c.2.1,fun n h => ?_⟩
        exact strictSign hL _ (T.timelike _) (same _ n h).1 (same _ n h).2 c.2.1 c.2.2
  unfold coneEndpoints continuousEndpoints
  rw [eq]

variable [T2Space M] [SecondCountableTopology M]

/-- Openness and fiberwise choice of component suffice for a smooth section. -/
theorem smoothOfOpenFuture (hL : HasLorentzSignature g) (F : OpenFuture g) :
    ∃ o : TimeOrientation g, ∀ x, o.vector x ∈ F.cone x := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace CoordinateSpace M
  have convex (x : M) : Convex ℝ (F.cone x) := by
    obtain ⟨n,hn,eq⟩ := F.component x
    rw [eq]
    exact convexTimelike hL _ _ hn
  have loc (x : M) : ∃ U ∈ 𝓝 x, ∃ s : ChartVectorField.Field (M := M),
      ContMDiffOn Model (Model.prod Model) ∞ (fun y => Bundle.TotalSpace.mk' CoordinateSpace y (s y)) U ∧
      ∀ y ∈ U, s y ∈ F.cone y := by
    obtain ⟨n,hn,eq⟩ := F.component x
    have hx := mem_chart_source CoordinateSpace x
    have nh := (chartAt CoordinateSpace x).open_source.mem_nhds hx
    obtain ⟨v,ev⟩ := tangentFrame_surjective x x hx n
    have inCone : tangentFrame x x v ∈ F.cone x := by
      rw [ev,eq]
      exact ⟨hn,hn⟩
    have near : ∀ᶠ y in 𝓝 x, tangentFrame x y v ∈ F.cone y :=
      ((contMDiffOn_frame x v).continuousOn.continuousAt nh).preimage_mem_nhds
        (F.opened.mem_nhds (x := Bundle.TotalSpace.mk' CoordinateSpace x (tangentFrame x x v)) inCone)
    exact ⟨_,inter_mem nh near,fun y => tangentFrame x y v,
      (contMDiffOn_frame x v).mono inter_subset_left,fun _ h => h.2⟩
  obtain ⟨s,hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local Model
    (F_fiber := CoordinateSpace) (n := ⊤) (TangentSpace Model : M → Type _) F.cone convex loc
  refine ⟨⟨s,s.contMDiff_toFun,?_⟩,hs⟩
  intro x
  obtain ⟨n,_,eq⟩ := F.component x
  have mem := hs x
  rw [eq] at mem
  exact mem.1

variable [MeasurableSpace M] [BorelSpace M]
attribute [local instance] puncturedMeasurable puncturedBorel

theorem openFutureMomentumLift
    (r : Metric (M := M)) (g : Field (M := M)) (hg : IsSmooth g) (hL : HasLorentzSignature g)
    (T : OpenFuture g) (regular : Bool)
    (order : CausalOrder (coneEndpoints T regular))
    (diam : CompactDiamonds (coneEndpoints T regular))
    (μ : Measure (Cosphere r)) [IsLocallyFiniteMeasure μ]
    (hNull : μ {p | hamiltonian g hL.isNondegenerate p ≠ 0} = 0)
    (hMom : HasCosphereEinsteinMoments r g hL.isNondegenerate μ)
    (hTransport : HasCosphereHamiltonTransport r g μ) :
    ∃ ν : Measure (puncturedCotangent (M := M)),
      HasFullMomentumEinsteinEquations r g hL.isNondegenerate μ ν := by
  obtain ⟨o,mem⟩ := smoothOfOpenFuture hL T
  rw [coneEndpoints_eq hL T (asContinuous o) mem regular] at order diam
  exact continuousMomentumLift r g hg hL (asContinuous o) regular order diam μ hNull hMom hTransport

theorem openFutureKineticLimit
    (r : Metric (M := M)) (B : Field (M := M)) (g : ℕ → Field (M := M))
    (hB : IsSmooth B) (hg : ∀ n, IsSmooth (g n))
    (hL : HasLorentzSignature B) (hLg : ∀ n, HasLorentzSignature (g n))
    (T : OpenFuture B)
    (vacuum : ∀ n, IntrinsicRicciTrace.IsVacuum (g n))
    (loc : LocallyUniformlyConverges r g B)
    (bd : AuxiliaryAdmissibility.CompactDhBound r B g) :
    ∃ (σ : ℕ → ℕ) (μ : Measure (Cosphere r)), StrictMono σ ∧
      (∃ A : IntrinsicAmplitudeCovariance r,
        HasOriginalIntrinsicAmplitude r B g hB hg hL.isNondegenerate σ A ∧
        HasIntrinsicPhysicalContraction r B hL.isNondegenerate A μ) ∧
      QuadraticConclusions r B hL μ ∧ CosphereTransport r B μ ∧
      ∀ (U : Opens M) (S : OpenFuture (restrictBilinear U B)) (regular : Bool),
        CausalOrder (coneEndpoints S regular) → CompactDiamonds (coneEndpoints S regular) →
        ∃ ν : Measure (puncturedCotangent (M := U)), RegionConclusions U r B hL μ ν := by
  obtain ⟨o,_⟩ := smoothOfOpenFuture hL T
  obtain ⟨σ,μ,monoσ,amp,quad,transport,regions⟩ :=
    continuousForwardKineticLimit r B g hB hg hL hLg (asContinuous o) vacuum loc bd
  refine ⟨σ,μ,monoσ,amp,quad,transport,?_⟩
  intro U S regular order diam
  have hU := hasLorentzSignature_restrictBilinear U hL
  obtain ⟨oU,mem⟩ := smoothOfOpenFuture hU S
  rw [coneEndpoints_eq hU S (asContinuous oU) mem regular] at order diam
  exact regions U (asContinuous oU) regular order diam

end AnalysisFormalization.CausalOrientation

end
