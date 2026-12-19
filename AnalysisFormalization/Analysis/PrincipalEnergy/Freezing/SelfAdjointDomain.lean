module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.TestRealization
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
namespace AnalysisFormalization.QuantitativeFreezing.OperatorDomain
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open AnalysisFormalization.QuantitativeFreezing.ChartModel AnalysisFormalization.QuantitativeFreezing.Localization
open AnalysisFormalization.QuantitativeFreezing.TestSymbols AnalysisFormalization.QuantitativeFreezing.AmplitudeReduction
open scoped ContDiff ENNReal NNReal Topology FourierTransform ComplexConjugate BigOperators

abbrev ChartOperator (Ω : Set E) := ChartL2 Ω →ₗ.[ℂ] ChartL2 Ω

/-- These equalities are in the restricted measure. No choice of a continuous
representative and no pointwise action of the operator is required. -/
def TestGraph (Ω : Set E) (A : ChartOperator Ω) (b : ChartOp) : Prop :=
  ∀ u : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) →
    tsupport (u : E → ℂ) ⊆ Ω → ∃ f : A.domain,
      ((f : ChartL2 Ω) : E → ℂ) =ᵐ[volume.restrict Ω] (u : E → ℂ) ∧
      ((A f) : E → ℂ) =ᵐ[volume.restrict Ω] b u

variable {Ω : Set E} {A : ChartOperator Ω} {b : ChartOp}

theorem realizedOfSelfAdjoint (s : IsSelfAdjoint A) (h : TestGraph Ω A b) :
    RealizedOnTests Ω b := by
  have adj := LinearPMap.adjoint_isFormalAdjoint s.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp s] at adj
  exact ⟨A.domain,A.toFun,fun f g => (adj f g).symm,h⟩

theorem pairOfSelfAdjoint (s : IsSelfAdjoint A) (h : TestGraph Ω A b) : TestPair Ω b :=
  pairOfRealization (realizedOfSelfAdjoint s h)

theorem addSupport {u v : SchwartzMap E ℂ}
    (hu : tsupport (u : E → ℂ) ⊆ Ω) (hv : tsupport (v : E → ℂ) ⊆ Ω) :
    tsupport ((u+v : SchwartzMap E ℂ) : E → ℂ) ⊆ Ω := by
  apply Subset.trans _ (union_subset hu hv)
  exact tsupport_add _ _

theorem addGraph (h : TestGraph Ω A b) {u v : SchwartzMap E ℂ}
    (cu : HasCompactSupport (u : E → ℂ)) (cv : HasCompactSupport (v : E → ℂ))
    (hu : tsupport (u : E → ℂ) ⊆ Ω) (hv : tsupport (v : E → ℂ) ⊆ Ω) :
    b (u+v) =ᵐ[volume.restrict Ω] b u + b v := by
  obtain ⟨f,hf,tf⟩ := h u cu hu
  obtain ⟨g,hg,tg⟩ := h v cv hv
  obtain ⟨k,hk,tk⟩ := h (u+v) (cu.add cv) (addSupport hu hv)
  have same : k = f + g := by
    apply Subtype.ext
    change (k : ChartL2 Ω) = (f : ChartL2 Ω) + (g : ChartL2 Ω)
    apply Lp.ext
    refine hk.trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [hf,hg] with x hx hy
    change u x + v x = (f : ChartL2 Ω) x + (g : ChartL2 Ω) x
    rw [hx,hy]
  subst k
  change ((A.toFun (f + g)) : E → ℂ) =ᵐ[volume.restrict Ω] b (u+v) at tk
  rw [map_add] at tk
  refine tk.symm.trans ((Lp.coeFn_add _ _).trans ?_)
  filter_upwards [tf,tg] with x hx hy
  exact congrArg₂ (· + ·) hx hy

end AnalysisFormalization.QuantitativeFreezing.OperatorDomain

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
namespace AnalysisFormalization.QuantitativeFreezing.OperatorDomain
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open AnalysisFormalization.QuantitativeFreezing.ChartModel AnalysisFormalization.QuantitativeFreezing.Localization
open AnalysisFormalization.QuantitativeFreezing.TestSymbols AnalysisFormalization.QuantitativeFreezing.AmplitudeReduction
open scoped ContDiff ENNReal NNReal Topology FourierTransform ComplexConjugate BigOperators

/-- Local continuous versions of a single almost everywhere defined field
agree on overlaps. Countability is needed only to recover the global class. -/
theorem continuousVersion {Ω : Set E} {f : E → ℂ} (o : IsOpen Ω)
    (h : ∀ x ∈ Ω, ∃ (V : Set E) (g : E → ℂ), IsOpen V ∧ x ∈ V ∧
      ContinuousOn g V ∧ f =ᵐ[volume.restrict V] g) :
    ∃ g : E → ℂ, ContinuousOn g Ω ∧ f =ᵐ[volume.restrict Ω] g := by
  classical
  choose V g op inside cont agree using (fun i : Ω => h i i.property)
  let G (x : E) := if hx : x ∈ Ω then g ⟨x,hx⟩ x else 0
  have eq (i : Ω) : EqOn G (g i) (Ω ∩ V i) := by
    intro x hx
    let j : Ω := ⟨x,hx.1⟩
    have near : g j =ᵐ[volume.restrict (V j ∩ V i)] g i :=
      Filter.EventuallyEq.trans
        (ae_restrict_of_ae_restrict_of_subset inter_subset_left (agree j).symm)
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right (agree i))
    have same := Measure.eqOn_open_of_ae_eq near ((op j).inter (op i))
      ((cont j).mono inter_subset_left) ((cont i).mono inter_subset_right)
    simp only [G,dite_eq_left hx.1]
    exact same ⟨inside j,hx.2⟩
  refine ⟨G,?_,?_⟩
  · intro x hx
    let i : Ω := ⟨x,hx⟩
    apply ((cont i).continuousAt ((op i).mem_nhds (inside i))).continuousWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ((op i).mem_nhds (inside i))] with y hy hv
      exact eq i ⟨hy,hv⟩
    · exact eq i ⟨hx,inside i⟩
  · have cov : Ω ⊆ ⋃ i, V i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,inside ⟨x,hx⟩⟩
    obtain ⟨s,ct,sub⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover V op cov
    have full : Ω ⊆ ⋃ i ∈ s, Ω ∩ V i := by
      intro x hx
      obtain ⟨i,hi,hv⟩ := mem_iUnion₂.mp (sub hx)
      exact mem_iUnion₂.mpr ⟨i,hi,hx,hv⟩
    apply ae_restrict_of_ae_restrict_of_subset full
    apply (ae_restrict_biUnion_iff (fun i => Ω ∩ V i) ct _).mpr
    intro i _
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (show Ω ∩ V i ⊆ V i from inter_subset_right)
      (agree i),ae_restrict_mem (o.measurableSet.inter (op i).measurableSet)] with x a b
    exact a.trans (eq i b).symm

end AnalysisFormalization.QuantitativeFreezing.OperatorDomain

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
namespace AnalysisFormalization.QuantitativeFreezing.OperatorDomain
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open AnalysisFormalization.QuantitativeFreezing.ChartModel AnalysisFormalization.QuantitativeFreezing.Localization
open AnalysisFormalization.QuantitativeFreezing.TestSymbols AnalysisFormalization.QuantitativeFreezing.AmplitudeReduction
open scoped ContDiff ENNReal NNReal Topology FourierTransform ComplexConjugate BigOperators

open AnalysisFormalization.Analysis.CarlesonEmbedding

/-- Local estimates on compact subsets of a single neighborhood. Only the
values in that neighborhood matter. The local formula holds almost everywhere. -/
def NearLeft (U : Set E) (a : E → E → ℝ) (b : ChartOp) : Prop :=
  ∃ p K : E → E → ℂ,
    ContDiffOn ℝ ∞ (uncurry p) (U ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (uncurry K) (U ×ˢ U) ∧
    (∀ D : Set E, IsCompact D → D ⊆ U → LeftOrder D p ∧
      ∃ H : ℝ, 1 ≤ H ∧ ChartTail D H (fun x ξ => p x ξ - (a x ξ : ℂ))) ∧
    ∀ u : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) → tsupport (u : E → ℂ) ⊆ U →
      b u =ᵐ[volume.restrict U] fun x => radianFirstOrderAction p u x + compactKernelAction K u x

/-- An off-diagonal kernel and a near-diagonal symbol in the chart.
No assumption of pointwise linearity, continuity of the output or a global symbol. -/
structure LocalOrderAE (Ω : Set E) (a : E → E → ℝ) (b : ChartOp) : Prop where
  near : ∀ c ∈ Ω, ∃ U : Set E, IsOpen U ∧ c ∈ U ∧ U ⊆ Ω ∧ NearLeft U a b
  far : ∃ G : E → E → ℂ, ContDiffOn ℝ ∞ (uncurry G) (offDiagonal Ω) ∧
    ∀ u : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) →
      tsupport (u : E → ℂ) ⊆ Ω →
      b u =ᵐ[volume.restrict (Ω \ tsupport (u : E → ℂ))] compactKernelAction G u

def NearPatch (Ω : Set E) (a : E → E → ℝ) (b : ChartOp) (c : E)
    (P : DiagonalPatch) : Prop :=
  IsOpen P.U ∧ c ∈ P.U ∧ P.U ⊆ Ω ∧ 1 ≤ P.threshold ∧
  ContDiffOn ℝ ∞ (fun z : E × E × E => P.amp z.1 z.2.1 z.2.2) (P.U ×ˢ P.U ×ˢ univ) ∧
  ChartOrderOne P.U P.amp ∧
  ChartTail P.U P.threshold (fun x ξ => P.amp x x ξ - (a x ξ : ℂ)) ∧
  ContDiffOn ℝ ∞ (uncurry P.kernel) (P.U ×ˢ P.U) ∧
  ∀ u : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) →
    tsupport (u : E → ℂ) ⊆ P.U →
    b u =ᵐ[volume.restrict P.U] fun x => chartIntegral P.amp u x + compactKernelAction P.kernel u x

variable {Ω : Set E} {a : E → E → ℝ} {b : ChartOp} {c : E}

theorem narrow (s : LocalOrderAE Ω a b) (hc : c ∈ Ω) :
    ∃ P : DiagonalPatch, NearPatch Ω a b c P := by
  obtain ⟨U,o,hcU,i,p,K,sm,sk,bd,act⟩ := s.near c hc
  obtain ⟨θ,_,cp,sub,V,v,cv,vu,ones⟩ :=
    AnalysisFormalization.P01.exists_projectedChartCutoff isCompact_singleton o (singleton_subset_iff.mpr hcU)
  have vd : V ⊆ tsupport θ := by
    intro x hx
    exact subset_tsupport _ (show θ x ≠ 0 from (ones hx).trans_ne one_ne_zero)
  obtain ⟨ord,H,high,tail⟩ := bd _ cp.isCompact sub
  have loc : LeftOrder V p := by
    intro n m
    obtain ⟨C,h⟩ := ord n m
    exact ⟨C,fun x hx => h x (vd hx)⟩
  have sp := sm.mono (Set.prod_mono vu (Set.Subset.refl _))
  refine ⟨⟨V,H,fun x _ ξ => p x ξ,K⟩,v,cv (mem_singleton c),vu.trans i,high,liftSmooth p sp,
    leftJets v p sp loc,?_,sk.mono (Set.prod_mono vu vu),?_⟩
  · intro n m
    obtain ⟨C,h⟩ := tail n m
    exact ⟨C,fun x hx => h x (vd hx)⟩
  · intro u cu su
    filter_upwards [ae_restrict_of_ae_restrict_of_subset vu (act u cu (su.trans vu))] with x hx
    exact hx.trans (congrArg (· + compactKernelAction K u x) (radianAsAmplitude p u x))

theorem nearContinuous {P : DiagonalPatch} (h : NearPatch Ω a b c P)
    (u : SchwartzMap E ℂ) (cu : HasCompactSupport (u : E → ℂ)) (su : tsupport (u : E → ℂ) ⊆ P.U) :
    ContinuousOn (fun x => chartIntegral P.amp u x + compactKernelAction P.kernel u x) P.U := by
  obtain ⟨o,_,_,_,sm,bd,_,sk,_⟩ := h
  exact (chartIntegral_continuousOn P.U o _ sm bd u cu su).add
    (kernelAction_continuousOn _ _ _ sk.continuousOn u cu su)

end AnalysisFormalization.QuantitativeFreezing.OperatorDomain

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
namespace AnalysisFormalization.QuantitativeFreezing.OperatorDomain
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open AnalysisFormalization.QuantitativeFreezing.ChartModel AnalysisFormalization.QuantitativeFreezing.Localization
open AnalysisFormalization.QuantitativeFreezing.TestSymbols AnalysisFormalization.QuantitativeFreezing.AmplitudeReduction
open scoped ContDiff ENNReal NNReal Topology FourierTransform ComplexConjugate BigOperators

variable {Ω : Set E} {a : E → E → ℝ} {A : ChartOperator Ω} {b : ChartOp}

/-- Each input is split at the point where the output is read. The
piece outside that point is evaluated with the off-diagonal kernel. -/
theorem localVersion (op : IsOpen Ω) (s : LocalOrderAE Ω a b) (h : TestGraph Ω A b)
    (u : SchwartzMap E ℂ) (cu : HasCompactSupport (u : E → ℂ)) (su : tsupport (u : E → ℂ) ⊆ Ω) :
    ∃ g : E → ℂ, ContinuousOn g Ω ∧ b u =ᵐ[volume.restrict Ω] g := by
  apply continuousVersion op
  intro x hx
  obtain ⟨P,hP⟩ := narrow s hx
  have hp := hP
  obtain ⟨o,xc,sub,_,_,_,_,_,act⟩ := hp
  obtain ⟨G,sm,far⟩ := s.far
  obtain ⟨η,se,cp,ts,W,wo,sw,_,one⟩ :=
    AnalysisFormalization.P01.exists_projectedChartCutoff isCompact_singleton o (singleton_subset_iff.mpr xc)
  have cq : HasCompactSupport (fun y : E => (η y : ℂ)) := cp.comp_left Complex.ofReal_zero
  let q := cq.toSchwartzMap (Complex.ofRealCLM.contDiff.comp se)
  have tq : tsupport (q : E → ℂ) ⊆ P.U := by
    refine Subset.trans (show tsupport (fun y : E => (η y : ℂ)) ⊆ tsupport η from ?_) ts
    apply closure_mono
    intro y hy hz
    exact hy ((congrArg Complex.ofReal hz).trans Complex.ofReal_zero)
  let v := energyProduct q u
  let w := u - v
  have vin : tsupport (v : E → ℂ) ⊆ P.U := tsupport_mul_subset_left.trans tq
  have vc : HasCompactSupport (v : E → ℂ) := cq.mul_right
  have ws : tsupport (w : E → ℂ) ⊆ tsupport (u : E → ℂ) := by
    apply closure_mono
    intro y hy
    change u y - q y * u y ≠ 0 at hy
    change u y ≠ 0
    intro z
    simp [z] at hy
  have wc : HasCompactSupport (w : E → ℂ) := cu.isCompact.of_isClosed_subset (isClosed_tsupport _) ws
  have away : x ∉ tsupport (w : E → ℂ) := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [wo.mem_nhds (sw (mem_singleton x))] with y hy
    have eq : q y = 1 := (congrArg Complex.ofReal (one hy)).trans Complex.ofReal_one
    change u y - q y * u y = 0
    simp [eq]
  let V := Ω \ tsupport (w : E → ℂ)
  have ov : IsOpen V := op.sdiff (isClosed_tsupport _)
  have av := nearContinuous hP v vc vin
  have aw := kernelOff_continuousOn Ω G sm.continuousOn w wc (ws.trans su)
  refine ⟨P.U ∩ V,_,o.inter ov,⟨xc,hx,away⟩,
    (av.mono inter_subset_left).add (aw.mono inter_subset_right),?_⟩
  have add := addGraph h vc wc (vin.trans sub) (ws.trans su)
  rw [show v+w = u from add_sub_cancel _ _] at add
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (show P.U ∩ V ⊆ Ω from inter_subset_left.trans sub) add,
    ae_restrict_of_ae_restrict_of_subset inter_subset_left (act v vc vin),
    ae_restrict_of_ae_restrict_of_subset inter_subset_right (far w wc (ws.trans su))] with y sum near off
  exact sum.trans (congrArg₂ (· + ·) near off)

def PreservesRealAE (Ω : Set E) (b : ChartOp) : Prop :=
  ∀ u : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) → tsupport (u : E → ℂ) ⊆ Ω →
    (∀ x, conj (u x) = u x) → ∀ᵐ x ∂volume.restrict Ω,
      conj ((-Complex.I) * b u x) = (-Complex.I) * b u x

/-- Pointwise representatives, unique on the open chart. Their additivity
and reality follow from the Hilbert-space and almost-everywhere facts. -/
theorem chartVersion (op : IsOpen Ω) (s : LocalOrderAE Ω a b) (h : TestGraph Ω A b)
    (real : PreservesRealAE Ω b) :
    ∃ B : ChartOp, TestGraph Ω A B ∧ PreservesReal Ω B ∧ PatchFormula Ω a B ∧
      ∀ u : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) → tsupport (u : E → ℂ) ⊆ Ω →
        b u =ᵐ[volume.restrict Ω] B u := by
  classical
  choose! B cont agree using localVersion op s h
  refine ⟨B,?_,?_,?_,agree⟩
  · intro u cu su
    obtain ⟨f,hf,tf⟩ := h u cu su
    exact ⟨f,hf,tf.trans (agree u cu su)⟩
  · intro u cu su ru
    have cc : ContinuousOn (fun x => (-Complex.I) * B u x) Ω :=
      continuousOn_const.mul (cont u cu su)
    have eq : (fun x => conj ((-Complex.I) * B u x)) =ᵐ[volume.restrict Ω]
        (fun x => (-Complex.I) * B u x) := by
      filter_upwards [agree u cu su,real u cu su ru] with x hx rx
      simpa only [hx] using rx
    have cconj : ContinuousOn (fun x => conj ((-Complex.I) * B u x)) Ω :=
      Complex.continuous_conj.comp_continuousOn cc
    exact fun x hx => Measure.eqOn_open_of_ae_eq eq op cconj cc hx
  · constructor
    · intro c hc
      obtain ⟨P,hP⟩ := narrow s hc
      have hp := hP
      obtain ⟨o,xc,sub,hi,sm,ord,tail,sk,act⟩ := hp
      refine ⟨P,⟨o,xc,sub,hi,sm,ord,tail,sk.of_le (by simp),?_⟩,sk⟩
      intro u cu su
      have ae := Filter.EventuallyEq.trans
        (ae_restrict_of_ae_restrict_of_subset sub (agree u cu (su.trans sub)).symm)
        (act u cu su)
      exact fun x hx => Measure.eqOn_open_of_ae_eq ae o
        ((cont u cu (su.trans sub)).mono sub) (nearContinuous hP u cu su) hx
    · obtain ⟨G,sk,far⟩ := s.far
      refine ⟨G,⟨sk.of_le (by simp),?_,?_⟩,sk⟩
      · intro u cu su x hx hn
        have ae := Filter.EventuallyEq.trans
          (ae_restrict_of_ae_restrict_of_subset sdiff_subset (agree u cu su).symm)
          (far u cu su)
        exact Measure.eqOn_open_of_ae_eq ae (op.sdiff (isClosed_tsupport _))
          ((cont u cu su).mono sdiff_subset)
          (kernelOff_continuousOn Ω G sk.continuousOn u cu su) ⟨hx,hn⟩
      · intro u v cu cv su sv x hx
        have csum : HasCompactSupport ((u+v : SchwartzMap E ℂ) : E → ℂ) := cu.add cv
        have sub := addSupport su sv
        have ae : B (u+v) =ᵐ[volume.restrict Ω] B u + B v := by
          filter_upwards [agree (u+v) csum sub,addGraph h cu cv su sv,agree u cu su,agree v cv sv]
            with y sum add left right
          exact sum.symm.trans (add.trans (congrArg₂ (· + ·) left right))
        exact Measure.eqOn_open_of_ae_eq ae op (cont (u+v) csum sub)
          ((cont u cu su).add (cont v cv sv)) hx

theorem testsOfOperator (op : IsOpen Ω)
    (sa : ContDiffOn ℝ ∞ (uncurry a) (Ω ×ˢ {ξ : E | ξ ≠ 0}))
    (s : IsSelfAdjoint A) (h : TestGraph Ω A b) (localData : LocalOrderAE Ω a b)
    (real : PreservesRealAE Ω b) :
    ∃ B : ChartOp, SymmetricTest Ω B ∧ ProbeOrderOne Ω a B ∧ PreservesReal Ω B ∧
      ∀ u : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) → tsupport (u : E → ℂ) ⊆ Ω →
        b u =ᵐ[volume.restrict Ω] B u := by
  obtain ⟨B,hB,re,patch,eq⟩ := chartVersion op localData h real
  have smooth := combinePatches op sa patch
  exact ⟨B,symmetricOfPair smooth (pairOfSelfAdjoint s hB),smoothToProbe sa smooth,re,eq⟩

end AnalysisFormalization.QuantitativeFreezing.OperatorDomain

end
