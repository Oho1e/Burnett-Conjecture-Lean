module

public import AnalysisFormalization.Geometry.Causality.IntrinsicRegularPiecewiseCausality
public import AnalysisFormalization.Results.CausalTransportTheorems

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
namespace AnalysisFormalization.CausalOrientation

open Bundle Set Filter
open scoped ContDiff Manifold Topology
open AnalysisFormalization.Geometry ConnectionDifference ManifoldMetric ManifoldBilinear
open FiniteCausalVolume CotangentHamiltonCauchySlice

local notation "E" => CoordinateSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- A continuous timelike section of the actual tangent bundle. -/
structure ContinuousTime [IsManifold Model ∞ M] (g : Field (M := M)) where
  vector : ChartVectorField.Field (M := M)
  continuous : Continuous (fun x => TotalSpace.mk' E x (vector x))
  timelike : ∀ x, g x (vector x) (vector x) < 0

private def tangentForm (g : Field (M := M)) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace Model x) :=
  LinearMap.mk₂ ℝ (fun u v => g x u v)
    (by intros; simp [map_add]) (by intros; simp [map_smul])
    (by intros; simp [map_add]) (by intros; simp [map_smul])

variable {g : Field (M := M)}

/-- The strict sign in a causal half-cone is invariant under a change of
timelike vector within its chosen component. -/
theorem strictSign (hL : HasLorentzSignature g) (x : M) {n w v : TangentSpace Model x}
    (hn : g x n n < 0) (hw : g x w w < 0) (hnw : g x n w < 0)
    (hv : g x v v ≤ 0) (h : g x n v < 0) : g x w v < 0 := by
  have ne : v ≠ 0 := by
    intro he
    simp [he] at h
  by_contra! wrong
  let a := g x w v
  let c := -g x n v
  have ha : 0 ≤ a := wrong
  have hc : 0 < c := neg_pos.mpr h
  let z := a • n + c • w
  have orth : g x z v = 0 := by
    simp only [z,a,c,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    ring
  have timelike : g x z z < 0 := by
    simp only [z,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hL.isSymmetric x w n]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hn.le)
        (mul_nonpos_of_nonneg_of_nonpos hc.le hnw.le)))
      (mul_neg_of_pos_of_neg hc (add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonneg_of_nonpos ha hnw.le) (mul_neg_of_pos_of_neg hc hw)))
  obtain ⟨b,hb⟩ := hL x
  exact (not_lt_of_ge hv) (positive_of_timelike_orthogonal (tangentForm g x) b hb timelike ne orth)

theorem weakSign (hL : HasLorentzSignature g) (x : M) {n w v : TangentSpace Model x}
    (hn : g x n n < 0) (hw : g x w w < 0) (hnw : g x n w < 0)
    (hv : g x v v ≤ 0) (h : g x n v ≤ 0) : g x w v ≤ 0 := by
  by_cases eq : v = 0
  · simp [eq]
  have ne : g x n v ≠ 0 := by
    intro hzero
    obtain ⟨b,hb⟩ := hL x
    exact (not_lt_of_ge hv) (positive_of_timelike_orthogonal (tangentForm g x) b hb hn eq hzero)
  exact (strictSign hL x hn hw hnw hv (lt_of_le_of_ne h ne)).le

/-- The selected open timelike cone is convex in the actual tangent fiber.
The cross-pairing is strictly negative even for very different speeds. -/
theorem convexTimelike (hL : HasLorentzSignature g) (x : M) (n : TangentSpace Model x)
    (hn : g x n n < 0) :
    Convex ℝ {v : TangentSpace Model x | g x v v < 0 ∧ g x n v < 0} := by
  intro u hu v hv a b ha hb hab
  have huv := strictSign hL x hn hu.1 hu.2 hv.1.le hv.2
  rcases ha.eq_or_lt with he | ha'
  · have eb : b = 1 := by linarith
    simpa only [← he,eb,zero_smul,one_smul,zero_add] using hv
  have first := mul_neg_of_pos_of_neg ha' hu.1
  have cross := mul_nonpos_of_nonneg_of_nonpos hb huv.le
  have last := mul_nonpos_of_nonneg_of_nonpos hb hv.1.le
  constructor
  · simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hL.isSymmetric x v u]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha' (add_neg_of_neg_of_nonpos first cross))
      (mul_nonpos_of_nonneg_of_nonpos hb
        (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha huv.le) last))
  · simp only [map_add, map_smul, smul_eq_mul]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha' hu.2)
      (mul_nonpos_of_nonneg_of_nonpos hb hv.2.le)

variable [IsManifold Model ∞ M]

/-- Freeze the value in a single tangent trivialization. The strict mixed
inequality is open because the supplied time vector is continuous. -/
theorem localTimeSection (hg : IsSmooth g) (T : ContinuousTime g) (x : M) :
    ∃ U ∈ 𝓝 x, ∃ s : ChartVectorField.Field (M := M),
      ContMDiffOn Model (Model.prod Model) ∞ (fun y => TotalSpace.mk' E y (s y)) U ∧
      ∀ y ∈ U, g y (s y) (s y) < 0 ∧ g y (T.vector y) (s y) < 0 := by
  let v := ChartVectorField.frameVector T.vector x x
  let s : ChartVectorField.Field (M := M) := fun y => tangentFrame x y v
  have hx := mem_chart_source E x
  have nh := (chartAt E x).open_source.mem_nhds hx
  have eq : s x = T.vector x := ChartVectorField.tangentFrame_frameVector T.vector x x hx
  have self : ContinuousAt (fun y => g y (s y) (s y)) x :=
    (contMDiffOn_frameBilinear_apply g hg x v v).continuousOn.continuousAt nh
  have mix : ContinuousAt (fun y => g y (T.vector y) (s y)) x := by
    have pair : ContinuousAt
        (fun y => TotalSpace.mk' ℝ («E» := Bundle.Trivial M ℝ) y (g y (T.vector y) (s y))) x :=
      hg.continuous.continuousAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
        T.continuous.continuousAt ((contMDiffOn_frame x v).continuousOn.continuousAt nh)
    simp only [FiberBundle.continuousAt_totalSpace] at pair
    exact pair.2
  have hs : ∀ᶠ y in 𝓝 x, g y (s y) (s y) < 0 := self.eventually
    (Iio_mem_nhds (show g x (s x) (s x) < 0 by rw [eq]; exact T.timelike x))
  have hm : ∀ᶠ y in 𝓝 x, g y (T.vector y) (s y) < 0 := mix.eventually
    (Iio_mem_nhds (show g x (T.vector x) (s x) < 0 by rw [eq]; exact T.timelike x))
  exact ⟨_,inter_mem nh (hs.and hm),s,(contMDiffOn_frame x v).mono inter_subset_left,
    fun _ hy => hy.2⟩

variable [T2Space M] [SecondCountableTopology M]

/-- A global smooth representative of the same time orientation. -/
theorem smoothTime (hg : IsSmooth g) (hL : HasLorentzSignature g) (T : ContinuousTime g) :
    ∃ o : TimeOrientation g, ∀ x, g x (T.vector x) (o.vector x) < 0 := by
  let cone (x : M) := {v : TangentSpace Model x | g x v v < 0 ∧ g x (T.vector x) v < 0}
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace CoordinateSpace M
  obtain ⟨s,hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local Model
    (F_fiber := E) (n := ⊤) (TangentSpace Model : M → Type _) cone
    (fun x => convexTimelike hL x _ (T.timelike x)) (localTimeSection hg T)
  exact ⟨⟨s,s.contMDiff_toFun,fun x => (hs x).1⟩,fun x => (hs x).2⟩

end AnalysisFormalization.CausalOrientation

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
namespace AnalysisFormalization.CausalOrientation

open Set Filter
open scoped ContDiff Manifold Topology
open AnalysisFormalization.Geometry ConnectionDifference ManifoldMetric ManifoldBilinear
open FiniteCausalVolume

variable {M : Type*} [TopologicalSpace M]

/-- Causality here means antisymmetry of the endpoint relation. -/
def CausalOrder (J : Set (M × M)) : Prop :=
  ∀ ⦃x y : M⦄, (x,y) ∈ J → (y,x) ∈ J → x = y

def CompactDiamonds (J : Set (M × M)) : Prop :=
  ∀ a b : M, IsCompact {z : M | (a,z) ∈ J ∧ (z,b) ∈ J}

/-- The tube lemma excludes any excursion outside the prescribed
neighborhood when both endpoints approach the same point. -/
theorem strongOfClosedOrder {J : Set (M × M)}
    (closed : IsClosed J) (order : CausalOrder J) (diam : CompactDiamonds J)
    (trans : ∀ ⦃a b c : M⦄, (a,b) ∈ J → (b,c) ∈ J → (a,c) ∈ J)
    (around : ∀ x : M, ∃ a b : M, ∀ᶠ y in 𝓝 x, (a,y) ∈ J ∧ (y,b) ∈ J) :
    LocallyNoCausalReturn J := by
  intro x U hU
  obtain ⟨O,sub,op,inside⟩ := mem_nhds_iff.mp hU
  obtain ⟨a,b,near⟩ := around x
  let K := {z : M | (a,z) ∈ J ∧ (z,b) ∈ J} ∩ Oᶜ
  have compact : IsCompact K := (diam a b).inter_right op.isClosed_compl
  let bad : Set ((M × M) × M) := {p | (p.1.1,p.2) ∈ J ∧ (p.2,p.1.2) ∈ J}
  have cl : IsClosed bad :=
    (closed.preimage ((continuous_fst.fst).prodMk continuous_snd)).inter
      (closed.preimage (continuous_snd.prodMk continuous_fst.snd))
  have avoid : ({(x,x)} : Set (M × M)) ×ˢ K ⊆ badᶜ := by
    rintro ⟨p,z⟩ ⟨hp,hz⟩ h
    change p = (x,x) at hp
    subst p
    have e : x = z := order h.1 h.2
    exact hz.2 (e ▸ inside)
  obtain ⟨W,V,hW,_,hx,hK,good⟩ :=
    generalized_tube_lemma isCompact_singleton compact cl.isOpen_compl avoid
  obtain ⟨A,hA,B,hB,pair⟩ := mem_nhds_prod_iff.mp (hW.mem_nhds (hx (mem_singleton _)))
  refine ⟨_,inter_mem (inter_mem hA hB) near,?_⟩
  intro p z q hp hq hpz hzq
  apply sub
  by_contra out
  have inK : z ∈ K := ⟨⟨trans hp.2.1 hpz,trans hzq hq.2.2⟩,out⟩
  exact (good (show ((p,q),z) ∈ W ×ˢ V from ⟨pair ⟨hp.1.1,hq.1.2⟩,hK inK⟩)) ⟨hpz,hzq⟩

variable [ChartedSpace CoordinateSpace M] [IsManifold Model ∞ M] {g : Field (M := M)}

/-- Use the continuous reference field itself to test the tangent
velocity, including one-sided derivatives at both ends. -/
def continuousSegment (T : ContinuousTime g) (regular : Bool) (p q : M) : Prop :=
  ∃ (a b : ℝ) (γ : ℝ → M), a < b ∧ γ a = p ∧ γ b = q ∧
    ContMDiffOn 𝓘(ℝ) Model 1 γ (Icc a b) ∧
    ∀ t ∈ Icc a b, ∃ v : TangentSpace Model (γ t),
      HasMFDerivWithinAt 𝓘(ℝ) Model γ (Icc a b) t ((1 : ℝ →L[ℝ] ℝ).smulRight v) ∧
      (if regular then v ≠ 0 ∧ g (γ t) v v ≤ 0 ∧ g (γ t) (T.vector (γ t)) v < 0
       else g (γ t) v v ≤ 0 ∧ g (γ t) (T.vector (γ t)) v ≤ 0)

def continuousEndpoints (T : ContinuousTime g) (regular : Bool) : Set (M × M) :=
  {z | Relation.ReflTransGen (continuousSegment T regular) z.1 z.2}

def asContinuous (o : TimeOrientation g) : ContinuousTime g :=
  ⟨o.vector,o.smooth.continuous,o.timelike⟩

theorem sameSegment (hL : HasLorentzSignature g) {T S : ContinuousTime g}
    (h : ∀ x, g x (T.vector x) (S.vector x) < 0) (reg : Bool) {p q : M}
    (path : continuousSegment T reg p q) : continuousSegment S reg p q := by
  obtain ⟨a,b,γ,hab,hp,hq,sm,vel⟩ := path
  refine ⟨a,b,γ,hab,hp,hq,sm,?_⟩
  intro t ht
  obtain ⟨v,der,cone⟩ := vel t ht
  refine ⟨v,der,?_⟩
  cases reg
  · change g _ v v ≤ 0 ∧ g _ _ v ≤ 0 at cone ⊢
    exact ⟨cone.1,weakSign hL _ (T.timelike _) (S.timelike _) (h _) cone.1 cone.2⟩
  · change v ≠ 0 ∧ g _ v v ≤ 0 ∧ g _ _ v < 0 at cone ⊢
    exact ⟨cone.1,cone.2.1,strictSign hL _ (T.timelike _) (S.timelike _) (h _) cone.2.1 cone.2.2⟩

theorem sameEndpoints (hL : HasLorentzSignature g) {T : ContinuousTime g} {o : TimeOrientation g}
    (h : ∀ x, g x (T.vector x) (o.vector x) < 0) (reg : Bool) :
    continuousEndpoints T reg =
      if reg then regularIntrinsicPiecewiseCausalRelation o else intrinsicPiecewiseCausalRelation o := by
  have h' : ∀ x, g x ((asContinuous o).vector x) (T.vector x) < 0 := by
    intro x
    rw [hL.isSymmetric]
    exact h x
  have eq : continuousSegment T reg = continuousSegment (asContinuous o) reg := by
    funext p q
    exact propext ⟨sameSegment hL (S := asContinuous o) h reg,sameSegment hL h' reg⟩
  unfold continuousEndpoints
  rw [eq]
  cases reg <;> rfl

variable [T2Space M]

/-- Compact diamonds make the order closed. Antisymmetry then gives
strong causality. This step does not require any regularity of paths in J. -/
theorem strongOfCausalOrder (hg : IsSmooth g) (o : TimeOrientation g) {J : Set (M × M)}
    (inc : chartChronology o ⊆ J)
    (trans : ∀ ⦃a b c : M⦄, (a,b) ∈ J → (b,c) ∈ J → (a,c) ∈ J)
    (order : CausalOrder J) (diam : CompactDiamonds J) : LocallyNoCausalReturn J := by
  apply strongOfClosedOrder (isClosed_causalRelation_of_compact_diamonds hg o inc trans diam)
    order diam trans
  intro x
  obtain ⟨a,b,ha,hb⟩ := exists_past_future_chords hg o x
  have op := isOpen_chartChronology hg o
  have left : ∀ᶠ y in 𝓝 x, (a,y) ∈ chartChronology o :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (op.mem_nhds (Relation.TransGen.single ha))
  have right : ∀ᶠ y in 𝓝 x, (y,b) ∈ chartChronology o :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (op.mem_nhds (Relation.TransGen.single hb))
  exact ⟨a,b,(left.and right).mono (fun _ h => ⟨inc h.1,inc h.2⟩)⟩

variable [SecondCountableTopology M]

/-- Both piecewise conventions supply the very same endpoint relation
after smoothing. Only compact diamonds and ordinary causality are inputs. -/
theorem intrinsicOfContinuous (hg : IsSmooth g) (hL : HasLorentzSignature g)
    (T : ContinuousTime g) (regular : Bool)
    (order : CausalOrder (continuousEndpoints T regular))
    (diam : CompactDiamonds (continuousEndpoints T regular)) :
    ∃ o : TimeOrientation g, (∀ x, g x (T.vector x) (o.vector x) < 0) ∧
      continuousEndpoints T regular = intrinsicPiecewiseCausalRelation o ∧
      IntrinsicPiecewiseGlobalHyperbolicity o := by
  obtain ⟨o,h⟩ := smoothTime hg hL T
  have eq : continuousEndpoints T regular = chartCausalRelation o := by
    have e := sameEndpoints hL h regular
    cases regular
    · exact e.trans (chartCausalRelation_eq_intrinsicPiecewiseCausalRelation hg hL o).symm
    · rw [e] at diam
      exact e.trans (chartCausalRelation_eq_regularIntrinsicPiecewiseCausalRelation_of_compactDiamonds
        hg hL o diam).symm
  have eq' := eq.trans (chartCausalRelation_eq_intrinsicPiecewiseCausalRelation hg hL o)
  refine ⟨o,h,eq',?_⟩
  unfold IntrinsicPiecewiseGlobalHyperbolicity
  rw [← eq']
  rw [eq] at order diam ⊢
  exact ⟨diam,strongOfCausalOrder hg o (chartChronology_subset_chartCausalRelation o)
    (chartCausalRelation_transitive o) order diam⟩

end AnalysisFormalization.CausalOrientation

end
