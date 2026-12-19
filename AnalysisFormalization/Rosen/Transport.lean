module

public import AnalysisFormalization.Counterexamples.Rosen.TestClass
public import AnalysisFormalization.Geometry.InverseField
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-! # Transport and local moments for weighted null graphs -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.RosenGeneral.Transport

open AnalysisFormalization.RosenMultiscale AnalysisFormalization.RosenMultiscale.Transport
open AnalysisFormalization.RosenMultiscale.Transport.Fubini
open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal NNReal

def baseSlab (I : Set ℝ) : Set Coordinate := {x | x 0 ∈ I}

def slabVolume (I : Set ℝ) : Measure Coordinate := volume.restrict (baseSlab I)

def slabProductVolume (I : Set ℝ) : Measure (ℝ × Spatial) :=
  (volume.restrict I).prod (volume : Measure Spatial)

theorem baseSlab_isOpen {I : Set ℝ} (hI : IsOpen I) : IsOpen (baseSlab I) :=
  hI.preimage (continuous_apply 0)

theorem assemble_measurePreserving_slab (I : Set ℝ) (hI : MeasurableSet I) :
    MeasurePreserving assemble (slabProductVolume I) (slabVolume I) := by
  have measurable_slab : MeasurableSet (baseSlab I) := hI.preimage (measurable_pi_apply 0)
  have preimage : assemble ⁻¹' baseSlab I = I ×ˢ (univ : Set Spatial) := by
    ext p
    simp [baseSlab, assemble_zero]
  have restriction := assemble_measurePreserving_all.restrict_preimage measurable_slab
  rw [preimage, ← Measure.restrict_prod_eq_prod_univ] at restriction
  exact restriction

def weightedFlux (w : ℝ → ℝ) (φ : Coordinate → ℝ) (x : Coordinate) : ℝ :=
  w (x 0) * fderiv ℝ φ x (coordinateBasis 1)

theorem weightedFlux_tsupport_subset (w : ℝ → ℝ) (φ : Coordinate → ℝ) :
    tsupport (weightedFlux w φ) ⊆ tsupport φ := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra outside
  have derivative : fderiv ℝ φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => outside (tsupport_fderiv_subset ℝ h))
  exact hx (by simp [weightedFlux, derivative])

theorem weightedFlux_continuous (I : Set ℝ) (hI : IsOpen I)
    (w : ℝ → ℝ) (hw : ContinuousOn w I) (φ : Coordinate → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hsub : tsupport φ ⊆ baseSlab I) :
    Continuous (weightedFlux w φ) := by
  have derivative : Continuous fun x => fderiv ℝ φ x (coordinateBasis 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ baseSlab I
  · exact ((hw.continuousAt (hI.mem_nhds hx)).comp' (f := fun y : Coordinate => y 0)
      ((continuous_apply 0 : Continuous (fun x : Coordinate => x 0)).continuousAt)).mul
      derivative.continuousAt
  · have outside : x ∉ tsupport (weightedFlux w φ) :=
      fun h => hx (hsub (weightedFlux_tsupport_subset w φ h))
    exact (continuousAt_const : ContinuousAt (fun _ : Coordinate => (0 : ℝ)) x).congr
      (notMem_tsupport_iff_eventuallyEq.mp outside).symm

theorem weighted_directional_integral_zero (I : Set ℝ) (hI : IsOpen I)
    (w : ℝ → ℝ) (hw : ContinuousOn w I) (φ : Coordinate → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ baseSlab I) :
    Integrable (weightedFlux w φ) (slabVolume I) ∧
      (∫ x, weightedFlux w φ x ∂slabVolume I) = 0 := by
  have compact : HasCompactSupport (weightedFlux w φ) :=
    hc.isCompact.of_isClosed_subset isClosed_closure (weightedFlux_tsupport_subset w φ)
  have integrable : Integrable (weightedFlux w φ) (slabVolume I) :=
    ((weightedFlux_continuous I hI w hw φ hφ hsub).integrable_of_hasCompactSupport compact
      (μ := (volume : Measure Coordinate))).mono_measure Measure.restrict_le_self
  have preserving := assemble_measurePreserving_slab I hI.measurableSet
  have embedding : MeasurableEmbedding assemble := by
    rw [assemble_eq_measurableInverse]
    exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm.measurableEmbedding
  have product_integrable : Integrable (fun p : ℝ × Spatial => weightedFlux w φ (assemble p))
      (slabProductVolume I) := (preserving.integrable_comp_emb embedding).mpr integrable
  refine ⟨integrable, (preserving.integral_comp embedding _).symm.trans ?_⟩
  rw [slabProductVolume, integral_prod _ product_integrable]
  apply integral_eq_zero_of_ae
  filter_upwards with u
  change (∫ s : Spatial, weightedFlux w φ (assemble (u, s))) = 0
  simp only [weightedFlux, assemble_zero]
  rw [integral_const_mul, integral_traceSlice_directional_zero φ hφ hc u, mul_zero]

def slabWeight (I : Set ℝ) (w : ℝ → ℝ) (x : Coordinate) : ℝ≥0 := by
  classical
  exact (I.piecewise w (fun _ => 0) (x 0)).toNNReal

theorem slabWeight_measurable (I : Set ℝ) (hI : IsOpen I) (w : ℝ → ℝ)
    (hw : ContinuousOn w I) : Measurable (slabWeight I w) := by
  classical
  exact ((hw.measurable_piecewise continuousOn_const hI.measurableSet).comp
    (measurable_pi_apply 0)).real_toNNReal

theorem slabWeight_coe_of_mem (I : Set ℝ) (w : ℝ → ℝ)
    (hn : ∀ u ∈ I, 0 ≤ w u) (x : Coordinate) (h : x ∈ baseSlab I) :
    (slabWeight I w x : ℝ) = w (x 0) := by
  classical
  change x 0 ∈ I at h
  simp [slabWeight, h, Real.toNNReal_of_nonneg (hn (x 0) h)]

theorem slabVolume_ae_mem (I : Set ℝ) (hI : IsOpen I) :
    ∀ᵐ x ∂slabVolume I, x ∈ baseSlab I :=
  ae_restrict_mem (baseSlab_isOpen hI).measurableSet

def weightedGraphMeasure (I : Set ℝ) (w : ℝ → ℝ) : Measure (Coordinate × Coordinate) :=
  ((slabVolume I).withDensity fun x => (slabWeight I w x : ℝ≥0∞)).map (fun x => (x, du))

private theorem graph_embedding : MeasurableEmbedding (fun x : Coordinate => (x, du)) :=
  MeasurableEmbedding.id.prodMk_right du

theorem weightedGraphMeasure_ae_graph (I : Set ℝ) (hI : IsOpen I) (w : ℝ → ℝ) :
    ∀ᵐ p ∂weightedGraphMeasure I w, p.1 ∈ baseSlab I ∧ p.2 = du := by
  apply graph_embedding.ae_map_iff.mpr
  have base_ae : ∀ᵐ x ∂(slabVolume I).withDensity (fun x => (slabWeight I w x : ℝ≥0∞)),
      x ∈ baseSlab I :=
    (withDensity_absolutelyContinuous (slabVolume I) _).ae_le (slabVolume_ae_mem I hI)
  exact base_ae.mono fun _ hx => ⟨hx, rfl⟩

theorem weightedGraphMeasure_pairing (I : Set ℝ) (hI : IsOpen I) (w : ℝ → ℝ)
    (hw : ContinuousOn w I) (hn : ∀ u ∈ I, 0 ≤ w u) (F : Coordinate × Coordinate → ℝ) :
    (Integrable F (weightedGraphMeasure I w) ↔
      Integrable (fun x => w (x 0) * F (x, du)) (slabVolume I)) ∧
    (∫ p, F p ∂weightedGraphMeasure I w) = ∫ x, w (x 0) * F (x, du) ∂slabVolume I := by
  have measurable_weight := slabWeight_measurable I hI w hw
  have weight_eq : (fun x : Coordinate => (slabWeight I w x : ℝ) • F (x, du)) =ᵐ[slabVolume I]
      fun x => w (x 0) * F (x, du) := by
    filter_upwards [slabVolume_ae_mem I hI] with x hx
    simp only [slabWeight_coe_of_mem I w hn x hx, smul_eq_mul]
  constructor
  · rw [weightedGraphMeasure, graph_embedding.integrable_map_iff,
      integrable_withDensity_iff_integrable_smul measurable_weight]
    exact integrable_congr weight_eq
  · rw [weightedGraphMeasure, graph_embedding.integral_map,
      integral_withDensity_eq_integral_smul measurable_weight]
    exact integral_congr_ae weight_eq

def phaseDomain (I : Set ℝ) : Set (Coordinate × Coordinate) :=
  {p | p.1 ∈ baseSlab I ∧ p.2 ≠ 0}

theorem phaseDomain_isOpen {I : Set ℝ} (hI : IsOpen I) : IsOpen (phaseDomain I) :=
  ((baseSlab_isOpen hI).preimage continuous_fst).inter
    (isClosed_singleton.isOpen_compl.preimage continuous_snd)

def phaseMeasure (I : Set ℝ) (w : ℝ → ℝ) : Measure (phaseDomain I) :=
  (weightedGraphMeasure I w).comap Subtype.val

theorem phaseMeasure_map (I : Set ℝ) (hI : IsOpen I) (w : ℝ → ℝ) :
    (phaseMeasure I w).map Subtype.val = weightedGraphMeasure I w := by
  rw [phaseMeasure, map_comap_subtype_coe (phaseDomain_isOpen hI).measurableSet]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [weightedGraphMeasure_ae_graph I hI w] with p hp
  exact ⟨hp.1, hp.2 ▸ du_ne_zero⟩

theorem phaseMeasure_ae_du (I : Set ℝ) (hI : IsOpen I) (w : ℝ → ℝ) :
    ∀ᵐ p ∂phaseMeasure I w, p.val.2 = du := by
  have embedding := MeasurableEmbedding.subtype_coe (phaseDomain_isOpen hI).measurableSet
  have on_graph : ∀ᵐ p ∂weightedGraphMeasure I w, p.2 = du :=
    (weightedGraphMeasure_ae_graph I hI w).mono fun _ hp => hp.2
  rw [← phaseMeasure_map I hI w] at on_graph
  exact embedding.ae_map_iff.mp on_graph

theorem phaseMeasure_pairing (I : Set ℝ) (hI : IsOpen I) (w : ℝ → ℝ)
    (hw : ContinuousOn w I) (hn : ∀ u ∈ I, 0 ≤ w u) (F : Coordinate × Coordinate → ℝ) :
    (Integrable (fun p : phaseDomain I => F p.val) (phaseMeasure I w) ↔
      Integrable (fun x => w (x 0) * F (x, du)) (slabVolume I)) ∧
    (∫ p : phaseDomain I, F p.val ∂phaseMeasure I w) =
      ∫ x, w (x 0) * F (x, du) ∂slabVolume I := by
  have embedding := MeasurableEmbedding.subtype_coe (phaseDomain_isOpen hI).measurableSet
  have pairing := weightedGraphMeasure_pairing I hI w hw hn F
  rw [← phaseMeasure_map I hI w] at pairing
  exact ⟨embedding.integrable_map_iff.symm.trans pairing.1,
    (embedding.integral_map F).symm.trans pairing.2⟩

theorem trace_tsupport_subset_slab (I : Set ℝ) (b : Coordinate × Coordinate → ℝ)
    (hc : HasCompactSupport b) (hsub : tsupport b ⊆ phaseDomain I) :
    tsupport (fun x => b (x, du)) ⊆ baseSlab I := by
  have support_projection : tsupport (fun x => b (x, du)) ⊆ Prod.fst '' tsupport b := by
    apply closure_minimal _ (hc.image continuous_fst).isClosed
    intro x hx
    exact ⟨(x, du), subset_closure hx, rfl⟩
  intro x hx
  obtain ⟨p, hp, rfl⟩ := support_projection hx
  exact (hsub hp).1

theorem phaseMeasure_ambient_transport (I : Set ℝ) (hI : IsOpen I)
    (w : ℝ → ℝ) (hw : ContinuousOn w I) (hn : ∀ u ∈ I, 0 ≤ w u)
    (g : Coordinate → CoordinateMetric)
    (hHamilton : ∀ (a : Coordinate → Coordinate → ℝ) (x : Coordinate), x ∈ baseSlab I →
      canonicalHamilton g a x du = -basePartial 1 a x du)
    (b : Coordinate × Coordinate → ℝ) (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    (hsub : tsupport b ⊆ phaseDomain I) :
    let H := fun p : phaseDomain I => canonicalHamilton g (fun x ξ => b (x, ξ)) p.val.1 p.val.2
    Integrable H (phaseMeasure I w) ∧ (∫ p, H p ∂phaseMeasure I w) = 0 := by
  let F (p : Coordinate × Coordinate) := canonicalHamilton g (fun x ξ => b (x, ξ)) p.1 p.2
  let φ (x : Coordinate) := b (x, du)
  have flux := weighted_directional_integral_zero I hI w hw φ
    (joint_trace_contDiff b hb) (joint_trace_hasCompactSupport b hc)
    (trace_tsupport_subset_slab I b hc hsub)
  have on_graph : (fun x : Coordinate => w (x 0) * F (x, du)) =ᵐ[slabVolume I]
      fun x => -weightedFlux w φ x := by
    filter_upwards [slabVolume_ae_mem I hI] with x hx
    change w (x 0) * canonicalHamilton g (fun x ξ => b (x, ξ)) x du = _
    rw [hHamilton _ x hx]
    simp [weightedFlux, φ, basePartial]
  have pairing := phaseMeasure_pairing I hI w hw hn F
  refine ⟨pairing.1.mpr (flux.1.neg.congr on_graph.symm), ?_⟩
  change (∫ p : phaseDomain I, F p.val ∂phaseMeasure I w) = 0
  rw [pairing.2, integral_congr_ae on_graph, integral_neg, flux.2, neg_zero]

def HasLocalSmoothRepresentatives {I : Set ℝ} (f : phaseDomain I → ℝ) : Prop :=
  ∀ p : phaseDomain I, ∃ (U : Set (Coordinate × Coordinate))
    (F : Coordinate × Coordinate → ℝ),
    IsOpen U ∧ p.val ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
      ∀ q : phaseDomain I, q.val ∈ U → F q.val = f q

def phaseZeroExtension {I : Set ℝ} (f : phaseDomain I → ℝ) (p : Coordinate × Coordinate) : ℝ := by
  classical
  exact if hp : p ∈ phaseDomain I then f ⟨p, hp⟩ else 0

theorem phaseZeroExtension_tsupport_subset_image {I : Set ℝ} (f : phaseDomain I → ℝ)
    (hc : HasCompactSupport f) :
    tsupport (phaseZeroExtension f) ⊆ Subtype.val '' tsupport f := by
  apply closure_minimal _ (hc.isCompact.image continuous_subtype_val).isClosed
  intro p hp
  by_cases inside : p ∈ phaseDomain I
  · have nonzero : f ⟨p, inside⟩ ≠ 0 := by
      simpa only [Function.mem_support, phaseZeroExtension, dite_eq_left inside] using hp
    exact ⟨⟨p, inside⟩, subset_closure nonzero, rfl⟩
  · exact (hp (by simp [phaseZeroExtension, inside])).elim

theorem phaseZeroExtension_eventuallyEq_representative {I : Set ℝ} (hI : IsOpen I)
    (f : phaseDomain I → ℝ) (p : phaseDomain I)
    (U : Set (Coordinate × Coordinate)) (F : Coordinate × Coordinate → ℝ)
    (hU : IsOpen U) (hpU : p.val ∈ U)
    (hrep : ∀ q : phaseDomain I, q.val ∈ U → F q.val = f q) :
    phaseZeroExtension f =ᶠ[𝓝 p.val] F := by
  filter_upwards [(phaseDomain_isOpen hI).mem_nhds p.property, hU.mem_nhds hpU] with q hq hqU
  rw [phaseZeroExtension, dite_eq_left hq]
  exact (hrep ⟨q, hq⟩ hqU).symm

theorem phaseZeroExtension_properties {I : Set ℝ} (hI : IsOpen I) (f : phaseDomain I → ℝ)
    (hs : HasLocalSmoothRepresentatives f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (phaseZeroExtension f) ∧ HasCompactSupport (phaseZeroExtension f) ∧
      tsupport (phaseZeroExtension f) ⊆ phaseDomain I := by
  have support_image := phaseZeroExtension_tsupport_subset_image f hc
  have inside : tsupport (phaseZeroExtension f) ⊆ phaseDomain I := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := support_image hp
    exact q.property
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,
    (hc.isCompact.image continuous_subtype_val).of_isClosed_subset isClosed_closure support_image,
    inside⟩
  intro p
  by_cases hp : p ∈ phaseDomain I
  · obtain ⟨U, F, open_U, in_U, regular, agrees⟩ := hs ⟨p, hp⟩
    exact (regular.contDiffAt (open_U.mem_nhds in_U)).congr_of_eventuallyEq
      (phaseZeroExtension_eventuallyEq_representative hI f ⟨p, hp⟩ U F open_U in_U agrees)
  · have zero_near := notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (inside h))
    exact (contDiffAt_const : ContDiffAt ℝ ∞
      (fun _ : Coordinate × Coordinate => (0 : ℝ)) p).congr_of_eventuallyEq zero_near

def intrinsicHamilton {I : Set ℝ} (g : Coordinate → CoordinateMetric)
    (f : phaseDomain I → ℝ) (p : phaseDomain I) : ℝ :=
  canonicalHamilton g (fun x ξ => phaseZeroExtension f (x, ξ)) p.val.1 p.val.2

theorem intrinsicHamilton_eq_representative {I : Set ℝ} (hI : IsOpen I)
    (g : Coordinate → CoordinateMetric) (f : phaseDomain I → ℝ) (p : phaseDomain I)
    (U : Set (Coordinate × Coordinate)) (F : Coordinate × Coordinate → ℝ)
    (hU : IsOpen U) (hpU : p.val ∈ U)
    (hrep : ∀ q : phaseDomain I, q.val ∈ U → F q.val = f q) :
    intrinsicHamilton g f p = canonicalHamilton g (fun x ξ => F (x, ξ)) p.val.1 p.val.2 :=
  AnalysisFormalization.RosenMultiscale.Transport.TestClass.canonicalHamilton_congr_germ _ _ _ _
    (phaseZeroExtension_eventuallyEq_representative hI f p U F hU hpU hrep)

theorem phaseMeasure_intrinsic_transport (I : Set ℝ) (hI : IsOpen I)
    (w : ℝ → ℝ) (hw : ContinuousOn w I) (hn : ∀ u ∈ I, 0 ≤ w u)
    (g : Coordinate → CoordinateMetric)
    (hHamilton : ∀ (a : Coordinate → Coordinate → ℝ) (x : Coordinate), x ∈ baseSlab I →
      canonicalHamilton g a x du = -basePartial 1 a x du)
    (f : phaseDomain I → ℝ) (hf : HasLocalSmoothRepresentatives f) (hc : HasCompactSupport f) :
    Integrable (intrinsicHamilton g f) (phaseMeasure I w) ∧
      (∫ p, intrinsicHamilton g f p ∂phaseMeasure I w) = 0 := by
  obtain ⟨smooth, compact, inside⟩ := phaseZeroExtension_properties hI f hf hc
  exact phaseMeasure_ambient_transport I hI w hw hn g hHamilton (phaseZeroExtension f)
    smooth compact inside

theorem weightedGraphMeasure_compact_base (I : Set ℝ) (w : ℝ → ℝ)
    (hw : ContinuousOn w I) (hn : ∀ u ∈ I, 0 ≤ w u)
    {K : Set Coordinate} (hK : IsCompact K) (hKs : K ⊆ baseSlab I) :
    weightedGraphMeasure I w (Prod.fst ⁻¹' K) < ⊤ := by
  let μ := slabVolume I
  let W (x : Coordinate) : ℝ≥0∞ := slabWeight I w x
  have measurable_K := hK.isClosed.measurableSet
  have on_K : ContinuousOn (fun x : Coordinate => w (x 0)) K :=
    hw.comp (continuous_apply 0).continuousOn (fun x hx => hKs hx)
  obtain ⟨C, bound⟩ := hK.bddAbove_image on_K
  have ae_bound : ∀ᵐ x ∂μ.restrict K, W x ≤ ENNReal.ofReal C := by
    filter_upwards [ae_restrict_mem measurable_K] with x hx
    change ((slabWeight I w x : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal C
    rw [← ENNReal.ofReal_coe_nnreal, slabWeight_coe_of_mem I w hn x (hKs hx)]
    exact ENNReal.ofReal_le_ofReal (bound (mem_image_of_mem _ hx))
  have finite_base : μ K < ⊤ :=
    (Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top
  rw [weightedGraphMeasure, Measure.map_apply graph_embedding.measurable
    (measurable_K.preimage measurable_fst)]
  change μ.withDensity W K < ⊤
  rw [withDensity_apply W measurable_K]
  calc
    (∫⁻ x, W x ∂μ.restrict K) ≤ ∫⁻ _x, ENNReal.ofReal C ∂μ.restrict K :=
      lintegral_mono_ae ae_bound
    _ = ENNReal.ofReal C * μ K := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top finite_base

theorem phaseMeasure_compact_base (I : Set ℝ) (hI : IsOpen I) (w : ℝ → ℝ)
    (hw : ContinuousOn w I) (hn : ∀ u ∈ I, 0 ≤ w u)
    {K : Set Coordinate} (hK : IsCompact K) (hKs : K ⊆ baseSlab I) :
    phaseMeasure I w {p : phaseDomain I | p.val.1 ∈ K} < ⊤ := by
  have measurable_base : MeasurableSet (Prod.fst ⁻¹' K : Set (Coordinate × Coordinate)) :=
    hK.isClosed.measurableSet.preimage measurable_fst
  change phaseMeasure I w (Subtype.val ⁻¹' (Prod.fst ⁻¹' K)) < ⊤
  rw [← Measure.map_apply measurable_subtype_coe measurable_base, phaseMeasure_map I hI w]
  exact weightedGraphMeasure_compact_base I w hw hn hK hKs

theorem phaseMeasure_regular (I : Set ℝ) (hI : IsOpen I) (w : ℝ → ℝ)
    (hw : ContinuousOn w I) (hn : ∀ u ∈ I, 0 ≤ w u) : (phaseMeasure I w).Regular := by
  let _ : LocallyCompactSpace (phaseDomain I) := (phaseDomain_isOpen hI).locallyCompactSpace
  let _ : IsFiniteMeasureOnCompacts (phaseMeasure I w) := ⟨fun L hL => by
    let projection (p : phaseDomain I) := p.val.1
    have compact_base : IsCompact (projection '' L) :=
      hL.image (continuous_fst.comp continuous_subtype_val)
    have inside : projection '' L ⊆ baseSlab I := by
      rintro _ ⟨p, _, rfl⟩
      exact p.property.1
    have subset : L ⊆ {p : phaseDomain I | p.val.1 ∈ projection '' L} :=
      fun p hp => mem_image_of_mem _ hp
    exact (measure_mono subset).trans_lt
      (phaseMeasure_compact_base I hI w hw hn compact_base inside)⟩
  infer_instance

theorem phaseMeasure_closed_graph_carrier (I : Set ℝ) (hI : IsOpen I) (w : ℝ → ℝ) :
    IsClosed {p : phaseDomain I | p.val.2 = du} ∧
      phaseMeasure I w ({p : phaseDomain I | p.val.2 = du}ᶜ) = 0 :=
  ⟨isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const,
    phaseMeasure_ae_du I hI w⟩

theorem phaseMeasure_closed_null_carrier (I : Set ℝ) (hI : IsOpen I) (w : ℝ → ℝ)
    (g : Coordinate → CoordinateMetric) (hnull : ∀ x ∈ baseSlab I, P g x du = 0) :
    ∃ K : Set (phaseDomain I), IsClosed K ∧
      phaseMeasure I w Kᶜ = 0 ∧ ∀ p ∈ K, P g p.val.1 p.val.2 = 0 := by
  obtain ⟨closed, carrier⟩ := phaseMeasure_closed_graph_carrier I hI w
  refine ⟨{p | p.val.2 = du}, closed, carrier, fun p hp => ?_⟩
  change p.val.2 = du at hp
  rw [hp]
  exact hnull p.val.1 p.property.1

theorem phaseMeasure_ae_null (I : Set ℝ) (hI : IsOpen I) (w : ℝ → ℝ)
    (g : Coordinate → CoordinateMetric) (hnull : ∀ x ∈ baseSlab I, P g x du = 0) :
    ∀ᵐ p ∂phaseMeasure I w, P g p.val.1 p.val.2 = 0 := by
  filter_upwards [phaseMeasure_ae_du I hI w] with p hp
  simpa only [hp] using hnull p.val.1 p.property.1

theorem phaseMeasure_compact_continuous_fiber_weight (I : Set ℝ) (hI : IsOpen I) (w : ℝ → ℝ)
    (hw : ContinuousOn w I) (hn : ∀ u ∈ I, 0 ≤ w u)
    {K : Set Coordinate} (hK : IsCompact K) (hKs : K ⊆ baseSlab I)
    (F : Coordinate × Coordinate → ℝ) (hF : ContinuousOn (fun x : Coordinate => F (x, du)) K) :
    ∫⁻ p in {p : phaseDomain I | p.val.1 ∈ K},
      ENNReal.ofReal (F p.val) ∂phaseMeasure I w < ⊤ := by
  let Q := {p : phaseDomain I | p.val.1 ∈ K}
  let μ := phaseMeasure I w
  have measurable_Q : MeasurableSet Q :=
    hK.isClosed.measurableSet.preimage (measurable_fst.comp measurable_subtype_coe)
  obtain ⟨C, bound⟩ := hK.bddAbove_image hF
  have ae_bound : ∀ᵐ p ∂μ.restrict Q, ENNReal.ofReal (F p.val) ≤ ENNReal.ofReal C := by
    filter_upwards [ae_restrict_mem measurable_Q, ae_restrict_of_ae (phaseMeasure_ae_du I hI w)]
      with p hp on_graph
    change ENNReal.ofReal (F (p.val.1, p.val.2)) ≤ ENNReal.ofReal C
    rw [on_graph]
    exact ENNReal.ofReal_le_ofReal (bound (mem_image_of_mem _ hp))
  calc
    (∫⁻ p, ENNReal.ofReal (F p.val) ∂μ.restrict Q) ≤ ∫⁻ _p, ENNReal.ofReal C ∂μ.restrict Q :=
      lintegral_mono_ae ae_bound
    _ = ENNReal.ofReal C * μ Q := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (phaseMeasure_compact_base I hI w hw hn hK hKs)

theorem du_euclidean_norm : ‖(WithLp.toLp 2 du : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
  change ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 4))‖ = 1
  rw [PiLp.norm_single, norm_one]

theorem phaseMeasure_compact_euclidean_second_moment (I : Set ℝ) (hI : IsOpen I)
    (w : ℝ → ℝ) (hw : ContinuousOn w I) (hn : ∀ u ∈ I, 0 ≤ w u)
    {K : Set Coordinate} (hK : IsCompact K) (hKs : K ⊆ baseSlab I) :
    (∫⁻ p in {p : phaseDomain I | p.val.1 ∈ K},
      ENNReal.ofReal (‖(WithLp.toLp 2 p.val.2 : EuclideanSpace ℝ (Fin 4))‖ ^ 2)
      ∂phaseMeasure I w) = phaseMeasure I w {p : phaseDomain I | p.val.1 ∈ K} ∧
    phaseMeasure I w {p : phaseDomain I | p.val.1 ∈ K} < ⊤ := by
  let Q := {p : phaseDomain I | p.val.1 ∈ K}
  let μ := phaseMeasure I w
  have unit_length : (fun p : phaseDomain I =>
      ENNReal.ofReal (‖(WithLp.toLp 2 p.val.2 : EuclideanSpace ℝ (Fin 4))‖ ^ 2)) =ᵐ[μ.restrict Q]
      fun _ => (1 : ℝ≥0∞) := by
    filter_upwards [ae_restrict_of_ae (phaseMeasure_ae_du I hI w)] with p hp
    simp [hp, du_euclidean_norm]
  refine ⟨?_, phaseMeasure_compact_base I hI w hw hn hK hKs⟩
  change (∫⁻ p, ENNReal.ofReal (‖(WithLp.toLp 2 p.val.2 : EuclideanSpace ℝ (Fin 4))‖ ^ 2)
    ∂μ.restrict Q) = μ Q
  rw [lintegral_congr_ae unit_length, lintegral_one, Measure.restrict_apply_univ]

open AnalysisFormalization.Geometry.InverseField

def auxiliaryCovectorSquare (r : Coordinate → CoordinateMetric)
    (p : Coordinate × Coordinate) : ℝ :=
  dotProduct p.2 (Matrix.mulVec (matrixInverse (r p.1)) p.2)

theorem auxiliaryCovectorSquare_du (r : Coordinate → CoordinateMetric) (x : Coordinate) :
    auxiliaryCovectorSquare r (x, du) = matrixInverse (r x) 0 0 := by
  simp [auxiliaryCovectorSquare, dotProduct, Matrix.mulVec, du, coordinateBasis, Fin.sum_univ_succ]

theorem auxiliaryCovectorSquare_du_continuousOn {K : Set Coordinate}
    (r : Coordinate → CoordinateMetric) (hr : ContinuousOn r K)
    (hpos : ∀ x ∈ K, Matrix.PosDef (r x)) :
    ContinuousOn (fun x : Coordinate => auxiliaryCovectorSquare r (x, du)) K := by
  simp only [auxiliaryCovectorSquare_du]
  have evaluation : Continuous fun M : CoordinateMetric => M 0 0 :=
    (continuous_apply 0).comp (continuous_apply 0)
  exact evaluation.comp_continuousOn
    (continuousOn_matrixInverse r K hr (fun x hx => (hpos x hx).det_pos.ne'))

theorem phaseMeasure_compact_auxiliary_second_moment (I : Set ℝ) (hI : IsOpen I)
    (w : ℝ → ℝ) (hw : ContinuousOn w I) (hn : ∀ u ∈ I, 0 ≤ w u)
    {K : Set Coordinate} (hK : IsCompact K) (hKs : K ⊆ baseSlab I)
    (r : Coordinate → CoordinateMetric) (hr : ContinuousOn r (baseSlab I))
    (hpos : ∀ x ∈ baseSlab I, Matrix.PosDef (r x)) :
    ∫⁻ p in {p : phaseDomain I | p.val.1 ∈ K},
      ENNReal.ofReal (auxiliaryCovectorSquare r p.val) ∂phaseMeasure I w < ⊤ :=
  phaseMeasure_compact_continuous_fiber_weight I hI w hw hn hK hKs (auxiliaryCovectorSquare r)
    (auxiliaryCovectorSquare_du_continuousOn r (hr.mono hKs) (fun x hx => hpos x (hKs hx)))

theorem phaseMeasure_eq_zero_of_weight_zero (I : Set ℝ) (w : ℝ → ℝ)
    (hz : ∀ u ∈ I, w u = 0) : phaseMeasure I w = 0 := by
  classical
  have weight_zero : slabWeight I w = 0 := by
    funext x
    by_cases hx : x 0 ∈ I
    · simp [slabWeight, hx, hz _ hx]
    · simp [slabWeight, hx]
  simp [phaseMeasure, weightedGraphMeasure, weight_zero]

theorem phaseAuxiliaryCovectorSquare_pos {I : Set ℝ}
    (r : Coordinate → CoordinateMetric)
    (hpos : ∀ x ∈ baseSlab I, Matrix.PosDef (r x)) (p : phaseDomain I) :
    0 < auxiliaryCovectorSquare r p.val := by
  simpa only [auxiliaryCovectorSquare, matrixInverse, star_trivial] using
    (hpos p.val.1 p.property.1).inv.dotProduct_mulVec_pos p.property.2

theorem phaseMeasure_compact_auxiliary_second_moment_integrable (I : Set ℝ) (hI : IsOpen I)
    (w : ℝ → ℝ) (hw : ContinuousOn w I) (hn : ∀ u ∈ I, 0 ≤ w u)
    {K : Set Coordinate} (hK : IsCompact K) (hKs : K ⊆ baseSlab I)
    (r : Coordinate → CoordinateMetric) (hr : ContinuousOn r (baseSlab I))
    (hpos : ∀ x ∈ baseSlab I, Matrix.PosDef (r x)) :
    IntegrableOn (fun p : phaseDomain I => auxiliaryCovectorSquare r p.val)
      {p : phaseDomain I | p.val.1 ∈ K} (phaseMeasure I w) := by
  classical
  let Q := {p : phaseDomain I | p.val.1 ∈ K}
  let μ := (phaseMeasure I w).restrict Q
  let trace (x : Coordinate) := auxiliaryCovectorSquare r (x, du)
  let extension := K.piecewise trace (fun _ => 0)
  have projection : Measurable (fun p : phaseDomain I => p.val.1) :=
    measurable_fst.comp measurable_subtype_coe
  have measurable_Q : MeasurableSet Q := hK.isClosed.measurableSet.preimage projection
  have continuous_trace : ContinuousOn trace K :=
    auxiliaryCovectorSquare_du_continuousOn r (hr.mono hKs) (fun x hx => hpos x (hKs hx))
  have measurable_extension : Measurable extension :=
    continuous_trace.measurable_piecewise continuousOn_const hK.isClosed.measurableSet
  have trace_eq : (fun p : phaseDomain I => auxiliaryCovectorSquare r p.val) =ᵐ[μ]
      (fun p => extension p.val.1) := by
    filter_upwards [ae_restrict_mem measurable_Q, ae_restrict_of_ae (phaseMeasure_ae_du I hI w)]
      with p hp on_graph
    change p.val.1 ∈ K at hp
    change auxiliaryCovectorSquare r (p.val.1, p.val.2) = extension p.val.1
    rw [on_graph]
    simp [extension, trace, hp]
  have measurable_square : AEStronglyMeasurable (fun p : phaseDomain I => auxiliaryCovectorSquare r p.val) μ :=
    (measurable_extension.comp projection).aestronglyMeasurable.congr trace_eq.symm
  have nonnegative : 0 ≤ᵐ[μ] (fun p : phaseDomain I => auxiliaryCovectorSquare r p.val) :=
    Eventually.of_forall fun p => (phaseAuxiliaryCovectorSquare_pos r hpos p).le
  exact (lintegral_ofReal_ne_top_iff_integrable measurable_square nonnegative).mp
    (phaseMeasure_compact_auxiliary_second_moment I hI w hw hn hK hKs r hr hpos).ne

end AnalysisFormalization.RosenGeneral.Transport
