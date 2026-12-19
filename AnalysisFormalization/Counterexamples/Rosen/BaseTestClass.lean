module

public import AnalysisFormalization.Counterexamples.Rosen.Example

@[expose] public section

/-! # The Einstein moment for intrinsic compact tensor tests -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.RosenMultiscale.Transport.BaseTestClass

open Filter MeasureTheory Set AnalysisFormalization.RicciSymbol
open scoped ContDiff Topology

def rosenBaseDomain : Set Coordinate := {x | x 0 ∈ rosenInterval}

theorem rosenBaseDomain_isOpen : IsOpen rosenBaseDomain :=
  isOpen_Ioo.preimage (continuous_apply 0)

def rosenBaseLebesgue : Measure rosenBaseDomain := coordinateLebesgue.comap Subtype.val

theorem rosenBaseLebesgue_map : rosenBaseLebesgue.map Subtype.val = coordinateLebesgue := by
  rw [rosenBaseLebesgue, map_comap_subtype_coe rosenBaseDomain_isOpen.measurableSet]
  exact Measure.restrict_eq_self_of_ae_mem coordinateLebesgue_ae_mem

def HasLocalSmoothBaseRepresentatives (f : rosenBaseDomain → ℝ) : Prop :=
  ∀ p : rosenBaseDomain, ∃ (U : Set Coordinate) (F : Coordinate → ℝ),
    IsOpen U ∧ (p : Coordinate) ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
      ∀ q : rosenBaseDomain, (q : Coordinate) ∈ U → F q.val = f q

def baseZeroExtension (f : rosenBaseDomain → ℝ) (p : Coordinate) : ℝ := by
  classical
  exact if hp : p ∈ rosenBaseDomain then f ⟨p, hp⟩ else 0

theorem baseZeroExtension_on_subtype (f : rosenBaseDomain → ℝ) (p : rosenBaseDomain) :
    baseZeroExtension f p.val = f p := by
  simp [baseZeroExtension, p.property]

theorem baseZeroExtension_off_domain (f : rosenBaseDomain → ℝ)
    {p : Coordinate} (hp : p ∉ rosenBaseDomain) :
    baseZeroExtension f p = 0 := by
  simp [baseZeroExtension, hp]

theorem baseZeroExtension_support_subset (f : rosenBaseDomain → ℝ) :
    Function.support (baseZeroExtension f) ⊆ Subtype.val '' tsupport f := by
  intro p hp
  by_cases belongs : p ∈ rosenBaseDomain
  · refine ⟨⟨p, belongs⟩, subset_closure ?_, rfl⟩
    change f ⟨p, belongs⟩ ≠ 0
    exact (baseZeroExtension_on_subtype f ⟨p, belongs⟩) ▸ hp
  · exact False.elim (hp (baseZeroExtension_off_domain f belongs))

theorem compact_image_tsupport (f : rosenBaseDomain → ℝ) (hc : HasCompactSupport f) :
    IsCompact (Subtype.val '' tsupport f : Set Coordinate) :=
  hc.isCompact.image continuous_subtype_val

theorem baseZeroExtension_tsupport_subset_image (f : rosenBaseDomain → ℝ)
    (hc : HasCompactSupport f) :
    tsupport (baseZeroExtension f) ⊆ Subtype.val '' tsupport f :=
  closure_minimal (baseZeroExtension_support_subset f) (compact_image_tsupport f hc).isClosed

theorem baseZeroExtension_tsupport_subset_domain (f : rosenBaseDomain → ℝ)
    (hc : HasCompactSupport f) : tsupport (baseZeroExtension f) ⊆ rosenBaseDomain := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := baseZeroExtension_tsupport_subset_image f hc hp
  exact q.property

theorem baseZeroExtension_hasCompactSupport (f : rosenBaseDomain → ℝ)
    (hc : HasCompactSupport f) : HasCompactSupport (baseZeroExtension f) :=
  (compact_image_tsupport f hc).of_isClosed_subset isClosed_closure
    (baseZeroExtension_tsupport_subset_image f hc)

theorem baseZeroExtension_eventuallyEq_representative
    (f : rosenBaseDomain → ℝ) (p : rosenBaseDomain)
    (U : Set Coordinate) (F : Coordinate → ℝ)
    (hU : IsOpen U) (hpU : p.val ∈ U)
    (hrep : ∀ q : rosenBaseDomain, q.val ∈ U → F q.val = f q) :
    baseZeroExtension f =ᶠ[𝓝 p.val] F := by
  filter_upwards [rosenBaseDomain_isOpen.mem_nhds p.property, hU.mem_nhds hpU] with q hq hqU
  exact (baseZeroExtension_on_subtype f ⟨q, hq⟩).trans (hrep ⟨q, hq⟩ hqU).symm

theorem baseZeroExtension_contDiff (f : rosenBaseDomain → ℝ)
    (hs : HasLocalSmoothBaseRepresentatives f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (baseZeroExtension f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases belongs : p ∈ rosenBaseDomain
  · obtain ⟨U, F, hU, hpU, smooth, hrep⟩ := hs ⟨p, belongs⟩
    exact (smooth.contDiffAt (hU.mem_nhds hpU)).congr_of_eventuallyEq
      (baseZeroExtension_eventuallyEq_representative f ⟨p, belongs⟩ U F hU hpU hrep)
  · have zero_nearby := notMem_tsupport_iff_eventuallyEq.mp
      (fun h => belongs (baseZeroExtension_tsupport_subset_domain f hc h))
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Coordinate => (0 : ℝ)) p)
      |>.congr_of_eventuallyEq zero_nearby

theorem hasLocalSmoothRepresentatives_iff_zeroExtension_contDiff
    (f : rosenBaseDomain → ℝ) (hc : HasCompactSupport f) :
    HasLocalSmoothBaseRepresentatives f ↔ ContDiff ℝ ∞ (baseZeroExtension f) := by
  refine ⟨fun hs => baseZeroExtension_contDiff f hs hc, ?_⟩
  intro smooth p
  exact ⟨Set.univ, baseZeroExtension f, isOpen_univ, mem_univ _, smooth.contDiffOn,
    fun q _ => baseZeroExtension_on_subtype f q⟩

theorem exists_ambient_zero_extension (f : rosenBaseDomain → ℝ)
    (hs : HasLocalSmoothBaseRepresentatives f) (hc : HasCompactSupport f) :
    ∃ b : Coordinate → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      tsupport b ⊆ rosenBaseDomain ∧
      (∀ p : rosenBaseDomain, b p.val = f p) ∧
      (∀ p ∉ rosenBaseDomain, b p = 0) :=
  ⟨baseZeroExtension f, baseZeroExtension_contDiff f hs hc,
    baseZeroExtension_hasCompactSupport f hc, baseZeroExtension_tsupport_subset_domain f hc,
    baseZeroExtension_on_subtype f, fun _ hp => baseZeroExtension_off_domain f hp⟩

theorem baseZeroExtension_fderiv_eq_representative
    (f : rosenBaseDomain → ℝ) (p : rosenBaseDomain)
    (U : Set Coordinate) (F : Coordinate → ℝ)
    (hU : IsOpen U) (hpU : p.val ∈ U)
    (hrep : ∀ q : rosenBaseDomain, q.val ∈ U → F q.val = f q) :
    fderiv ℝ (baseZeroExtension f) p.val = fderiv ℝ F p.val :=
  (baseZeroExtension_eventuallyEq_representative f p U F hU hpU hrep).fderiv_eq

def tensorZeroExtension (S : rosenBaseDomain → CoordinateMetric) : Coordinate → CoordinateMetric :=
  fun x i j => baseZeroExtension (fun p => S p i j) x

theorem tensor_component_hasCompactSupport (S : rosenBaseDomain → CoordinateMetric)
    (hS : HasCompactSupport S) (i j : Index) : HasCompactSupport (fun p => S p i j) :=
  hS.comp_left (g := fun m : CoordinateMetric => m i j) rfl

theorem tensorZeroExtension_on_subtype (S : rosenBaseDomain → CoordinateMetric)
    (p : rosenBaseDomain) : tensorZeroExtension S p.val = S p := by
  ext i j
  exact baseZeroExtension_on_subtype (fun p => S p i j) p

theorem tensorZeroExtension_component_properties (S : rosenBaseDomain → CoordinateMetric)
    (hs : ∀ i j : Index, HasLocalSmoothBaseRepresentatives (fun p => S p i j))
    (hc : HasCompactSupport S) (i j : Index) :
    ContDiff ℝ ∞ (fun x => tensorZeroExtension S x i j) ∧
      HasCompactSupport (fun x => tensorZeroExtension S x i j) ∧
      tsupport (fun x => tensorZeroExtension S x i j) ⊆ rosenBaseDomain := by
  have compact := tensor_component_hasCompactSupport S hc i j
  exact ⟨baseZeroExtension_contDiff _ (hs i j) compact,
    baseZeroExtension_hasCompactSupport _ compact, baseZeroExtension_tsupport_subset_domain _ compact⟩

def phaseBase (p : rosenPhaseDomain) : rosenBaseDomain := ⟨p.val.1, p.property.1⟩

theorem intrinsic_tensor_einstein_moment (pulled : Bool)
    (S : rosenBaseDomain → CoordinateMetric)
    (hs : ∀ i j : Index, HasLocalSmoothBaseRepresentatives (fun p => S p i j))
    (hc : HasCompactSupport S) :
    let l := fun p : rosenPhaseDomain =>
      ∑ k : Index × Index, S (phaseBase p) k.1 k.2 * p.val.2 k.1 * p.val.2 k.2
    let r := fun x : rosenBaseDomain =>
      ∑ k : Index × Index, S x k.1 k.2 * rosenLimitEinstein pulled x.val k.1 k.2 *
        Real.sqrt |(rosenLimitMetric pulled x.val).det|
    Integrable l (rosenPhaseMeasure pulled) ∧ Integrable r rosenBaseLebesgue ∧
      (∫ p, l p ∂rosenPhaseMeasure pulled) = ∫ x, r x ∂rosenBaseLebesgue := by
  let L₀ (p : rosenPhaseDomain) :=
    ∑ k : Index × Index, tensorZeroExtension S p.val.1 k.1 k.2 * p.val.2 k.1 * p.val.2 k.2
  let L (p : rosenPhaseDomain) :=
    ∑ k : Index × Index, S (phaseBase p) k.1 k.2 * p.val.2 k.1 * p.val.2 k.2
  let R₀ (x : Coordinate) :=
    ∑ k : Index × Index, tensorZeroExtension S x k.1 k.2 * rosenLimitEinstein pulled x k.1 k.2 *
      Real.sqrt |(rosenLimitMetric pulled x).det|
  let R (x : rosenBaseDomain) :=
    ∑ k : Index × Index, S x k.1 k.2 * rosenLimitEinstein pulled x.val k.1 k.2 *
      Real.sqrt |(rosenLimitMetric pulled x.val).det|
  have ambient := rosenPhaseMeasure_einstein_moment pulled (tensorZeroExtension S) (fun i j => by
    obtain ⟨smooth, compact, _⟩ := tensorZeroExtension_component_properties S hs hc i j
    exact ⟨smooth.continuous, compact⟩)
  change Integrable L₀ (rosenPhaseMeasure pulled) ∧ Integrable R₀ coordinateLebesgue ∧
    (∫ p, L₀ p ∂rosenPhaseMeasure pulled) = ∫ x, R₀ x ∂coordinateLebesgue at ambient
  have phase_eq : L₀ = L := by
    funext p
    dsimp only [L₀, L]
    rw [show tensorZeroExtension S p.val.1 = S (phaseBase p) from
      tensorZeroExtension_on_subtype S (phaseBase p)]
  have base_eq : (fun x : rosenBaseDomain => R₀ x.val) = R := by
    funext x
    dsimp only [R₀, R]
    rw [tensorZeroExtension_on_subtype]
  have measurable_coe : Measurable (Subtype.val : rosenBaseDomain → Coordinate) := measurable_subtype_coe
  have integral_map_R : Integrable R₀ (rosenBaseLebesgue.map Subtype.val) := by
    rw [rosenBaseLebesgue_map]
    exact ambient.2.1
  have integral_R : Integrable (fun x : rosenBaseDomain => R₀ x.val) rosenBaseLebesgue :=
    (integrable_map_measure integral_map_R.aestronglyMeasurable measurable_coe.aemeasurable).mp integral_map_R
  have moment_R : (∫ x : rosenBaseDomain, R₀ x.val ∂rosenBaseLebesgue) = ∫ x, R₀ x ∂coordinateLebesgue := by
    have physical := integral_map measurable_coe.aemeasurable integral_map_R.aestronglyMeasurable
    rw [rosenBaseLebesgue_map] at physical
    exact physical.symm
  rw [base_eq] at integral_R moment_R
  rw [phase_eq] at ambient
  exact ⟨ambient.1, integral_R, ambient.2.2.trans moment_R.symm⟩

end AnalysisFormalization.RosenMultiscale.Transport.BaseTestClass
