module

public import AnalysisFormalization.Counterexamples.Rosen.Transport

@[expose] public section

/-! # Intrinsic compact smooth tests on the open phase domain -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.RosenMultiscale.Transport.TestClass

open Filter MeasureTheory Set
open scoped ContDiff Topology

def HasLocalSmoothRepresentatives (f : rosenPhaseDomain → ℝ) : Prop :=
  ∀ p : rosenPhaseDomain, ∃ (U : Set (Coordinate × Coordinate))
    (F : Coordinate × Coordinate → ℝ),
    IsOpen U ∧ (p : Coordinate × Coordinate) ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
      ∀ q : rosenPhaseDomain, (q : Coordinate × Coordinate) ∈ U → F q.val = f q

def phaseZeroExtension (f : rosenPhaseDomain → ℝ) (p : Coordinate × Coordinate) : ℝ := by
  classical
  exact if hp : p ∈ rosenPhaseDomain then f ⟨p, hp⟩ else 0

theorem phaseZeroExtension_on_subtype (f : rosenPhaseDomain → ℝ) (p : rosenPhaseDomain) :
    phaseZeroExtension f p.val = f p := by
  simp [phaseZeroExtension, p.property]

theorem phaseZeroExtension_off_domain (f : rosenPhaseDomain → ℝ)
    {p : Coordinate × Coordinate} (hp : p ∉ rosenPhaseDomain) :
    phaseZeroExtension f p = 0 := by
  simp [phaseZeroExtension, hp]

theorem phaseZeroExtension_support_subset (f : rosenPhaseDomain → ℝ) :
    Function.support (phaseZeroExtension f) ⊆ Subtype.val '' tsupport f := by
  intro p hp
  by_cases belongs : p ∈ rosenPhaseDomain
  · refine ⟨⟨p, belongs⟩, subset_closure ?_, rfl⟩
    change f ⟨p, belongs⟩ ≠ 0
    exact (phaseZeroExtension_on_subtype f ⟨p, belongs⟩) ▸ hp
  · exact False.elim (hp (phaseZeroExtension_off_domain f belongs))

theorem compact_image_tsupport (f : rosenPhaseDomain → ℝ) (hc : HasCompactSupport f) :
    IsCompact (Subtype.val '' tsupport f : Set (Coordinate × Coordinate)) :=
  hc.isCompact.image continuous_subtype_val

theorem phaseZeroExtension_tsupport_subset_image (f : rosenPhaseDomain → ℝ)
    (hc : HasCompactSupport f) :
    tsupport (phaseZeroExtension f) ⊆ Subtype.val '' tsupport f :=
  closure_minimal (phaseZeroExtension_support_subset f) (compact_image_tsupport f hc).isClosed

theorem phaseZeroExtension_tsupport_subset_domain (f : rosenPhaseDomain → ℝ)
    (hc : HasCompactSupport f) : tsupport (phaseZeroExtension f) ⊆ rosenPhaseDomain := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := phaseZeroExtension_tsupport_subset_image f hc hp
  exact q.property

theorem phaseZeroExtension_hasCompactSupport (f : rosenPhaseDomain → ℝ)
    (hc : HasCompactSupport f) : HasCompactSupport (phaseZeroExtension f) :=
  (compact_image_tsupport f hc).of_isClosed_subset isClosed_closure
    (phaseZeroExtension_tsupport_subset_image f hc)

theorem phaseZeroExtension_eventuallyEq_representative
    (f : rosenPhaseDomain → ℝ) (p : rosenPhaseDomain)
    (U : Set (Coordinate × Coordinate)) (F : Coordinate × Coordinate → ℝ)
    (hU : IsOpen U) (hpU : p.val ∈ U)
    (hrep : ∀ q : rosenPhaseDomain, q.val ∈ U → F q.val = f q) :
    phaseZeroExtension f =ᶠ[𝓝 p.val] F := by
  filter_upwards [rosenPhaseDomain_isOpen.mem_nhds p.property, hU.mem_nhds hpU] with q hq hqU
  exact (phaseZeroExtension_on_subtype f ⟨q, hq⟩).trans (hrep ⟨q, hq⟩ hqU).symm

theorem phaseZeroExtension_contDiff (f : rosenPhaseDomain → ℝ)
    (hs : HasLocalSmoothRepresentatives f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (phaseZeroExtension f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases belongs : p ∈ rosenPhaseDomain
  · obtain ⟨U, F, hU, hpU, smooth, hrep⟩ := hs ⟨p, belongs⟩
    exact (smooth.contDiffAt (hU.mem_nhds hpU)).congr_of_eventuallyEq
      (phaseZeroExtension_eventuallyEq_representative f ⟨p, belongs⟩ U F hU hpU hrep)
  · have zero_nearby := notMem_tsupport_iff_eventuallyEq.mp
      (fun h => belongs (phaseZeroExtension_tsupport_subset_domain f hc h))
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Coordinate × Coordinate => (0 : ℝ)) p)
      |>.congr_of_eventuallyEq zero_nearby

theorem hasLocalSmoothRepresentatives_iff_zeroExtension_contDiff
    (f : rosenPhaseDomain → ℝ) (hc : HasCompactSupport f) :
    HasLocalSmoothRepresentatives f ↔ ContDiff ℝ ∞ (phaseZeroExtension f) := by
  refine ⟨fun hs => phaseZeroExtension_contDiff f hs hc, ?_⟩
  intro hext p
  exact ⟨Set.univ, phaseZeroExtension f, isOpen_univ, mem_univ _, hext.contDiffOn,
    fun q _ => phaseZeroExtension_on_subtype f q⟩

theorem exists_ambient_zero_extension (f : rosenPhaseDomain → ℝ)
    (hs : HasLocalSmoothRepresentatives f) (hc : HasCompactSupport f) :
    ∃ b : Coordinate × Coordinate → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      tsupport b ⊆ rosenPhaseDomain ∧
      (∀ p : rosenPhaseDomain, b p.val = f p) ∧
      (∀ p ∉ rosenPhaseDomain, b p = 0) :=
  ⟨phaseZeroExtension f, phaseZeroExtension_contDiff f hs hc,
    phaseZeroExtension_hasCompactSupport f hc, phaseZeroExtension_tsupport_subset_domain f hc,
    phaseZeroExtension_on_subtype f, fun _ hp => phaseZeroExtension_off_domain f hp⟩

theorem phaseZeroExtension_fderiv_eq_representative
    (f : rosenPhaseDomain → ℝ) (p : rosenPhaseDomain)
    (U : Set (Coordinate × Coordinate)) (F : Coordinate × Coordinate → ℝ)
    (hU : IsOpen U) (hpU : p.val ∈ U)
    (hrep : ∀ q : rosenPhaseDomain, q.val ∈ U → F q.val = f q) :
    fderiv ℝ (phaseZeroExtension f) p.val = fderiv ℝ F p.val :=
  (phaseZeroExtension_eventuallyEq_representative f p U F hU hpU hrep).fderiv_eq

theorem canonicalHamilton_congr_germ (g : Coordinate → CoordinateMetric)
    (A B : Coordinate × Coordinate → ℝ) (p : Coordinate × Coordinate)
    (h : A =ᶠ[𝓝 p] B) :
    canonicalHamilton g (fun x ξ => A (x, ξ)) p.1 p.2 =
      canonicalHamilton g (fun x ξ => B (x, ξ)) p.1 p.2 := by
  have base_map : Continuous (fun x : Coordinate => (x, p.2)) :=
    continuous_id.prodMk continuous_const
  have momentum_map : Continuous (fun ξ : Coordinate => (p.1, ξ)) :=
    continuous_const.prodMk continuous_id
  have base_germ : (fun x : Coordinate => A (x, p.2)) =ᶠ[𝓝 p.1] (fun x => B (x, p.2)) :=
    h.comp_tendsto base_map.continuousAt.tendsto
  have momentum_germ : (fun ξ : Coordinate => A (p.1, ξ)) =ᶠ[𝓝 p.2] (fun ξ => B (p.1, ξ)) :=
    h.comp_tendsto momentum_map.continuousAt.tendsto
  simp only [canonicalHamilton, basePartial, momentumPartial, base_germ.fderiv_eq, momentum_germ.fderiv_eq]

def intrinsicHamilton (pulled : Bool) (f : rosenPhaseDomain → ℝ) (p : rosenPhaseDomain) : ℝ :=
  canonicalHamilton (rosenLimitMetric pulled)
    (fun x ξ => phaseZeroExtension f (x, ξ)) p.val.1 p.val.2

theorem intrinsicHamilton_eq_representative
    (pulled : Bool) (f : rosenPhaseDomain → ℝ) (p : rosenPhaseDomain)
    (U : Set (Coordinate × Coordinate)) (F : Coordinate × Coordinate → ℝ)
    (hU : IsOpen U) (hpU : p.val ∈ U)
    (hrep : ∀ q : rosenPhaseDomain, q.val ∈ U → F q.val = f q) :
    intrinsicHamilton pulled f p = canonicalHamilton (rosenLimitMetric pulled)
      (fun x ξ => F (x, ξ)) p.val.1 p.val.2 :=
  canonicalHamilton_congr_germ _ _ _ _
    (phaseZeroExtension_eventuallyEq_representative f p U F hU hpU hrep)

theorem intrinsic_compact_test_transport (pulled : Bool) (f : rosenPhaseDomain → ℝ)
    (hs : HasLocalSmoothRepresentatives f) (hc : HasCompactSupport f) :
    Integrable (intrinsicHamilton pulled f) (rosenPhaseMeasure pulled) ∧
      (∫ p, intrinsicHamilton pulled f p ∂rosenPhaseMeasure pulled) = 0 :=
  rosenPhaseMeasure_transports_compact_test pulled (phaseZeroExtension f)
    (phaseZeroExtension_contDiff f hs hc).contDiffOn
    (phaseZeroExtension_hasCompactSupport f hc)
    (phaseZeroExtension_tsupport_subset_domain f hc)

end AnalysisFormalization.RosenMultiscale.Transport.TestClass
