module

public import AnalysisFormalization.Counterexamples.Rosen.Kinetic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.ContinuousMap.CompactlySupported

@[expose] public section

/-! # Compact-test transport of the null momentum graph -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.RosenMultiscale.Transport.Fubini

open MeasureTheory Set Filter
open scoped ContDiff BigOperators Topology

abbrev Spatial := Fin 3 → ℝ

def assembleL : (ℝ × Spatial) ≃L[ℝ] Coordinate :=
  Fin.consEquivL ℝ (fun _ : Fin 4 => ℝ)

def assemble (p : ℝ × Spatial) : Coordinate := assembleL p

def baseProductMeasure : Measure (ℝ × Spatial) :=
  (volume.restrict rosenInterval).prod (volume : Measure Spatial)

theorem assemble_eq_cons (p : ℝ × Spatial) : assemble p = Fin.cons p.1 p.2 := rfl

theorem assemble_zero (p : ℝ × Spatial) : assemble p 0 = p.1 := rfl

theorem assemble_succ (p : ℝ × Spatial) (i : Fin 3) :
    assemble p i.succ = p.2 i := rfl

theorem assemble_eq_measurableInverse :
    assemble = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm := by
  funext p
  simp [assemble_eq_cons, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

theorem assemble_measurePreserving_all :
    MeasurePreserving assemble
      ((volume : Measure ℝ).prod (volume : Measure Spatial)) (volume : Measure Coordinate) := by
  rw [assemble_eq_measurableInverse]
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm

theorem assemble_measurePreserving : MeasurePreserving assemble baseProductMeasure coordinateLebesgue := by
  have measurable_slab : MeasurableSet {x : Coordinate | x 0 ∈ rosenInterval} :=
    isOpen_Ioo.measurableSet.preimage (measurable_pi_apply 0)
  have preserves := assemble_measurePreserving_all.restrict_preimage measurable_slab
  have preimage : assemble ⁻¹' {x : Coordinate | x 0 ∈ rosenInterval} =
      rosenInterval ×ˢ (Set.univ : Set Spatial) := by
    ext p
    simp [assemble_zero]
  rw [preimage, ← Measure.restrict_prod_eq_prod_univ] at preserves
  exact preserves

theorem map_assemble_baseProductMeasure :
    Measure.map assemble baseProductMeasure = coordinateLebesgue :=
  assemble_measurePreserving.map_eq

theorem integral_coordinateLebesgue_eq_product (F : Coordinate → ℝ) :
    (∫ x, F x ∂coordinateLebesgue) = ∫ p, F (assemble p) ∂baseProductMeasure := by
  have embedding : MeasurableEmbedding assemble := by
    rw [assemble_eq_measurableInverse]
    exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm.measurableEmbedding
  exact (assemble_measurePreserving.integral_comp embedding F).symm

def tailL : Coordinate →L[ℝ] Spatial :=
  (ContinuousLinearMap.snd ℝ ℝ Spatial).comp assembleL.symm.toContinuousLinearMap

theorem tailL_assemble (p : ℝ × Spatial) : tailL (assemble p) = p.2 := by
  simp [tailL, assemble]

def traceSlice (φ : Coordinate → ℝ) (u : ℝ) (s : Spatial) : ℝ :=
  φ (assemble (u, s))

theorem traceSlice_contDiff (φ : Coordinate → ℝ) (hφ : ContDiff ℝ ∞ φ) (u : ℝ) :
    ContDiff ℝ ∞ (traceSlice φ u) := by
  have slice : ContDiff ℝ ∞ (fun s : Spatial => (u, s)) := contDiff_const.prodMk contDiff_id
  change ContDiff ℝ ∞ (fun s : Spatial => φ (assembleL (u, s)))
  exact hφ.comp (assembleL.contDiff.comp slice)

theorem traceSlice_hasCompactSupport (φ : Coordinate → ℝ)
    (hc : HasCompactSupport φ) (u : ℝ) : HasCompactSupport (traceSlice φ u) := by
  apply HasCompactSupport.intro (hc.image tailL.continuous)
  intro s outside
  change φ (assemble (u, s)) = 0
  apply image_eq_zero_of_notMem_tsupport
  intro supported
  exact outside ⟨assemble (u, s), supported, tailL_assemble (u, s)⟩

theorem traceSlice_fderiv (φ : Coordinate → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (u : ℝ) (s : Spatial) :
    fderiv ℝ (traceSlice φ u) s (Pi.single (0 : Fin 3) 1) =
      fderiv ℝ φ (assemble (u, s)) (coordinateBasis 1) := by
  have const_base : HasFDerivAt (fun _ : Spatial => u) (0 : Spatial →L[ℝ] ℝ) s :=
    hasFDerivAt_const u s
  have assemble_deriv := assembleL.hasFDerivAt.comp s (const_base.prodMk (hasFDerivAt_id s))
  have slice_deriv := ((hφ.differentiable (by simp)).differentiableAt).hasFDerivAt.comp s assemble_deriv
  simp only [Function.comp_def, id_eq] at slice_deriv
  unfold traceSlice assemble
  rw [slice_deriv.fderiv]
  change fderiv ℝ φ (assembleL (u, s)) (assembleL (0, (Pi.single (0 : Fin 3) 1 : Spatial))) =
    fderiv ℝ φ (assembleL (u, s)) (coordinateBasis 1)
  have variation : assembleL (0, (Pi.single (0 : Fin 3) 1 : Spatial)) = coordinateBasis 1 := by
    ext i
    fin_cases i <;> rfl
  rw [variation]

theorem integral_traceSlice_directional_zero (φ : Coordinate → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (u : ℝ) :
    (∫ s : Spatial, fderiv ℝ φ (assemble (u, s)) (coordinateBasis 1)) = 0 := by
  have smooth := traceSlice_contDiff φ hφ u
  have compact := traceSlice_hasCompactSupport φ hc u
  have derivative_continuous : Continuous
      (fun s : Spatial => fderiv ℝ (traceSlice φ u) s (Pi.single (0 : Fin 3) 1)) :=
    (smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have derivative_integrable : Integrable
      (fun s : Spatial => fderiv ℝ (traceSlice φ u) s (Pi.single (0 : Fin 3) 1)) (volume : Measure Spatial) :=
    derivative_continuous.integrable_of_hasCompactSupport (compact.fderiv_apply ℝ (Pi.single (0 : Fin 3) 1))
  have slice_integrable : Integrable (traceSlice φ u) (volume : Measure Spatial) :=
    smooth.continuous.integrable_of_hasCompactSupport compact
  have integration_by_parts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Spatial)) (f := fun _ : Spatial => (1 : ℝ))
    (g := traceSlice φ u) (v := Pi.single (0 : Fin 3) 1)
    (by simp) (by simpa using derivative_integrable) (by simpa using slice_integrable)
    (fun x _ => (differentiable_const (1 : ℝ)).differentiableAt)
    (fun x _ => (smooth.differentiable (by simp)).differentiableAt)
  simp only [one_mul, fderiv_const_apply, zero_apply, zero_mul,
    integral_zero, neg_zero] at integration_by_parts
  simpa only [traceSlice_fderiv φ hφ u] using integration_by_parts

def commonFlux (φ : Coordinate → ℝ) (x : Coordinate) : ℝ :=
  -2 * (Real.cos (x 0))^2 * fderiv ℝ φ x (coordinateBasis 1)

theorem commonFlux_continuous (φ : Coordinate → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    Continuous (commonFlux φ) := by
  have derivative : Continuous (fun x : Coordinate => fderiv ℝ φ x (coordinateBasis 1)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (continuous_const.mul ((Real.continuous_cos.comp (continuous_apply 0)).pow 2)).mul derivative

theorem commonFlux_hasCompactSupport (φ : Coordinate → ℝ) (hc : HasCompactSupport φ) :
    HasCompactSupport (commonFlux φ) :=
  (hc.fderiv_apply ℝ (coordinateBasis 1)).mul_left

theorem commonFlux_integrable_all (φ : Coordinate → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (commonFlux φ) (volume : Measure Coordinate) :=
  (commonFlux_continuous φ hφ).integrable_of_hasCompactSupport (commonFlux_hasCompactSupport φ hc)

theorem commonFlux_integrable (φ : Coordinate → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (commonFlux φ) coordinateLebesgue :=
  (commonFlux_integrable_all φ hφ hc).mono_measure Measure.restrict_le_self

theorem commonFlux_product_integrable (φ : Coordinate → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun p : ℝ × Spatial => commonFlux φ (assemble p)) baseProductMeasure := by
  have smooth : Continuous (fun p : ℝ × Spatial => commonFlux φ (assemble p)) :=
    (commonFlux_continuous φ hφ).comp assembleL.continuous
  have compact : HasCompactSupport (fun p : ℝ × Spatial => commonFlux φ (assemble p)) :=
    (commonFlux_hasCompactSupport φ hc).comp_homeomorph assembleL.toHomeomorph
  have integral : Integrable (fun p : ℝ × Spatial => commonFlux φ (assemble p))
      ((volume : Measure ℝ).prod (volume : Measure Spatial)) := smooth.integrable_of_hasCompactSupport compact
  apply integral.mono_measure
  rw [baseProductMeasure, Measure.restrict_prod_eq_prod_univ]
  exact Measure.restrict_le_self

theorem commonFlux_product_integral_zero (φ : Coordinate → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ p : ℝ × Spatial, commonFlux φ (assemble p) ∂baseProductMeasure) = 0 := by
  rw [baseProductMeasure, integral_prod _ (commonFlux_product_integrable φ hφ hc)]
  apply integral_eq_zero_of_ae
  filter_upwards with u
  simp only [commonFlux, assemble_zero, Pi.zero_apply]
  rw [integral_const_mul, integral_traceSlice_directional_zero φ hφ hc u, mul_zero]

theorem commonFlux_integral_zero (φ : Coordinate → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, commonFlux φ x ∂coordinateLebesgue) = 0 := by
  rw [integral_coordinateLebesgue_eq_product]
  exact commonFlux_product_integral_zero φ hφ hc

theorem pulled_density_eq_commonFlux (a : Coordinate → Coordinate → ℝ)
    (x : Coordinate) (hx : x 0 ∈ rosenInterval) :
    pulledLimitDensity x * canonicalHamilton (pulledRosenField Real.cos (fun _ => 0)) a x du =
      commonFlux (fun y => a y du) x := by
  rw [canonicalHamilton_pulled_cos_du a x hx]
  simp only [pulledLimitDensity, commonFlux, basePartial]
  have nonzero := (rosenInterval_cos_pos (x 0) hx).ne'
  calc
    _ = -2 * (Real.cos (x 0))^2 * (Real.cos (x 0) * (Real.cos (x 0))⁻¹) *
        fderiv ℝ (fun y => a y du) x (coordinateBasis 1) := by ring
    _ = _ := by rw [mul_inv_cancel₀ nonzero, mul_one]

theorem original_density_eq_commonFlux (a : Coordinate → Coordinate → ℝ)
    (x : Coordinate) (hx : x 0 ∈ rosenInterval) :
    originalLimitDensity x * canonicalHamilton (originalRosenField Real.cos (fun _ => 0)) a x du =
      commonFlux (fun y => a y du) x := by
  rw [canonicalHamilton_original_cos_du a x hx]
  simp only [originalLimitDensity, commonFlux, basePartial]
  ring

theorem pulled_density_transport_of_compact_trace (a : Coordinate → Coordinate → ℝ)
    (ha : ContDiff ℝ ∞ (fun x => a x du))
    (hc : HasCompactSupport (fun x => a x du)) :
    Integrable (fun x => pulledLimitDensity x *
      canonicalHamilton (pulledRosenField Real.cos (fun _ => 0)) a x du) coordinateLebesgue ∧
    (∫ x, pulledLimitDensity x *
      canonicalHamilton (pulledRosenField Real.cos (fun _ => 0)) a x du ∂coordinateLebesgue) = 0 := by
  have flux : (fun x => pulledLimitDensity x * canonicalHamilton (pulledRosenField Real.cos (fun _ => 0)) a x du)
      =ᵐ[coordinateLebesgue] commonFlux (fun x => a x du) :=
    coordinateLebesgue_ae_mem.mono (pulled_density_eq_commonFlux a)
  exact ⟨(commonFlux_integrable _ ha hc).congr flux.symm,
    (integral_congr_ae flux).trans (commonFlux_integral_zero _ ha hc)⟩

theorem original_density_transport_of_compact_trace (a : Coordinate → Coordinate → ℝ)
    (ha : ContDiff ℝ ∞ (fun x => a x du))
    (hc : HasCompactSupport (fun x => a x du)) :
    Integrable (fun x => originalLimitDensity x *
      canonicalHamilton (originalRosenField Real.cos (fun _ => 0)) a x du) coordinateLebesgue ∧
    (∫ x, originalLimitDensity x *
      canonicalHamilton (originalRosenField Real.cos (fun _ => 0)) a x du ∂coordinateLebesgue) = 0 := by
  have flux : (fun x => originalLimitDensity x * canonicalHamilton (originalRosenField Real.cos (fun _ => 0)) a x du)
      =ᵐ[coordinateLebesgue] commonFlux (fun x => a x du) :=
    coordinateLebesgue_ae_mem.mono (original_density_eq_commonFlux a)
  exact ⟨(commonFlux_integrable _ ha hc).congr flux.symm,
    (integral_congr_ae flux).trans (commonFlux_integral_zero _ ha hc)⟩

theorem joint_trace_contDiff (b : Coordinate × Coordinate → ℝ) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun x => b (x, du)) :=
  hb.comp (contDiff_id.prodMk contDiff_const)

theorem joint_trace_hasCompactSupport (b : Coordinate × Coordinate → ℝ)
    (hc : HasCompactSupport b) : HasCompactSupport (fun x => b (x, du)) := by
  apply HasCompactSupport.intro (hc.image continuous_fst)
  intro x outside
  apply image_eq_zero_of_notMem_tsupport
  intro supported
  exact outside ⟨(x, du), supported, rfl⟩

theorem pulled_density_transport_of_joint_compact_test
    (b : Coordinate × Coordinate → ℝ) (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) :
    Integrable (fun x => pulledLimitDensity x * canonicalHamilton (pulledRosenField Real.cos (fun _ => 0))
      (fun y ξ => b (y, ξ)) x du) coordinateLebesgue ∧
    (∫ x, pulledLimitDensity x * canonicalHamilton (pulledRosenField Real.cos (fun _ => 0))
      (fun y ξ => b (y, ξ)) x du ∂coordinateLebesgue) = 0 :=
  pulled_density_transport_of_compact_trace (fun y ξ => b (y, ξ))
    (joint_trace_contDiff b hb) (joint_trace_hasCompactSupport b hc)

theorem original_density_transport_of_joint_compact_test
    (b : Coordinate × Coordinate → ℝ) (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) :
    Integrable (fun x => originalLimitDensity x * canonicalHamilton (originalRosenField Real.cos (fun _ => 0))
      (fun y ξ => b (y, ξ)) x du) coordinateLebesgue ∧
    (∫ x, originalLimitDensity x * canonicalHamilton (originalRosenField Real.cos (fun _ => 0))
      (fun y ξ => b (y, ξ)) x du ∂coordinateLebesgue) = 0 :=
  original_density_transport_of_compact_trace (fun y ξ => b (y, ξ))
    (joint_trace_contDiff b hb) (joint_trace_hasCompactSupport b hc)

theorem originalRosen_volume (B ψ : ℝ → ℝ) (x : Coordinate) :
    Real.sqrt |(originalRosenField B ψ x).det| = (B (x 0))^2 := by
  rw [originalRosenField_eq_block, pulledMetricAt_det]
  simp only [one_pow, one_mul]
  rw [screen_product]
  have power : (B (x 0))^4 = ((B (x 0))^2)^2 := by ring
  rw [abs_neg, power, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]

theorem originalLimitDensity_eq_actual_volume (x : Coordinate) :
    originalLimitDensity x = 2 * Real.sqrt |(originalRosenField Real.cos (fun _ => 0) x).det| := by
  rw [originalRosen_volume]
  rfl

theorem pulledLimitDensity_eq_actual_volume (x : Coordinate) (hx : x 0 ∈ rosenInterval) :
    pulledLimitDensity x = 2 * Real.sqrt |(pulledRosenField Real.cos (fun _ => 0) x).det| := by
  change 2 * (Real.cos (x 0))^3 =
    2 * Real.sqrt |(pulledMetricAt (Real.cos (x 0)) (deriv Real.cos (x 0)) (x 1)
      (screenX (Real.cos (x 0)) 0) (screenZ (Real.cos (x 0)) 0)).det|
  rw [pulledRosen_volume _ _ _ _ (rosenInterval_cos_pos (x 0) hx)]

end AnalysisFormalization.RosenMultiscale.Transport.Fubini

namespace AnalysisFormalization.RosenMultiscale.Transport

open Filter MeasureTheory Set
open scoped ContDiff Topology

def rosenPhaseDomain : Set (Coordinate × Coordinate) := {p | p.1 0 ∈ rosenInterval ∧ p.2 ≠ 0}

theorem rosenPhaseDomain_isOpen : IsOpen rosenPhaseDomain :=
  (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_fst)).inter
    (isClosed_singleton.isOpen_compl.preimage continuous_snd)

def rosenPhaseMeasure (pulled : Bool) : Measure rosenPhaseDomain :=
  (rosenKineticMeasure pulled).comap Subtype.val

theorem rosenPhaseMeasure_map (pulled : Bool) :
    (rosenPhaseMeasure pulled).map Subtype.val = rosenKineticMeasure pulled := by
  rw [rosenPhaseMeasure, map_comap_subtype_coe rosenPhaseDomain_isOpen.measurableSet]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [rosenKineticMeasure_ae_nonzero_null pulled] with p hp
  exact ⟨hp.1, hp.2.1⟩

theorem rosenPhaseMeasure_regular (pulled : Bool) : (rosenPhaseMeasure pulled).Regular := by
  let _ : IsFiniteMeasureOnCompacts (rosenKineticMeasure pulled) := ⟨fun K hK => by
    have finite := rosenKineticMeasure_compact_base pulled (hK.image continuous_fst)
    have inside : K ⊆ Prod.fst ⁻¹' (Prod.fst '' K) := fun p hp => ⟨p, hp, rfl⟩
    exact (measure_mono inside).trans_lt finite⟩
  exact Measure.Regular.comap' _ rosenPhaseDomain_isOpen.isOpenEmbedding_subtypeVal

theorem rosenPhaseMeasure_ne_zero (pulled : Bool) : rosenPhaseMeasure pulled ≠ 0 := by
  intro zero_measure
  have map_eq := rosenPhaseMeasure_map pulled
  rw [zero_measure, Measure.map_zero] at map_eq
  exact rosenKineticMeasure_ne_zero pulled map_eq.symm

theorem rosenKineticMeasure_transports_compact_test (pulled : Bool) (b : Coordinate × Coordinate → ℝ)
    (hb : ContDiff ℝ ∞ b) (hcompact : HasCompactSupport b) :
    let H := fun p : Coordinate × Coordinate => canonicalHamilton (rosenLimitMetric pulled)
      (fun x ξ => b (x, ξ)) p.1 p.2
    Integrable H (rosenKineticMeasure pulled) ∧ (∫ p, H p ∂rosenKineticMeasure pulled) = 0 := by
  have pairing := rosenKineticMeasure_transport_pairing pulled (fun x ξ => b (x, ξ))
  cases pulled
  · have flux := Fubini.original_density_transport_of_joint_compact_test b hb hcompact
    exact ⟨pairing.1.mpr flux.1, pairing.2.trans flux.2⟩
  · have flux := Fubini.pulled_density_transport_of_joint_compact_test b hb hcompact
    exact ⟨pairing.1.mpr flux.1, pairing.2.trans flux.2⟩

theorem rosenPhaseMeasure_transports_compact_test (pulled : Bool) (b : Coordinate × Coordinate → ℝ)
    (hb : ContDiffOn ℝ ∞ b rosenPhaseDomain) (hcompact : HasCompactSupport b)
    (hsupport : tsupport b ⊆ rosenPhaseDomain) :
    let H := fun p : rosenPhaseDomain => canonicalHamilton (rosenLimitMetric pulled)
      (fun x ξ => b (x, ξ)) p.1.1 p.1.2
    Integrable H (rosenPhaseMeasure pulled) ∧ (∫ p, H p ∂rosenPhaseMeasure pulled) = 0 := by
  have smooth : ContDiff ℝ ∞ b := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ rosenPhaseDomain
    · exact hb.contDiffAt (rosenPhaseDomain_isOpen.mem_nhds hx)
    · have zero_nearby := notMem_tsupport_iff_eventuallyEq.mp (fun hs => hx (hsupport hs))
      exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Coordinate × Coordinate => (0 : ℝ)) x)
        |>.congr_of_eventuallyEq zero_nearby
  have transport := rosenKineticMeasure_transports_compact_test pulled b smooth hcompact
  rw [← rosenPhaseMeasure_map pulled] at transport
  have coe_measurable : Measurable (Subtype.val : rosenPhaseDomain → Coordinate × Coordinate) :=
    measurable_subtype_coe
  exact ⟨(integrable_map_measure transport.1.aestronglyMeasurable coe_measurable.aemeasurable).mp transport.1,
    (integral_map coe_measurable.aemeasurable transport.1.aestronglyMeasurable).symm.trans transport.2⟩

end AnalysisFormalization.RosenMultiscale.Transport
