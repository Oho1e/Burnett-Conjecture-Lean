module

public import AnalysisFormalization.Rosen.Admissible
public import AnalysisFormalization.Rosen.Einstein
public import AnalysisFormalization.Rosen.WeakLimit

@[expose] public section

/-! # An explicit phase measure for the two-polarization plane wave -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.RosenPlaneWave

open MeasureTheory Set Filter Matrix AnalysisFormalization.RicciSymbol AnalysisFormalization.RosenScreen
open AnalysisFormalization.Geometry.ConnectionDifference AnalysisFormalization.Geometry.BackgroundConnection
open AnalysisFormalization.Geometry.CurvatureDifference AnalysisFormalization.Geometry.CovariantTensorNorm
open AnalysisFormalization.Geometry.AuxiliaryConnection
open AnalysisFormalization.RosenMultiscale AnalysisFormalization.RosenMultiscale.Transport
open AnalysisFormalization.RosenGeneralLSC AnalysisFormalization.RosenGeneral.Transport AdmissibleLocal
open scoped BigOperators ContDiff Topology ENNReal Matrix.Norms.Elementwise

structure ScreenPhysicalSequence (I : Set ℝ) (γn : ℕ → ℝ → Screen) (γ : ℝ → Screen)
    (r : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace) : Prop where
  limit_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun u => γ u i j) I
  sequence_smooth : ∀ n i j, ContDiffOn ℝ ∞ (fun u => γn n u i j) I
  limit_positive : ∀ u ∈ I, (γ u).PosDef
  sequence_positive : ∀ n u, u ∈ I → (γn n u).PosDef
  auxiliary_regular : ∀ i j, ContDiffOn ℝ 1 (fun x => metricComponents r x i j) (screenSlab I)
  auxiliary_positive : ∀ x ∈ screenSlab I, Matrix.PosDef (metricComponents r x)
  convergence : ∀ K : Set CoordinateSpace, IsCompact K → K ⊆ screenSlab I →
    TendstoUniformlyOn (fun n x => norm2 (metricComponents r x)
      (metricComponents (screenBilinear (γn n)) x - metricComponents (screenBilinear γ) x))
      (fun _ => 0) atTop K
  derivative_bound : ∀ K : Set CoordinateSpace, IsCompact K → K ⊆ screenSlab I →
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n,
      eLpNorm (fun x => norm3 (metricComponents r x)
        (auxiliaryPerturbationJet r (screenBilinear γ) (screenBilinear (γn n)) x))
          ⊤ ((screenLimitMeasure γ).restrict K) ≤ ENNReal.ofReal D
  vacuum : ∀ n (x : CoordinateSpace), x 0 ∈ I → ∀ i j : Index,
    coordinateRicci (computedConnection (screenBilinear (γn n))) x i j = 0

theorem ScreenPhysicalSequence.density_nonneg {I : Set ℝ} (hI : IsOpen I)
    {γn : ℕ → ℝ → Screen} {γ : ℝ → Screen}
    {r : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace} (h : ScreenPhysicalSequence I γn γ r) :
    ∀ u ∈ I, 0 ≤ screenDefectDensity γ u := by
  have weak_pairings : LocalC1MatrixPairings I (fun n => screenShear (γn n)) (screenShear γ) := by
    intro l b ordered inside w test i j
    obtain ⟨uniform, C, nonnegative, derivative_bound⟩ :=
      screen_local_controls_of_physical_admissible I hI γ γn h.limit_smooth h.sequence_smooth
        h.limit_positive r h.auxiliary_regular h.auxiliary_positive h.convergence h.derivative_bound
        (Icc l b) isCompact_Icc inside
    have entry_bound (n : ℕ) (a c : Fin 2) (u : ℝ) (hu : u ∈ Icc l b) :
        ‖deriv (fun t => γn n t a c) u‖ ≤ C := by
      rw [Real.norm_eq_abs]
      exact (screenDerivative_entry_abs_le (γn n) u a c).trans (derivative_bound n u hu)
    exact tendsto_restrict_Icc_screenS_deriv_mul_test ordered hI inside h.sequence_smooth
      h.limit_smooth h.sequence_positive h.limit_positive (tendstoUniformlyOn_screen2_iff_entries.mp uniform)
      nonnegative entry_bound test i j
  have trace_law (n : ℕ) (u : ℝ) (hu : u ∈ I) :
      -deriv (traceField (screenShear (γn n))) u = frameEnergy (screenShear (γn n) u) := by
    rw [frameEnergy_eq_nested]
    exact screenVacuum_shearLaw (γn n) I hI (fun i j => (h.sequence_smooth n i j).of_le (by simp))
      (h.sequence_positive n) (h.vacuum n) u hu
  have nonnegative_density := limitDensity_nonneg_of_vacuum hI (fun n => screenShear (γn n))
    (screenShear γ)
    (fun n => screenS_deriv_entry_contDiffOn (γn n) I hI (h.sequence_smooth n) (h.sequence_positive n))
    (screenS_deriv_entry_contDiffOn γ I hI h.limit_smooth h.limit_positive) weak_pairings trace_law
  intro u hu
  have density_eq : screenDefectDensity γ u = limitDensity (screenShear γ) u := by
    simp only [screenDefectDensity, limitDensity, frameEnergy_eq_nested]
    rfl
  rw [density_eq]
  exact nonnegative_density u hu

structure ScreenFullKineticRepresentation (I : Set ℝ) (γ : ℝ → Screen)
    (ν : Measure (phaseDomain I)) : Prop where
  regular : ν.Regular
  null_carrier : ∃ K : Set (phaseDomain I), IsClosed K ∧ ν Kᶜ = 0 ∧
    ∀ p ∈ K, P (screenField γ) p.val.1 p.val.2 = 0
  locally_finite_over_base : ∀ K : Set Coordinate, IsCompact K → K ⊆ baseSlab I →
    ν {p : phaseDomain I | p.val.1 ∈ K} < ⊤
  second_moments : ∀ (K : Set Coordinate), IsCompact K → K ⊆ baseSlab I →
    ∀ r : Coordinate → CoordinateMetric, ContinuousOn r (baseSlab I) →
      (∀ x ∈ baseSlab I, (r x).PosDef) →
      (∫⁻ p in {p : phaseDomain I | p.val.1 ∈ K}, ENNReal.ofReal (auxiliaryCovectorSquare r p.val) ∂ν) < ⊤ ∧
      IntegrableOn (fun p : phaseDomain I => auxiliaryCovectorSquare r p.val) {p | p.val.1 ∈ K} ν
  einstein_moments : ∀ S : baseSlab I → CoordinateMetric,
    (∀ i j, HasLocalSmoothBaseTests (fun x => S x i j)) → HasCompactSupport S →
    let l := fun p : phaseDomain I =>
      ∑ k : Index × Index, S (screenPhaseBase p) k.1 k.2 * p.val.2 k.1 * p.val.2 k.2
    let r := fun x : baseSlab I =>
      ∑ k : Index × Index, S x k.1 k.2 * screenEinstein γ x.val k.1 k.2 * Real.sqrt |(screenField γ x.val).det|
    Integrable l ν ∧ Integrable r (screenSlabMeasure I) ∧
      (∫ p, l p ∂ν) = ∫ x, r x ∂screenSlabMeasure I
  transport : ∀ f : phaseDomain I → ℝ, AnalysisFormalization.RosenGeneral.Transport.HasLocalSmoothRepresentatives f →
    HasCompactSupport f → Integrable (intrinsicHamilton (screenField γ) f) ν ∧
      (∫ p, intrinsicHamilton (screenField γ) f p ∂ν) = 0

theorem two_polarization_rosen_closure (I : Set ℝ) (hI : IsOpen I) (γn : ℕ → ℝ → Screen)
    (γ : ℝ → Screen) (r : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (h : ScreenPhysicalSequence I γn γ r) :
    ScreenFullKineticRepresentation I γ (phaseMeasure I (screenKineticWeight γ)) := by
  have density_nonnegative := h.density_nonneg hI
  have weight_continuous := screenKineticWeight_continuousOn γ I hI h.limit_smooth h.limit_positive
  have weight_nonnegative (u : ℝ) (hu : u ∈ I) : 0 ≤ screenKineticWeight γ u :=
    mul_nonneg (density_nonnegative u hu) (Real.sqrt_nonneg _)
  have invertible_screen (u : ℝ) (hu : u ∈ I) : IsUnit (γ u).det :=
    isUnit_iff_ne_zero.mpr (h.limit_positive u hu).det_pos.ne'
  refine {
    regular := phaseMeasure_regular I hI _ weight_continuous weight_nonnegative
    null_carrier := phaseMeasure_closed_null_carrier I hI _ _
      (fun x hx => screenHamilton_du γ x (invertible_screen _ hx))
    locally_finite_over_base := fun _ compact inside =>
      phaseMeasure_compact_base I hI _ weight_continuous weight_nonnegative compact inside
    second_moments := ?_
    einstein_moments := screenEinstein_intrinsic_moment γ I hI h.limit_smooth h.limit_positive density_nonnegative
    transport := phaseMeasure_intrinsic_transport I hI _ weight_continuous weight_nonnegative (screenField γ)
      (fun a x hx => screenHamilton_canonical_du γ I hI invertible_screen a x hx) }
  intro K compact inside auxiliary continuous positive
  exact ⟨phaseMeasure_compact_auxiliary_second_moment I hI _ weight_continuous weight_nonnegative
    compact inside auxiliary continuous positive,
    phaseMeasure_compact_auxiliary_second_moment_integrable I hI _ weight_continuous weight_nonnegative
      compact inside auxiliary continuous positive⟩

end AnalysisFormalization.RosenPlaneWave
