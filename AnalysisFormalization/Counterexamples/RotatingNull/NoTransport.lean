module

public import AnalysisFormalization.Counterexamples.RotatingNull.MeasureModel
public import AnalysisFormalization.Counterexamples.RotatingNull.MeasureEstimates
public import AnalysisFormalization.Counterexamples.RotatingNull.SpacetimeCutoffs

@[expose] public section

/-! # Obstruction to transported positive moments of the rotating tensor -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.RotatingNullMoments.NoTransport

open MeasureTheory Set Filter
open scoped ContDiff Topology BigOperators
open AnalysisFormalization.RicciSymbol
open MeasureModel MeasureEstimates SpacetimeCutoffs ScaledCutoffs
open CubicExplicit (D basis)

theorem time_derivative_test (I : Set ℝ) (f : CubicExplicit.Space → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ht : tsupport f ⊆ {x | x 0 ∈ I}) :
    ContDiff ℝ ∞ (D 0 f) ∧ HasCompactSupport (D 0 f) ∧ tsupport (D 0 f) ⊆ {x | x 0 ∈ I} := by
  have support : tsupport (D 0 f) ⊆ tsupport f := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport f)
    by_contra outside
    exact hx (by simp [D, fderiv_of_notMem_tsupport ℝ outside])
  exact ⟨(hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    hc.fderiv_apply ℝ (basis 0), support.trans ht⟩

theorem no_transported_positive_representation
    (I : Set ℝ) (hI : IsOpen I) (h0 : (0 : ℝ) ∈ I) (c : ℝ) (hc : 0 < c)
    (μ : Measure (UnitPhase I)) [IsLocallyFiniteMeasure μ]
    (hnull : IsNullSupported I μ) (hm : HasTensorMoments I c μ)
    (htransport : HasHamiltonTransport I μ) : False := by
  obtain ⟨χ, smoothTime, compactTime, supported, nonnegTime, positiveTime, positiveWeightedTime⟩ :=
    exists_time_cutoff I hI h0
  have timeInI : tsupport χ ⊆ I := supported.trans inter_subset_left
  obtain ⟨C, positiveC, majorant⟩ := phi_spatial_majorant χ smoothTime nonnegTime
  let A : ℝ := 2*c * (∫ y : ScaledCutoffs.Space, spatialBump y) * (∫ t : ℝ, χ t * Real.cos (2*t))
  let B : ℝ := 2*c*C * (∫ y : ScaledCutoffs.Space, majorantBump y) * (∫ t : ℝ, χ t)
  have positiveA : 0 < A :=
    mul_pos (mul_pos (by positivity) spatialBump.integral_pos) positiveWeightedTime
  have positiveB : 0 < B :=
    mul_pos (mul_pos (mul_pos (by positivity) positiveC) majorantBump.integral_pos) positiveTime
  let R : ℝ := B/A + 1
  have radius : 0 < R := by dsimp [R]; positivity
  let f := phi χ R
  let β := beta χ C R
  have smooth : ContDiff ℝ ∞ f := phi_smooth χ smoothTime R
  have support : HasCompactSupport f := phi_compactSupport χ compactTime R radius
  have supportInI : tsupport f ⊆ {x | x 0 ∈ I} := phi_time_support χ I timeInI R
  have betaSmooth : ContDiff ℝ ∞ β := beta_smooth χ smoothTime C R
  have betaSupport : HasCompactSupport β := beta_compactSupport χ compactTime C R radius
  have betaInI : tsupport β ⊆ {x | x 0 ∈ I} := beta_time_support χ I timeInI C R
  obtain ⟨derivativeSmooth, derivativeCompact, derivativeInI⟩ :=
    time_derivative_test I f smooth support supportInI
  let ν := ambientMeasure I μ
  have temporalIntegrable : Integrable (temporalValue f) ν := by
    have component := ambient_component_integrable I hI μ (D 0 f)
      derivativeSmooth.continuous derivativeCompact derivativeInI 1 2
    convert component using 1
    funext p
    unfold temporalValue
    ring
  have errorIntegrable : Integrable (weightedValue β) ν := by
    have component := ambient_moment00_integrable I hI μ β betaSmooth.continuous betaSupport betaInI
    convert component using 1
    funext p
    exact mul_comm _ _
  have transportZero : (∫ p, hamiltonValue f p ∂ν) = 0 := by
    simpa only [CanonicalHamilton.canonicalHamilton_eq_flatHamilton, hamiltonValue] using
      ambient_transport I hI μ htransport (separatedTest f)
        (separatedTest_isTransportTest I f smooth support supportInI)
  have bound := temporal_integral_bound_of_transport ν f β smooth
    ((ambient_nonzero_ae I hI μ).and (ambient_null_ae I hI μ hnull))
    (majorant R radius) temporalIntegrable errorIntegrable transportZero
  have temporalIntegral : (∫ p, temporalValue f p ∂ν) = -(A * R^3) := by
    calc
      _ = ∫ p : MeasureModel.Phase, D 0 f p.1 * p.2 1 * p.2 2 ∂ν := by
        apply integral_congr_ae
        exact Eventually.of_forall fun p => by unfold temporalValue; ring
      _ = ∫ x : MeasureModel.Base, 2*c * (Real.cos (x 0) * Real.sin (x 0)) * D 0 f x :=
        ambient_moment12 I hI c μ hm _ derivativeSmooth derivativeCompact derivativeInI
      _ = 2*c * (∫ x : MeasureModel.Base, D 0 f x * (Real.cos (x 0) * Real.sin (x 0))) := by
        rw [← integral_const_mul]
        congr 1
        funext x
        ring
      _ = _ := by
        rw [phi_temporal_integral χ smoothTime compactTime R radius]
        dsimp [A]
        ring
  have errorIntegral : (∫ p, weightedValue β p ∂ν) = B * R^2 := by
    calc
      _ = ∫ p : MeasureModel.Phase, β p.1 * (p.2 0)^2 ∂ν := by
        apply integral_congr_ae
        exact Eventually.of_forall fun p => mul_comm _ _
      _ = ∫ x : MeasureModel.Base, 2*c * β x := ambient_moment00 I hI c μ hm β betaSmooth betaSupport betaInI
      _ = 2*c * (∫ x : MeasureModel.Base, β x) := integral_const_mul _ _
      _ = _ := by
        rw [beta_integral χ C R radius]
        dsimp [B]
        field_simp [radius.ne']
  rw [temporalIntegral, errorIntegral, abs_neg,
    abs_of_nonneg (mul_nonneg positiveA.le (pow_nonneg radius.le 3))] at bound
  have linearBound : A * R ≤ B := by
    refine (mul_le_mul_iff_left₀ (sq_pos_of_pos radius)).mp ?_
    calc
      (A * R) * R^2 = A * R^3 := by ring
      _ ≤ B * R^2 := bound
  have exactRadius : A * R = B + A := by
    dsimp [R]
    field_simp [positiveA.ne']
  linarith only [linearBound, exactRadius, positiveA]

theorem no_exists_transported_positive_representation
    (I : Set ℝ) (hI : IsOpen I) (h0 : (0 : ℝ) ∈ I) (c : ℝ) (hc : 0 < c) :
    ¬ ∃ μ : Measure (UnitPhase I), IsLocallyFiniteMeasure μ ∧ IsNullSupported I μ ∧
      HasTensorMoments I c μ ∧ HasHamiltonTransport I μ := by
  rintro ⟨μ, localFinite, nullSupport, moments, transport⟩
  let _ : IsLocallyFiniteMeasure μ := localFinite
  exact no_transported_positive_representation I hI h0 c hc μ nullSupport moments transport

theorem rotating_null_moment_counterexample
    (I : Set ℝ) (hI : IsOpen I) (h0 : (0 : ℝ) ∈ I) (c : ℝ) (hc : 0 < c) :
    ContDiff ℝ ∞ (fun x : CubicExplicit.Space => tensor c (x 0)) ∧
    (∀ t a b, tensor c t a b = tensor c t b a) ∧
    (∀ t (u : Covector), 0 ≤ ∑ a, ∑ b, tensor c t a b * u a * u b) ∧
    (∀ t, metricTrace NullScreen.minkowskiInverse (tensor c t) = 0) ∧
    (∀ x b, divergence c x b = 0) ∧
    (∀ t, symbolNorm NullScreen.minkowskiInverse (ray 1 t) = 0 ∧
      symbolNorm NullScreen.minkowskiInverse (ray (-1) t) = 0 ∧ ray 1 t ≠ 0 ∧ ray (-1) t ≠ 0) ∧
    (∀ t a b, tensor c t a b =
      c * (ray 1 t a * ray 1 t b + ray (-1) t a * ray (-1) t b)) ∧
    ¬ ∃ μ : Measure (UnitPhase I), IsLocallyFiniteMeasure μ ∧ IsNullSupported I μ ∧
      HasTensorMoments I c μ ∧ HasHamiltonTransport I μ := by
  have nullRays (t : ℝ) :
      symbolNorm NullScreen.minkowskiInverse (ray 1 t) = 0 ∧
      symbolNorm NullScreen.minkowskiInverse (ray (-1) t) = 0 ∧ ray 1 t ≠ 0 ∧ ray (-1) t ≠ 0 :=
    ⟨ray_null 1 t (by norm_num), ray_null (-1) t (by norm_num), ray_ne_zero 1 t, ray_ne_zero (-1) t⟩
  exact ⟨tensor_spacetime_smooth c, tensor_symmetric c,
    (fun t u => tensor_positive_semidefinite c t hc.le u), tensor_trace_free c, tensor_divergence_free c,
    nullRays, (fun _ _ _ => rfl), no_exists_transported_positive_representation I hI h0 c hc⟩

end AnalysisFormalization.RotatingNullMoments.NoTransport
