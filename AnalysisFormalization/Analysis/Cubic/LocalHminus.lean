module

public import AnalysisFormalization.Analysis.Sobolev.Pairing
public import AnalysisFormalization.Analysis.Sobolev.L2Bounds
public import AnalysisFormalization.Analysis.IBP.LocalizedIBP
public import AnalysisFormalization.Analysis.Cubic.FrequencyBounds

@[expose] public section

/-! # Localized wave sources in the dual of the completed first jet -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped ContDiff Topology

namespace AnalysisFormalization.X02.LocalHminus

open SobolevTestJet TestJetPairing
open AnalysisFormalization.CubicExplicit AnalysisFormalization.CubicFrequencies

abbrev Test := SobolevTestJet.D
abbrev Space := SobolevTestJet.Space

def flux (n : ℕ) (i : Fin 4) : Space → ℝ :=
  fluxComponent ((N n)^2) (N n) i

theorem flux_smooth (n : ℕ) (i : Fin 4) : ContDiff ℝ ∞ (flux n i) := by
  unfold flux fluxComponent sourcePotential sinSin
  fun_prop

theorem flux_abs_le (n : ℕ) (i : Fin 4) (x : Space) :
    |flux n i x| ≤ 2 * (N n)⁻¹ := by
  have bound := fluxComponent_abs_le ((N n)^2) (N n) i x
  rwa [N_ratio, abs_of_pos (inv_pos.mpr (N_pos n))] at bound

def localizedFlux (χ : Test) (n : ℕ) (i : Fin 4) (x : Space) : ℝ :=
  (χ : Space → ℝ) x * flux n i x

def lowerSource (χ : Test) (n : ℕ) (x : Space) : ℝ :=
  -(∑ i : Fin 4, directional i (χ : Space → ℝ) x * flux n i x)

def gradientMajorant (χ : Test) (x : Space) : ℝ :=
  ∑ i : Fin 4, |directional i (χ : Space → ℝ) x|

theorem gradientMajorant_nonneg (χ : Test) (x : Space) : 0 ≤ gradientMajorant χ x :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem localizedFlux_memLp (χ : Test) (n : ℕ) (i : Fin 4) :
    MemLp (localizedFlux χ n i) 2 (volume : Measure Space) :=
  ((test_smooth χ).continuous.mul (flux_smooth n i).continuous).memLp_of_hasCompactSupport
    (test_compactSupport χ).mul_right

theorem lowerSource_memLp (χ : Test) (n : ℕ) :
    MemLp (lowerSource χ n) 2 (volume : Measure Space) := by
  have summands (i : Fin 4) :
      MemLp (fun x : Space => directional i (χ : Space → ℝ) x * flux n i x) 2
        (volume : Measure Space) :=
    ((directional_continuous i χ).mul (flux_smooth n i).continuous).memLp_of_hasCompactSupport
      (directional_compactSupport i χ).mul_right
  exact (memLp_finsetSum Finset.univ (fun i _ => summands i)).neg

theorem gradientMajorant_memLp (χ : Test) :
    MemLp (gradientMajorant χ) 2 (volume : Measure Space) := by
  refine memLp_finsetSum Finset.univ (fun i _ => ?_)
  simpa only [Real.norm_eq_abs] using (directional_memLp i χ).norm

theorem localizedFlux_abs_le (χ : Test) (n : ℕ) (i : Fin 4) (x : Space) :
    |localizedFlux χ n i x| ≤ (2 * (N n)⁻¹) * |(χ : Space → ℝ) x| := by
  rw [localizedFlux, abs_mul, mul_comm |(χ : Space → ℝ) x|]
  exact mul_le_mul_of_nonneg_right (flux_abs_le n i x) (abs_nonneg _)

theorem lowerSource_abs_le (χ : Test) (n : ℕ) (x : Space) :
    |lowerSource χ n x| ≤ (2 * (N n)⁻¹) * |gradientMajorant χ x| := by
  rw [lowerSource, abs_neg, abs_of_nonneg (gradientMajorant_nonneg χ x)]
  calc
    _ ≤ ∑ i : Fin 4, |directional i (χ : Space → ℝ) x * flux n i x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 4, (2 * (N n)⁻¹) * |directional i (χ : Space → ℝ) x| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, mul_comm |directional i (χ : Space → ℝ) x|]
      exact mul_le_mul_of_nonneg_right (flux_abs_le n i x) (abs_nonneg _)
    _ = _ := by rw [gradientMajorant, Finset.mul_sum]

theorem decay_nonneg (n : ℕ) : 0 ≤ 2 * (N n)⁻¹ :=
  mul_nonneg (by norm_num) (inv_nonneg.mpr (N_pos n).le)

theorem decay_tendsto_zero : Tendsto (fun n => 2 * (N n)⁻¹) atTop (𝓝 0) := by
  simpa only [mul_zero] using tendsto_inv_N_zero.const_mul 2

def localizedFluxLp (χ : Test) (n : ℕ) (i : Fin 4) : ScalarL2 :=
  (localizedFlux_memLp χ n i).toLp (localizedFlux χ n i)

def lowerSourceLp (χ : Test) (n : ℕ) : ScalarL2 :=
  (lowerSource_memLp χ n).toLp (lowerSource χ n)

theorem localizedFluxLp_tendsto_zero (χ : Test) (i : Fin 4) :
    Tendsto (fun n => localizedFluxLp χ n i) atTop (𝓝 0) :=
  L2Bounds.toLp_tendsto_zero_of_bound (fun n => localizedFlux_memLp χ n i) (test_memLp χ)
    decay_nonneg decay_tendsto_zero (fun n x => localizedFlux_abs_le χ n i x)

theorem lowerSourceLp_tendsto_zero (χ : Test) :
    Tendsto (lowerSourceLp χ) atTop (𝓝 0) :=
  L2Bounds.toLp_tendsto_zero_of_bound (lowerSource_memLp χ) (gradientMajorant_memLp χ)
    decay_nonneg decay_tendsto_zero (lowerSource_abs_le χ)

def coefficientSequence (χ : Test) (n : ℕ) : JetSpace :=
  coefficients (lowerSourceLp χ n) (localizedFluxLp χ n)

theorem coefficientSequence_tendsto_zero (χ : Test) :
    Tendsto (coefficientSequence χ) atTop (𝓝 0) := by
  let coordinates (n : ℕ) : Fin 5 → ScalarL2 :=
    Fin.cases (lowerSourceLp χ n) (fun i => -localizedFluxLp χ n i)
  have coordinateLimit : Tendsto coordinates atTop (𝓝 (fun _ : Fin 5 => (0 : ScalarL2))) := by
    apply tendsto_pi_nhds.mpr
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact lowerSourceLp_tendsto_zero χ
    · change Tendsto (fun n => -localizedFluxLp χ n i) atTop (𝓝 (0 : ScalarL2))
      simpa only [neg_zero] using (localizedFluxLp_tendsto_zero χ i).neg
  have liftLimit := (PiLp.continuous_toLp 2 (fun _ : Fin 5 => ScalarL2)).tendsto
    (0 : Fin 5 → ScalarL2)
  exact liftLimit.comp coordinateLimit

def smallFunctional (χ : Test) (n : ℕ) : GraphDual.Graph J →L[ℝ] ℝ :=
  GraphDual.coefficientFunctional J (coefficientSequence χ n)

theorem smallFunctional_tendsto_zero (χ : Test) :
    Tendsto (smallFunctional χ) atTop (𝓝 0) :=
  GraphDual.coefficientFunctional_tendsto_zero J (coefficientSequence_tendsto_zero χ)

theorem smallFunctional_test (χ : Test) (n : ℕ) (φ : Test) :
    smallFunctional χ n (GraphDual.testMap J φ) =
      ∫ x : Space, (χ : Space → ℝ) x * waveOperator (fSequence n) x *
        (φ : Space → ℝ) x := by
  have divergence (x : Space) : waveOperator (fSequence n) x =
      ∑ i : Fin 4, fderiv ℝ (flux n i) x (EuclideanSpace.single i 1) :=
    waveOperator_waveF_eq_divergence ((N n)^2) (N n) (pow_ne_zero 2 (N_ne_zero n)) x
  simp_rw [divergence]
  calc
    _ = (∫ x : Space, lowerSource χ n x * (φ : Space → ℝ) x) -
        ∑ i : Fin 4, ∫ x : Space,
          localizedFlux χ n i x * directional i (φ : Space → ℝ) x :=
      coefficientFunctional_test_of_memLp (lowerSource χ n) (localizedFlux χ n)
        (lowerSource_memLp χ n) (localizedFlux_memLp χ n) φ
    _ = _ := (LocalizedIBP.integral_localized_divergence (test_smooth χ) (test_compactSupport χ)
      (test_smooth φ) (flux_smooth n)).symm

def localizedWaveSource (χ : Test) (n : ℕ) (x : Space) : ℝ :=
  (χ : Space → ℝ) x * waveOperator (fSequence n) x

theorem waveSource_continuous (n : ℕ) : Continuous (waveOperator (fSequence n)) := by
  have formula : waveOperator (fSequence n) =
      fun x : Space => 4 * N n * Real.sin (N n * v x) * Real.cos ((N n)^2 * u x) :=
    funext (waveOperator_waveF ((N n)^2) (N n) (pow_ne_zero 2 (N_ne_zero n)))
  rw [formula]
  fun_prop

theorem localizedWaveSource_memLp (χ : Test) (n : ℕ) :
    MemLp (localizedWaveSource χ n) 2 (volume : Measure Space) :=
  ((test_smooth χ).continuous.mul (waveSource_continuous n)).memLp_of_hasCompactSupport
    (test_compactSupport χ).mul_right

theorem localizedWaveSource_test_integrable (χ : Test) (n : ℕ) (φ : Test) :
    Integrable (fun x : Space => localizedWaveSource χ n x * (φ : Space → ℝ) x) volume :=
  integrable_value_product_of_memLp _ (localizedWaveSource_memLp χ n) φ

def sourceFunctional (χ : Test) (n : ℕ) : GraphDual.Graph J →L[ℝ] ℝ :=
  GraphDual.coefficientFunctional J
    (coefficients ((localizedWaveSource_memLp χ n).toLp (localizedWaveSource χ n)) (fun _ => 0))

theorem sourceFunctional_test (χ : Test) (n : ℕ) (φ : Test) :
    sourceFunctional χ n (GraphDual.testMap J φ) =
      ∫ x : Space, (χ : Space → ℝ) x * waveOperator (fSequence n) x *
        (φ : Space → ℝ) x := by
  have evaluates := coefficientFunctional_test_of_memLp (localizedWaveSource χ n)
    (fun _ : Fin 4 => (0 : Space → ℝ)) (localizedWaveSource_memLp χ n)
    (fun _ => MemLp.zero) φ
  simpa only [MemLp.toLp_zero, Pi.zero_apply, zero_mul, integral_zero,
    Finset.sum_const_zero, sub_zero, sourceFunctional, localizedWaveSource] using evaluates

theorem sourceFunctional_eq_smallFunctional (χ : Test) (n : ℕ) :
    sourceFunctional χ n = smallFunctional χ n := by
  apply GraphDual.testRestriction_injective J
  ext φ
  change sourceFunctional χ n (GraphDual.testMap J φ) =
    smallFunctional χ n (GraphDual.testMap J φ)
  rw [sourceFunctional_test, smallFunctional_test]

theorem sourceFunctional_tendsto_zero (χ : Test) :
    Tendsto (sourceFunctional χ) atTop (𝓝 0) := by
  rw [show sourceFunctional χ = smallFunctional χ from funext (sourceFunctional_eq_smallFunctional χ)]
  exact smallFunctional_tendsto_zero χ

set_option synthInstance.maxHeartbeats 200000 in
theorem norm_sourceFunctional_tendsto_zero (χ : Test) :
    Tendsto (fun n => ‖sourceFunctional χ n‖) atTop (𝓝 0) := by
  have continuousNorm : Continuous (fun F : GraphDual.Graph J →L[ℝ] ℝ => ‖F‖) :=
    @continuous_norm (GraphDual.Graph J →L[ℝ] ℝ) inferInstance
  simpa only [Function.comp_def, ContinuousLinearMap.opNorm_zero] using
    (continuousNorm.tendsto (0 : GraphDual.Graph J →L[ℝ] ℝ)).comp
      (sourceFunctional_tendsto_zero χ)

end AnalysisFormalization.X02.LocalHminus
