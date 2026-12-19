module

public import AnalysisFormalization.Analysis.H1FourierEnergy

@[expose] public section

/-! # A Fourier-weighted bound for the dual of the test graph -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.HminusWeightedDual

open MeasureTheory Filter LineDeriv
open AnalysisFormalization.X02
open AnalysisFormalization.X02.SobolevTestJet AnalysisFormalization.X02.TestJetPairing
open AnalysisFormalization.Fourier
open scoped Topology ContDiff FourierTransform RealInnerProductSpace

theorem frequencyWeight_one_le (ξ : Space) : 1 ≤ frequencyWeight ξ := by
  unfold frequencyWeight
  exact le_add_of_nonneg_right (by positivity)

theorem test_frequency_energy_integrable (φ : D) :
    Integrable (fun ξ => frequencyWeight ξ * ‖𝓕 (complexTest φ : Space → ℂ) ξ‖^2) := by
  have coordinate (i : Fin 4) : Integrable (fun ξ =>
      (4*Real.pi^2*(ξ i)^2)*‖𝓕 (complexTest φ : Space → ℂ) ξ‖^2) :=
    (fourier_norm_sq_integrable (∂_{EuclideanSpace.single i (1:ℝ)} (complexTest φ))).congr
      (Eventually.of_forall (fourier_coordinate_pderiv_norm_sq φ i))
  refine ((fourier_norm_sq_integrable (complexTest φ)).add
    (integrable_finsetSum Finset.univ fun i _ => coordinate i)).congr ?_
  filter_upwards with ξ
  have norm_sq : ‖ξ‖^2 = ∑ i : Fin 4, (ξ i)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
  change ‖𝓕 (complexTest φ : Space → ℂ) ξ‖^2 +
    (∑ i : Fin 4, (4*Real.pi^2*(ξ i)^2) * ‖𝓕 (complexTest φ : Space → ℂ) ξ‖^2) = _
  rw [frequencyWeight, norm_sq, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

def negativeSource (f : SchwartzMap Space ℂ) (ξ : Space) : ℝ :=
  ‖𝓕 (f : Space → ℂ) ξ‖ / Real.sqrt (frequencyWeight ξ)

def positiveTest (φ : D) (ξ : Space) : ℝ :=
  Real.sqrt (frequencyWeight ξ) * ‖𝓕 (complexTest φ : Space → ℂ) ξ‖

def negativeEnergy (f : SchwartzMap Space ℂ) : ℝ :=
  ∫ ξ, ‖𝓕 (f : Space → ℂ) ξ‖^2 / frequencyWeight ξ

private theorem negative_density (f : SchwartzMap Space ℂ) (ξ : Space) :
    ‖negativeSource f ξ‖^2 = ‖𝓕 (f : Space → ℂ) ξ‖^2 / frequencyWeight ξ := by
  simp only [negativeSource, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (frequencyWeight_pos ξ).le]

private theorem positive_density (φ : D) (ξ : Space) :
    ‖positiveTest φ ξ‖^2 = frequencyWeight ξ * ‖𝓕 (complexTest φ : Space → ℂ) ξ‖^2 := by
  simp only [positiveTest, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (frequencyWeight_pos ξ).le]

theorem negativeSource_memLp (f : SchwartzMap Space ℂ) : MemLp (negativeSource f) 2 (volume : Measure Space) := by
  have continuous : Continuous (negativeSource f) :=
    (𝓕 f).continuous.norm.div frequencyWeight_continuous.sqrt
      (fun ξ => (Real.sqrt_pos.mpr (frequencyWeight_pos ξ)).ne')
  refine (memLp_two_iff_integrable_sq_norm continuous.aestronglyMeasurable).mpr ?_
  refine (fourier_norm_sq_integrable f).mono' (continuous.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (sq_nonneg _), negative_density]
  exact div_le_self (sq_nonneg _) (frequencyWeight_one_le ξ)

theorem positiveTest_memLp (φ : D) : MemLp (positiveTest φ) 2 (volume : Measure Space) := by
  have continuous : Continuous (positiveTest φ) := frequencyWeight_continuous.sqrt.mul (𝓕 (complexTest φ)).continuous.norm
  exact (memLp_two_iff_integrable_sq_norm continuous.aestronglyMeasurable).mpr
    ((test_frequency_energy_integrable φ).congr (Eventually.of_forall fun ξ => (positive_density φ ξ).symm))

theorem negativeSource_toLp_norm_sq (f : SchwartzMap Space ℂ) :
    ‖(negativeSource_memLp f).toLp (negativeSource f)‖^2 = negativeEnergy f := by
  rw [real_toLp_norm_sq]
  exact integral_congr_ae (Eventually.of_forall (negative_density f))

theorem negativeSource_toLp_norm (f : SchwartzMap Space ℂ) :
    ‖(negativeSource_memLp f).toLp (negativeSource f)‖ = Real.sqrt (negativeEnergy f) := by
  rw [← negativeSource_toLp_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem positiveTest_toLp_norm (φ : D) : ‖(positiveTest_memLp φ).toLp (positiveTest φ)‖ = ‖J φ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [real_toLp_norm_sq, test_jet_fourier_energy]
  exact integral_congr_ae (Eventually.of_forall (positive_density φ))

theorem negative_positive_product (f : SchwartzMap Space ℂ) (φ : D) (ξ : Space) :
    negativeSource f ξ * positiveTest φ ξ = ‖𝓕 (f : Space → ℂ) ξ‖ * ‖𝓕 (complexTest φ : Space → ℂ) ξ‖ := by
  unfold negativeSource positiveTest
  rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (frequencyWeight_pos ξ)).ne']

private theorem weighted_product_ae (f : SchwartzMap Space ℂ) (φ : D) :
    (fun ξ => inner ℝ ((negativeSource_memLp f).toLp (negativeSource f) ξ) ((positiveTest_memLp φ).toLp (positiveTest φ) ξ))
      =ᵐ[volume] fun ξ => ‖𝓕 (f : Space → ℂ) ξ‖ * ‖𝓕 (complexTest φ : Space → ℂ) ξ‖ := by
  filter_upwards [(negativeSource_memLp f).coeFn_toLp, (positiveTest_memLp φ).coeFn_toLp] with ξ hf hφ
  rw [hf, hφ, real_inner_eq_mul, negative_positive_product]

theorem fourier_product_integrable (f : SchwartzMap Space ℂ) (φ : D) :
    Integrable (fun ξ => ‖𝓕 (f : Space → ℂ) ξ‖ * ‖𝓕 (complexTest φ : Space → ℂ) ξ‖) :=
  (L2.integrable_inner (𝕜 := ℝ) ((negativeSource_memLp f).toLp (negativeSource f))
    ((positiveTest_memLp φ).toLp (positiveTest φ))).congr (weighted_product_ae f φ)

theorem fourier_weighted_cauchy (f : SchwartzMap Space ℂ) (φ : D) :
    (∫ ξ, ‖𝓕 (f : Space → ℂ) ξ‖ * ‖𝓕 (complexTest φ : Space → ℂ) ξ‖) ≤ Real.sqrt (negativeEnergy f) * ‖J φ‖ := by
  have pairing : inner ℝ ((negativeSource_memLp f).toLp (negativeSource f)) ((positiveTest_memLp φ).toLp (positiveTest φ)) =
      ∫ ξ, ‖𝓕 (f : Space → ℂ) ξ‖ * ‖𝓕 (complexTest φ : Space → ℂ) ξ‖ := by
    rw [L2.inner_def]
    exact integral_congr_ae (weighted_product_ae f φ)
  rw [← pairing, ← negativeSource_toLp_norm, ← positiveTest_toLp_norm]
  exact real_inner_le_norm _ _

theorem schwartz_inner_norm_le_weighted (f : SchwartzMap Space ℂ) (φ : D) :
    ‖inner ℂ (f.toLp 2 volume) ((complexTest φ).toLp 2 volume)‖ ≤ Real.sqrt (negativeEnergy f) * ‖J φ‖ := by
  let u : ComplexL2 Space := (𝓕 f).toLp 2 volume
  let v : ComplexL2 Space := (𝓕 (complexTest φ)).toLp 2 volume
  have pairing : inner ℂ u v = inner ℂ (f.toLp 2 volume) ((complexTest φ).toLp 2 volume) := by
    have equal_inner := (fourierL2Equiv (V := Space)).inner_map_map (f.toLp 2 volume) ((complexTest φ).toLp 2 volume)
    rw [fourierL2Equiv_schwartz, fourierL2Equiv_schwartz] at equal_inner
    exact equal_inner
  rw [← pairing, L2.inner_def u v]
  calc
    _ ≤ ∫ ξ, ‖inner ℂ (u ξ) (v ξ)‖ := norm_integral_le_integral_norm (fun ξ : Space => inner ℂ (u ξ) (v ξ))
    _ = ∫ ξ, ‖𝓕 (f : Space → ℂ) ξ‖ * ‖𝓕 (complexTest φ : Space → ℂ) ξ‖ := by
      apply integral_congr_ae
      filter_upwards [(𝓕 f).coeFn_toLp 2 volume, (𝓕 (complexTest φ)).coeFn_toLp 2 volume] with ξ hf hφ
      rw [hf, hφ]
      simp only [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm, SchwartzMap.fourier_coe]
    _ ≤ _ := fourier_weighted_cauchy f φ

def complexSource (f : Space → ℝ) (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : SchwartzMap Space ℂ :=
  (hc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hs)

def sourceFunctional (f : Space → ℝ) (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : GraphDual.Graph J →L[ℝ] ℝ :=
  GraphDual.coefficientFunctional J (coefficients ((hs.continuous.memLp_of_hasCompactSupport hc).toLp f) (fun _ => 0))

theorem sourceFunctional_test (f : Space → ℝ) (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (φ : D) :
    sourceFunctional f hs hc (GraphDual.testMap J φ) = ∫ x, f x * (φ : Space → ℝ) x := by
  have pairing := coefficientFunctional_test_of_memLp f (fun _ : Fin 4 => (0 : Space → ℝ))
    (hs.continuous.memLp_of_hasCompactSupport hc) (fun _ => MemLp.zero) φ
  simpa only [MemLp.toLp_zero, Pi.zero_apply, zero_mul, integral_zero,
    Finset.sum_const_zero, sub_zero, sourceFunctional] using pairing

theorem complexSource_inner_norm_eq (f : Space → ℝ) (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (φ : D) :
    ‖inner ℂ ((complexSource f hs hc).toLp 2 volume) ((complexTest φ).toLp 2 volume)‖ =
      |∫ x, f x * (φ : Space → ℝ) x| := by
  have pairing : inner ℂ ((complexSource f hs hc).toLp 2 volume) ((complexTest φ).toLp 2 volume) =
      ((∫ x, f x * (φ : Space → ℝ) x : ℝ) : ℂ) := by
    rw [L2.inner_def]
    calc
      _ = ∫ x, ((f x * (φ : Space → ℝ) x : ℝ) : ℂ) := by
        apply integral_congr_ae
        filter_upwards [(complexSource f hs hc).coeFn_toLp 2 volume, (complexTest φ).coeFn_toLp 2 volume] with x hf hφ
        rw [hf, hφ]
        change inner ℂ (f x : ℂ) ((φ : Space → ℝ) x : ℂ) = _
        simp [RCLike.inner_apply, mul_comm]
      _ = _ := integral_ofReal
  rw [pairing, Complex.norm_real, Real.norm_eq_abs]

theorem sourceFunctional_test_bound (f : Space → ℝ) (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (φ : D) :
    |sourceFunctional f hs hc (GraphDual.testMap J φ)| ≤ Real.sqrt (negativeEnergy (complexSource f hs hc)) * ‖J φ‖ := by
  rw [sourceFunctional_test, ← complexSource_inner_norm_eq f hs hc φ]
  exact schwartz_inner_norm_le_weighted (complexSource f hs hc) φ

theorem sourceFunctional_opnorm_le_weighted (f : Space → ℝ) (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ‖sourceFunctional f hs hc‖ ≤ Real.sqrt (negativeEnergy (complexSource f hs hc)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  let S : Set (GraphDual.Graph J) := {x | ‖sourceFunctional f hs hc x‖ ≤ Real.sqrt (negativeEnergy (complexSource f hs hc)) * ‖x‖}
  have closed : IsClosed S := isClosed_le (sourceFunctional f hs hc).continuous.norm (continuous_const.mul continuous_norm)
  have on_tests : Set.range (GraphDual.testMap J) ⊆ S := by
    rintro _ ⟨φ,rfl⟩
    change ‖sourceFunctional f hs hc (GraphDual.testMap J φ)‖ ≤ Real.sqrt (negativeEnergy (complexSource f hs hc)) * ‖J φ‖
    simpa only [Real.norm_eq_abs] using sourceFunctional_test_bound f hs hc φ
  exact closed.closure_subset_iff.mpr on_tests (GraphDual.denseRange_testMap J x)

theorem sourceFunctional_tendsto_zero {f : ℕ → Space → ℝ}
    (hs : ∀ n, ContDiff ℝ ∞ (f n)) (hc : ∀ n, HasCompactSupport (f n))
    (hE : Tendsto (fun n => negativeEnergy (complexSource (f n) (hs n) (hc n))) atTop (𝓝 0)) :
    Tendsto (fun n => sourceFunctional (f n) (hs n) (hc n)) atTop (𝓝 0) := by
  let u (n : ℕ) : GraphDual.Graph J →L[ℝ] ℝ := sourceFunctional (f n) (hs n) (hc n)
  let bound (n : ℕ) := Real.sqrt (negativeEnergy (complexSource (f n) (hs n) (hc n)))
  have tends : Tendsto bound atTop (𝓝 0) := by simpa only [bound, Real.sqrt_zero] using hE.sqrt
  change Tendsto u atTop (𝓝 0)
  apply (Metric.tendsto_nhds (u := u) (a := (0 : GraphDual.Graph J →L[ℝ] ℝ))).mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp tends ε hε] with n hn
  rw [dist_zero_right (u n)]
  have nonnegative : 0 ≤ bound n := Real.sqrt_nonneg _
  have small : bound n < ε := by
    simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg nonnegative] using hn
  exact (sourceFunctional_opnorm_le_weighted (f n) (hs n) (hc n)).trans_lt small

end AnalysisFormalization.Analysis.HminusWeightedDual
