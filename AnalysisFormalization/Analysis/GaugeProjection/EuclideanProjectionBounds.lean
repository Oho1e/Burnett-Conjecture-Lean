module

public import AnalysisFormalization.Analysis.GaugeProjection.OriginalGeneralProjection

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000
namespace AnalysisFormalization.Analysis.EuclideanProjection

open Set Filter MeasureTheory AnalysisFormalization.Geometry AnalysisFormalization.RicciSymbol
open ConnectionDifference ManifoldMetric ManifoldBilinear ManifoldMetricSequence MaximalChart
open AnalysisFormalization.Geometry.UnitCosphere (Cosphere)
open AnalysisFormalization.Microlocal.Overlap
open AnalysisFormalization.X02.SobolevTestJet (D)
open AnalysisFormalization.P01
open scoped ContDiff Manifold NNReal ENNReal Topology

local notation "E" => CoordinateSpace

private theorem finite_bound {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    (x : ι → F) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (card : (Fintype.card ι : ℝ) = R ^ 2) (h : ∀ i, ‖x i‖ ≤ C) :
    ‖(WithLp.toLp 2 x : PiLp 2 (fun _ : ι => F))‖ ≤ R * C := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR hC)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, ← card]
  calc
    _ ≤ ∑ _i : ι, C ^ 2 :=
      Finset.sum_le_sum (fun i _ => (sq_le_sq₀ (norm_nonneg _) hC).mpr (h i))
    _ = _ := by simp

def vector16 {F : Type*} (x : Fin 4 → Fin 4 → F) :
    PiLp 2 (fun _ : Fin 4 × Fin 4 => F) :=
  WithLp.toLp 2 (fun k : Fin 4 × Fin 4 => x k.1 k.2)

def vector64 {F : Type*} (x : Fin 4 → Fin 4 → Fin 4 → F) :
    PiLp 2 (fun _ : Fin 4 × Fin 4 × Fin 4 => F) :=
  WithLp.toLp 2 (fun k : Fin 4 × Fin 4 × Fin 4 => x k.1 k.2.1 k.2.2)

theorem norm16 {F : Type*} [NormedAddCommGroup F] (x : Fin 4 → Fin 4 → F) :
    ‖x‖ ≤ ‖vector16 x‖ ∧ ‖vector16 x‖ ≤ 4 * ‖x‖ := by
  constructor
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    exact PiLp.norm_apply_le (vector16 x) (i, j)
  · exact finite_bound (fun k : Fin 4 × Fin 4 => x k.1 k.2) (norm_nonneg x)
      (by norm_num : (0 : ℝ) ≤ 4) (by norm_num [Fintype.card_prod])
      (fun k => (norm_le_pi_norm (x k.1) k.2).trans (norm_le_pi_norm x k.1))

theorem norm64 {F : Type*} [NormedAddCommGroup F] (x : Fin 4 → Fin 4 → Fin 4 → F) :
    ‖x‖ ≤ ‖vector64 x‖ ∧ ‖vector64 x‖ ≤ 8 * ‖x‖ := by
  constructor
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun b =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    exact PiLp.norm_apply_le (vector64 x) (b, i, j)
  · exact finite_bound (fun k : Fin 4 × Fin 4 × Fin 4 => x k.1 k.2.1 k.2.2)
      (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 8) (by norm_num [Fintype.card_prod])
      (fun k => (norm_le_pi_norm (x k.1 k.2.1) k.2.2).trans
        ((norm_le_pi_norm (x k.1) k.2.1).trans (norm_le_pi_norm x k.1)))

theorem source_norm_sq (f : ProjectionL2Matrix) :
    ‖vector16 f‖ ^ 2 = ∑ k : Fin 4 × Fin 4, ‖f k.1 k.2‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ (vector16 f)

def projectedValues (w : ProjectionSchwartzMatrix) (x : E) : EuclideanSpace ℂ (Fin 4 × Fin 4) :=
  vector16 (fun i j => w i j x)

def projectedGradients (w : ProjectionSchwartzMatrix) (x : E) :
    EuclideanSpace ℂ (Fin 4 × Fin 4 × Fin 4) :=
  vector64 (fun b i j => projectionMatrixDerivative b w i j x)

theorem values_le (p : ℝ≥0∞) (w : ProjectionSchwartzMatrix) :
    eLpNorm (projectedValues w) p volume ≤
      ENNReal.ofReal 4 * eLpNorm (fun x : E => fun i j => w i j x) p volume := by
  have hc : Continuous (projectedValues w) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 4 × Fin 4 => ℂ)).comp
      (continuous_pi (fun k => (w k.1 k.2).continuous))
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hc.aestronglyMeasurable
    (Eventually.of_forall fun x => (norm16 (fun i j => w i j x)).2) p

theorem gradients_le (p : ℝ) (w : ProjectionSchwartzMatrix) :
    eLpNorm (projectedGradients w) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal 8 * projectionGradientLpNorm p w := by
  have hc : Continuous (projectedGradients w) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 4 × Fin 4 × Fin 4 => ℂ)).comp
      (continuous_pi (fun k => (projectionMatrixDerivative k.1 w k.2.1 k.2.2).continuous))
  unfold projectionGradientLpNorm
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hc.aestronglyMeasurable
    (Eventually.of_forall fun x =>
      (norm64 (fun b i j => projectionMatrixDerivative b w i j x)).2) _

private theorem value_limit (p : ℝ≥0∞) (u : ℕ → ProjectionSchwartzMatrix)
    (h : Tendsto (fun n => eLpNorm (fun x : E => fun i j => u n i j x) p volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (projectedValues (u n)) p volume) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => ENNReal.ofReal 4 *
      eLpNorm (fun x : E => fun i j => u n i j x) p volume) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h
      (Or.inr (ENNReal.ofReal_ne_top (r := 4)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => zero_le) (fun n => values_le p (u n))

structure EuclideanProjectedFieldLimits (u : ℕ → ProjectionSchwartzMatrix) : Prop where
  linfinity : Tendsto (fun n => eLpNorm (projectedValues (u n)) ⊤ volume) atTop (𝓝 0)
  finiteLp : ∀ p : ℝ, 1 < p →
    Tendsto (fun n => eLpNorm (projectedValues (u n)) (ENNReal.ofReal p) volume) atTop (𝓝 0) ∧
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n, eLpNorm (projectedGradients (u n)) (ENNReal.ofReal p) volume ≤ C

theorem euclideanLimits (u : ℕ → ProjectionSchwartzMatrix) (hu : ProjectedFieldNormLimits u) :
    EuclideanProjectedFieldLimits u := by
  refine ⟨value_limit ⊤ u hu.linfinity, ?_⟩
  intro p hp
  obtain ⟨h, C, hC, hbound⟩ := hu.finiteLp p hp
  refine ⟨value_limit _ u h, ENNReal.ofReal 8 * C, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC, ?_⟩
  intro n
  exact (gradients_le p (u n)).trans (mul_le_mul_of_nonneg_left (hbound n) zero_le)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

def EuclideanProjectedSourceBound
    (g : ℕ → Field (M := M)) (c : AtlasChart M) (χ : D) (u : ℕ → ProjectionSchwartzMatrix) : Prop :=
  ∀ L : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (a : ℕ → E → Tensor2) (ha : ∀ n, SmoothCoordinateComponents (a n))
      (hL : ∀ n i j, LipschitzWith L (fun x => a n x i j)),
      (∀ n, a n =ᶠ[𝓝ˢ (tsupport (χ : E → ℝ))]
        projectedChartInverse (metricComponents (fixedForm (g n) c))) →
      ∀ n, ‖vector16 (projectedSourceDivergenceL2 (ProjectedSourceCoefficients.ofReal
        (fun i j x => a n x i j) (ha n) L (hL n)) (u n))‖ ≤ C

theorem euclideanSource (g : ℕ → Field (M := M)) (c : AtlasChart M) (χ : D)
    (u : ℕ → ProjectionSchwartzMatrix) (hb : HasGeneralProjectedSourceBound g c χ u) :
    EuclideanProjectedSourceBound g c χ u := by
  intro L
  obtain ⟨C, hC, hest⟩ := hb L
  refine ⟨4 * C, by positivity, ?_⟩
  intro a ha hL heq n
  exact (norm16 _).2.trans (mul_le_mul_of_nonneg_left (hest a ha hL heq n) (by norm_num))

variable [IsManifold Model ∞ M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]

theorem exists_originalGeneralProjection_euclidean
    (r : Metric (M := M)) (B : Field (M := M)) (g : ℕ → Field (M := M))
    (hB : IsSmooth B) (hg : ∀ n, IsSmooth (g n)) (hSig : HasLorentzSignature B)
    (hSigG : ∀ n, HasLorentzSignature (g n))
    (hTime : ∃ V : ChartVectorField.Field (M := M), ChartVectorField.IsSmooth V ∧ ∀ x, B x (V x) (V x) < 0)
    (hv : ∀ n, IntrinsicRicciTrace.IsVacuum (g n))
    (hconv : LocallyUniformlyConverges r g B) (hb : AuxiliaryAdmissibility.CompactDhBound r B g) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ A : IntrinsicAmplitudeCovariance r, ∃ μ : Measure (Cosphere r),
      HasOriginalIntrinsicAmplitude r B g hB hg hSig.isNondegenerate σ A ∧
      HasIntrinsicPhysicalContraction r B hSig.isNondegenerate A μ ∧
      HasCosphereEinsteinMoments r B hSig.isNondegenerate μ ∧
      ∀ (c : AtlasChart M) (χ : D) (hχ : tsupport (χ : E → ℝ) ⊆ c.chart.target),
        HasOriginalGeneralProjectionOnChart r B g hB hg hSig.isNondegenerate σ A μ c χ hχ ∧
        let u := fun n => projectionFullSchwartz (receivingCutoffFluctuation B g hB hg c χ hχ n)
        EuclideanProjectedFieldLimits u ∧ EuclideanProjectedSourceBound g c χ u := by
  obtain ⟨σ, hσ, A, μ, hA, hμ, hm, hall⟩ :=
    exists_originalGeneralProjection r B g hB hg hSig hSigG hTime hv hconv hb
  refine ⟨σ, hσ, A, μ, hA, hμ, hm, ?_⟩
  intro c χ hχ
  have ha := hall c χ hχ
  exact ⟨ha, euclideanLimits _ ha.normLimits, euclideanSource g c χ _ ha.sourceBound⟩

end AnalysisFormalization.Analysis.EuclideanProjection

end
