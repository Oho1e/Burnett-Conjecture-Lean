module

public import AnalysisFormalization.Analysis.FrozenTransport.UniformThinCubicPatch
public import AnalysisFormalization.Analysis.FrozenTransport.CompactReceivingCubicCoefficients

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 5900
set_option maxHeartbeats 12500000
noncomputable section

namespace AnalysisFormalization.C02

open Set Metric Filter MeasureTheory AnalysisFormalization.Fourier AnalysisFormalization.RicciSymbol AnalysisFormalization.Geometry
open AnalysisFormalization.A02.FrequencySplit
open ConnectionDifference ManifoldVolume ManifoldMetric ManifoldBilinear ManifoldMetricSequence MaximalChart
open AnalysisFormalization.Microlocal.Overlap AnalysisFormalization.Microlocal.AtlasVolumeGradient
open AnalysisFormalization.Microlocal.PhysicalDensity (OrderedPair)
open AnalysisFormalization.P01 (ProjectionSchwartzMatrix receivingCutoffFluctuation)
open AnalysisFormalization.C03 (ProjectedPatchLpBounds)
open AnalysisFormalization.C01 (patchCenter)
open AnalysisFormalization.Analysis.CarlesonEmbedding (LatticeIndex)
open AnalysisFormalization.X02.SobolevTestJet (D)
open scoped ComplexConjugate ContDiff ENNReal Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold Model ∞ M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- The complete cubic replacement is uniform as the geometric coefficient
arrays vary with the actual receiving-chart patch centers. -/
theorem exists_uniform_originalThinCubicC03Replacement
    (r : Metric (M := M)) (B : Field (M := M)) (g : ℕ → Field (M := M))
    (hB : IsSmooth B) (hg : ∀ n, IsSmooth (g n)) (hSig : HasLorentzSignature B)
    (hconv : LocallyUniformlyConverges r g B) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (A : IntrinsicAmplitudeCovariance r)
    (hA : HasOriginalIntrinsicAmplitude r B g hB hg hSig.isNondegenerate σ A)
    (hPair : HasOriginalReceivingLocalClassicalPairings r B g hB hg hSig.isNondegenerate σ A)
    (c : AtlasChart M) (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K) (hKU : K ⊆ c.chart.target)
    (p : ℝ) (hp : 3 < p) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (Cp : {p : ℝ // 1 < p} → ℝ) (hCp : ∀ p, 0 ≤ Cp p)
    (κ δ c₀ thinInner thinOuter : ℝ) (hκ : 0 < κ) (hδ : 0 < δ) (hc₀ : 0 < c₀)
    (hIn : 0 < thinInner) (hIO : thinInner < thinOuter)
    (cut add : SchwartzMap E ℂ) (hcut : ∀ ξ, ((cut ξ).re : ℂ) = cut ξ)
    (hadd : ∀ ξ, ((add ξ).re : ℂ) = add ξ) (D₀ : ℝ) (hD₀ : 0 ≤ D₀) :
    let η := c₀ * κ * δ ^ 2
    ∃ (i o Lw Cerror Ccubic ηw Lt : ℝ) (hf : ∀ x ∈ K, WideScreenFrequencySmooth i o (chartInverseMetric B c x)),
      0 < i ∧ i < o ∧ 0 ≤ Lw ∧ 0 ≤ Cerror ∧ 0 ≤ Ccubic ∧ 0 < ηw ∧ 0 ≤ Lt ∧
      ∀ (ℓ : ℝ) (hℓ : 0 < ℓ), 6 * ℓ ≤ 1 → Lw * (6 * ℓ) ≤ ηw → Lt * (6 * ℓ) ≤ thinInner * η →
      ∀ j : LatticeIndex,
      let x₀ := patchCenter ℓ j
      let P := closedBall x₀ (6 * ℓ)
      ∀ (hPK : P ⊆ K) (χ : E → ℝ) (hDiff : ContDiff ℝ ∞ χ) (hχ : tsupport χ ⊆ P),
      (∀ᶠ n in atTop, ∃ z : ProjectionSchwartzMatrix,
        (∀ a b x, z a b x = ((χ x *
          (metricComponents (fixedForm (g n) c) x a b - metricComponents (fixedForm B c) x a b) : ℝ) : ℂ)) ∧
        ∀ q : {q : ℝ // 1 < q}, ProjectedPatchLpBounds q.val z P (Cp q * e n) (Cp q * (1 + e n / ℓ))) →
      let dχ : D := ⟨χ, hDiff, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hχ⟩
      let z (n : ℕ) := receivingCutoffFluctuation B g hB hg c dχ (hχ.trans (hPK.trans hKU)) (σ n)
      let m := chartInverseMetric B c x₀
      let γ := metricComponents (fixedForm B c) x₀
      let hm := hf x₀ (hPK (mem_closedBall_self (mul_nonneg (by norm_num) hℓ.le)))
      let hη : 0 < η := by positivity
      let hz (n : ℕ) (a b : Index) (x : E) : conj (z n a b x) = z n a b x := Complex.conj_ofReal _
      let T := actualThinScreenMultiplier m i o hm hη thinInner thinOuter
      let u (n : ℕ) := originalCubicPhysical (z n) (hz n)
      let v (n : ℕ) := originalCubicThinScreen m i o hm hη thinInner thinOuter (z n) (hz n)
      let G (n : ℕ) := originalCubicGauge (z n) (hz n)
      let phase (n : ℕ) (a : Index × OrderedPair) := fourierMultiplier (frozenPhaseScalar m)
        (multiplierCoordinateDerivative T (z n) a.1 a.2)
      let mass := ((volume : Measure E) P).toReal
      ∀ (b : E → ℝ), ContDiffOn ℝ ∞ b {ξ | ξ ≠ 0} → (∀ a : ℝ, 0 < a → ∀ ξ, b (a • ξ) = a * b ξ) →
      (∀ n : ℕ, n ≤ 16 → ∀ ξ ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ n b ξ‖ ≤ D₀) →
      ∀ ε > 0, ∀ᶠ n in atTop,
        |completeCubicEnergy (frozenActionCubicLinear γ) (frozenActionCubicQuadratic γ)
            (fixedInfraredSymbol cut add b) (u n + G n) -
          completeCubicEnergy (frozenActionCubicLinear γ) (frozenActionCubicQuadratic γ)
            (fixedInfraredSymbol cut add b) (v n + G n)| ≤
          Ccubic * ℓ ^ frozenErrorExponent p * mass + ε ∧
        (eLpNorm (orderedGradientValue (phase n)) 3 volume).toReal ≤
          Cerror * ℓ ^ frozenErrorExponent p * mass ^ (1 / 3 : ℝ) + ε := by
  intro η
  obtain ⟨i, o, Lw, Ce, ηw, Lt, hf, hi, hio, hLw, hCe, hηw, hLt, hThin⟩ :=
    exists_originalThinScreenL3_consumeC03Source r B g hB hg hSig hconv σ hσ A hA hPair c K hK hConv hKU
      p hp e he Cp hCp κ δ c₀ thinInner thinOuter hκ hδ hc₀ hIn hIO
  obtain ⟨M₀, hM₀, hBox⟩ := exists_receivingFrozenCubicCoefficient_box B hB hSig.isNondegenerate c K hK hKU
  obtain ⟨C, hC, hCube⟩ := exists_uniform_completeCubic_actualThinReplacement cut add hcut hadd
  let q₃ : {q : ℝ // 1 < q} := ⟨3, by norm_num⟩
  let grad := 2 * Cp q₃
  let Ccub := C * M₀ * (D₀ + 1) * Ce * (4 * (64 * grad) + Ce)^2
  have hGrad : 0 ≤ grad := mul_nonneg (by norm_num) (hCp _)
  refine ⟨i, o, Lw, Ce, Ccub, ηw, Lt, hf, hi, hio, hLw, hCe, by positivity, hηw, hLt, ?_⟩
  intro ℓ hℓ hEll hWide hThinSmall j x₀ P hPK χ hχ₀ hχ hSource dχ z m γ hm hη hz T u v G phase mass
    b hb hom jet ε hε
  obtain ⟨_, hErrors⟩ := hThin ℓ hℓ hEll hWide hThinSmall j hPK χ hχ₀ hχ hSource
  have hx₀ : x₀ ∈ K := hPK (mem_closedBall_self (mul_nonneg (by norm_num) hℓ.le))
  obtain ⟨hLin, hQuad⟩ := hBox x₀ hx₀
  have hSourceReal : ∀ᶠ n in atTop, ProjectedPatchLpBounds 3 (z n) P (Cp q₃ * e (σ n)) grad := by
    have hBounds := eventually_receivingProjectedPatchLp_of_source B g hB hg c dχ
      (hχ.trans (hPK.trans hKU)) P ℓ hℓ σ hσ e he Cp hCp hSource
    exact hBounds.mono fun _ h => h q₃
  have hValue : Tendsto (fun n => Cp q₃ * e (σ n)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using tendsto_const_nhds.mul (he.comp hσ.tendsto_atTop)
  have hRate := hCube M₀ hM₀ (frozenActionCubicLinear γ) (frozenActionCubicQuadratic γ)
    (frozenActionCubicLinear_symmetry γ) hLin hQuad b hb hom D₀ hD₀ jet m i o hm η hη thinInner thinOuter z hz P
    (fun n => Cp q₃ * e (σ n)) grad Ce ℓ (frozenErrorExponent p) hGrad hCe hℓ.le
    (by linarith only [hEll]) (frozenErrorExponent_bounds hp).1.le hValue hSourceReal
    (fun ε hε => (hErrors ε hε).mono fun _ h => h.1)
  filter_upwards [hRate ε hε, hErrors ε hε] with n hc hf
  exact ⟨hc, hf.2⟩

end AnalysisFormalization.C02
