module

public import AnalysisFormalization.Analysis.TransportWard.Weyl.OriginalFrozenC03TailRates

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 22000000

noncomputable section

namespace AnalysisFormalization.V03.Palatini

open Filter Metric MeasureTheory Set Matrix AnalysisFormalization.Geometry AnalysisFormalization.RicciSymbol
open ConnectionDifference ManifoldBilinear ManifoldMetric ManifoldMetricSequence MaximalChart
open UnitNullCompactness CotangentAngularExtension
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.C02 AnalysisFormalization.C03 AnalysisFormalization.C04 AnalysisFormalization.Fourier AnalysisFormalization.V06
open AnalysisFormalization.Analysis.CarlesonEmbedding (LatticeIndex)
open AnalysisFormalization.Analysis.ProjectiveNullCaps (descendingProfile descendingProfile_contDiff descendingProfile_range
  descendingProfile_eq_zero descendingProfile_eq_one)
open AnalysisFormalization.Analysis.TransportWardSymbol (inverseMatrix metricDensity)
open AnalysisFormalization.C01 (patchCenter)
open AnalysisFormalization.Microlocal.Overlap
open AnalysisFormalization.Microlocal.PhysicalDensity (OrderedPair)
open AnalysisFormalization.P01 (ProjectionSchwartzMatrix receivingCutoffFluctuation)
open AnalysisFormalization.X02.SobolevTestJet (D test_smooth)
open scoped BigOperators ComplexConjugate ContDiff ENNReal Manifold Matrix Matrix.Norms.Elementwise Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold Model ∞ M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- The original C03 tail follows from its rate-specific bound at `p = 4`. -/
theorem hasOriginalFrozenC03Tail_of_originalChartWard
    (r : Metric (M := M)) (B : Field (M := M)) (g : ℕ → Field (M := M))
    (hB : IsSmooth B) (hSig : HasLorentzSignature B) (hg : ∀ n, IsSmooth (g n))
    (hgSym : ∀ n, IsSymmetric (g n))
    (hconv : LocallyUniformlyConverges r g B) (hb : AuxiliaryAdmissibility.CompactDhBound r B g)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (A : IntrinsicAmplitudeCovariance r) (hA : HasOriginalIntrinsicAmplitude r B g hB hg hSig.isNondegenerate σ A)
    (hPair : HasOriginalReceivingLocalClassicalPairings r B g hB hg hSig.isNondegenerate σ A)
    (c₀ : M) (f : CotangentBundle M → ℝ) (hfTest : IsDegreeOneTransportTest f) (hfOdd : IsAntipodallyOdd f)
    (S : Set M) (hS : IsCompact S) (hSChart : S ⊆ (chartAt E c₀).source)
    (hSOff : ∀ p ∈ puncturedCotangent, p.proj ∉ S → f p = 0) :
    HasOriginalFrozenC03Tail B g hB hg σ c₀ f := by
  let p : ℝ := 4
  have hp : 3 < p := by norm_num [p]
  have rate := hasOriginalFrozenC03TailAtExponent_of_originalChartWard
    r B g hB hSig hg hgSym hconv hb σ hσ A hA hPair c₀ f hfTest hfOdd S hS hSChart hSOff p hp
  unfold HasOriginalFrozenC03TailAtExponent at rate
  unfold HasOriginalFrozenC03Tail
  intro c a₀ β K V hK hV hKV hConvex hVU e he hE hError Msrc Ccoeff Ccut Cp hMsrc hCcoeff hCcut hCp
  obtain ⟨Cnear, δ₀, hα, hν, hδ₀, bound⟩ :=
    rate K V hK hV hKV hConvex hVU e he hE hError Msrc Ccoeff Ccut Cp hMsrc hCcoeff hCcut hCp
  exact ⟨Cnear, frozenErrorExponent p, 2 * (p - 3) / (p - 2), δ₀, hα, hν, hδ₀, bound⟩

end AnalysisFormalization.V03.Palatini
