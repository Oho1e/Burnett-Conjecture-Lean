module

public import AnalysisFormalization.Geometry.Causality.CausalVolumeTimeOnPaths
public import AnalysisFormalization.Geometry.Cotangent.CausalPulse.CanonicalOrbitCompleteness

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Geometry.CausalOrbitPulse

open scoped ContDiff Manifold
open AnalysisFormalization.Geometry.ConnectionDifference AnalysisFormalization.Geometry.ManifoldMetric
open AnalysisFormalization.Geometry.ManifoldBilinear AnalysisFormalization.Geometry.FiniteCausalVolume

variable {M : Type*} [TopologicalSpace M] [ChartedSpace CoordinateSpace M]
  [IsManifold Model ∞ M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]

/-- Compact causal diamonds and strong causality give one continuous
time with full range on every actual maximal punctured null trajectory. -/
theorem exists_completeNullTime_of_chartGlobalHyperbolicity
    (g : Field (M := M)) (hg : IsSmooth g) (hL : HasLorentzSignature g)
    (o : TimeOrientation g) (hGH : ChartGlobalHyperbolicity o) :
    ∃ T : M → ℝ, Continuous T ∧ HasCompleteNullTime T g hg hL.isNondegenerate hL.isSymmetric := by
  obtain ⟨T, hT, hPath⟩ := exists_continuous_completeCausalVolumeTime hg hL o hGH
  exact ⟨T, hT, hasCompleteNullTime_of_complete_regular_causal_paths g hg hL T hPath⟩

end AnalysisFormalization.Geometry.CausalOrbitPulse
