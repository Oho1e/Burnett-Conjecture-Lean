module

public import AnalysisFormalization.Analysis.Microlocal.Overlap.AmbientPlateauEntryMeasures
public import AnalysisFormalization.Analysis.Microlocal.Overlap.InverseEntryToVector
public import AnalysisFormalization.Geometry.AuxiliaryAdmissibility

@[expose] public section

/-! Consume the original-sequence overlap theorem as an ordered measure identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace AnalysisFormalization.Microlocal.Overlap

open MeasureTheory Set
open AnalysisFormalization.Geometry ConnectionDifference ManifoldBilinear ManifoldMetric ManifoldMetricSequence
open AnalysisFormalization.F05.ChartVolumeAmplitude (originalGradient_volumeWeightedL2)
open AnalysisFormalization.Microlocal.AngularDyadicKernel (E)
open AnalysisFormalization.F05.OverlapCovectors
  (roundOverlap measurableSet_roundOverlap continuous_roundOverlapTransition)
open AnalysisFormalization.Microlocal.CompactChartMatrixMeasure (Chart)
open AnalysisFormalization.Microlocal.CountableAuxiliaryCharts (CompactChartInput RepresentsCompactJetPairings)
open AnalysisFormalization.Microlocal.CurlDensity (JetSlot)
open AnalysisFormalization.Microlocal.MatrixMeasureAssembly (traceMeasure)
open AnalysisFormalization.Microlocal.MatrixTraceDensity (density)
open AnalysisFormalization.Microlocal.OverlapWindows (CommonCutoffPatch)
open AnalysisFormalization.F05.OverlapCovariantGradient (overlapJetCoefficient)
open scoped BigOperators ComplexConjugate ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace CoordinateSpace M] [IsManifold Model ∞ M]
variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- Both original ambient chart witnesses stay fixed on the same subsequence.
The local ordered entry measures transport across the genuine round phase map. -/
theorem original_commonPatch_normalized_roundJetMeasure
    (r : Metric (M := M)) (B : Field (M := M)) (g : ℕ → Field (M := M))
    (hB : IsSmooth B) (hg : ∀ n, IsSmooth (g n)) (hnB : IsNondegenerate B)
    (hconv : LocallyUniformlyConverges r g B) (hbnd : AuxiliaryAdmissibility.CompactDhBound r B g)
    (q d : CompactChartInput M) (x : CoordinateSpace)
    (p : CommonCutoffPatch q.center d.center q.ball.closedBall d.ball.closedBall q.cutoff d.cutoff x)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (νq : (JetSlot → ℂ) → Measure (Chart q.ball)) (hfq : ∀ v, IsFiniteMeasure (νq v))
    (νd : (JetSlot → ℂ) → Measure (Chart d.ball)) (hfd : ∀ v, IsFiniteMeasure (νd v))
    (hRq : RepresentsCompactJetPairings q.ball
      (originalGradient_volumeWeightedL2 B g hB hg hnB q.center q.cutoff
        (q.cutoff_support.trans q.ball_in_chart)) σ νq hfq)
    (hRd : RepresentsCompactJetPairings d.ball
      (originalGradient_volumeWeightedL2 B g hB hg hnB d.center d.cutoff
        (d.cutoff_support.trans d.ball_in_chart)) σ νd hfd) (i j : JetSlot) :
    ((sourcePlateauTrace p νq).withDensityᵥ
        (fun z => sourceNormalizedDensity p νq hfq i j z.1)).map (transportedRoundPoint q d) =
      ((traceMeasure νd).restrict p.targetPhasePlateau).withDensityᵥ
        (targetTransformedDensity p νd hfd i j) := by
  apply normalizedEntryMeasure_of_inverseCutoffBorel q d x p νq hfq νd hfd i j
  intro S hS
  exact commonPatch_normalized_ambientEntryMeasures r B g hB hg hnB hconv hbnd
    q d x p σ hσ νq hfq νd hfd hRq hRd S hS i j

end AnalysisFormalization.Microlocal.Overlap
