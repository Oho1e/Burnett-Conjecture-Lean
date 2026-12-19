module

public import AnalysisFormalization.Analysis.Microlocal.Overlap.SameChartBallInclusion
public import AnalysisFormalization.Analysis.Microlocal.CompactChartInput
public import AnalysisFormalization.Analysis.Microlocal.RationalAngularDensity

@[expose] public section

set_option autoImplicit false

namespace AnalysisFormalization.Microlocal.Overlap

open MeasureTheory Set
open AnalysisFormalization.Microlocal.CompactChartMatrixMeasure (Chart)
open AnalysisFormalization.Microlocal.SmoothBaseTests (BallData)

/-- Inclusion of nested compact phase windows preserves Borel sets in both
directions between the smaller window and its image. -/
theorem measurableEmbedding_sameChartBallInclusion
    {L K : BallData} (hLK : L.closedBall ⊆ K.closedBall) :
    MeasurableEmbedding (sameChartBallInclusion hLK) := by
  let f : L.Point → K.Point := Subtype.map id (fun _ hz => hLK hz)
  have hf : Function.Injective f := Subtype.map_injective _ Function.injective_id
  have hi : Function.Injective (sameChartBallInclusion hLK) := hf.prodMap Function.injective_id
  exact ((continuous_sameChartBallInclusion hLK).isClosedEmbedding hi).measurableEmbedding

end AnalysisFormalization.Microlocal.Overlap
