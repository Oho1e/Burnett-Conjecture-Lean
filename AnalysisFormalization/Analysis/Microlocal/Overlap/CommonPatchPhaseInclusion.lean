module

public import AnalysisFormalization.Analysis.Microlocal.Overlap.CommonPatchInputs
public import AnalysisFormalization.Analysis.Microlocal.Overlap.SameChartBallInclusion

@[expose] public section

/-! The small windows include into their respective ambient round phase spaces. -/

set_option autoImplicit false

namespace AnalysisFormalization.Microlocal.OverlapWindows.CommonCutoffPatch

open Set
open AnalysisFormalization.Geometry.ConnectionDifference
open AnalysisFormalization.Microlocal.CompactChartMatrixMeasure (Chart)
open AnalysisFormalization.Microlocal.CountableAuxiliaryCharts (CompactChartInput)
open AnalysisFormalization.Microlocal.Overlap (sameChartBallInclusion continuous_sameChartBallInclusion)
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace CoordinateSpace M]
variable {q d : CompactChartInput M} {x : CoordinateSpace}
variable (p : CommonCutoffPatch q.center d.center q.ball.closedBall d.ball.closedBall q.cutoff d.cutoff x)

def sourcePhaseInclusion : Chart p.sourceInput.ball → Chart q.ball :=
  sameChartBallInclusion (p.sourceInput_ball_subset_interior.trans interior_subset)

def targetPhaseInclusion : Chart p.targetInput.ball → Chart d.ball :=
  sameChartBallInclusion (p.targetInput_ball_subset_interior.trans interior_subset)

theorem continuous_sourcePhaseInclusion : Continuous p.sourcePhaseInclusion :=
  continuous_sameChartBallInclusion _

theorem continuous_targetPhaseInclusion : Continuous p.targetPhaseInclusion :=
  continuous_sameChartBallInclusion _

end AnalysisFormalization.Microlocal.OverlapWindows.CommonCutoffPatch
