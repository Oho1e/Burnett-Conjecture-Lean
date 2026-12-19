module

public import AnalysisFormalization.Analysis.Microlocal.CompactJetMatrixMeasure

@[expose] public section

set_option autoImplicit false

namespace AnalysisFormalization.Microlocal.Overlap

open AnalysisFormalization.Microlocal.CompactChartMatrixMeasure (Chart)
open AnalysisFormalization.Microlocal.SmoothBaseTests (BallData)

/-- The inclusion of nested compact balls preserves both ambient phase
coordinates in a single preferred chart. -/
def sameChartBallInclusion {L K : BallData} (hLK : L.closedBall ⊆ K.closedBall) (p : Chart L) : Chart K :=
  (⟨p.1, hLK p.1.property⟩, p.2)

theorem continuous_sameChartBallInclusion {L K : BallData} (hLK : L.closedBall ⊆ K.closedBall) :
    Continuous (sameChartBallInclusion hLK) :=
  ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd

end AnalysisFormalization.Microlocal.Overlap
