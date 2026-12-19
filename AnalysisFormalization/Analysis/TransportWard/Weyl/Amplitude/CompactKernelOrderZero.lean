module

public import AnalysisFormalization.Analysis.TransportWard.Weyl.PatchFourierPhase
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace AnalysisFormalization.A03

open Filter MeasureTheory Metric Set AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.RicciSymbol
open scoped ENNReal ContDiff

/-- Actual physical action of a two-point kernel. -/
def compactKernelAction (K : E → E → ℂ) (u : SchwartzMap E ℂ) (x : E) : ℂ :=
  ∫ y : E, K x y * u y

end AnalysisFormalization.A03
