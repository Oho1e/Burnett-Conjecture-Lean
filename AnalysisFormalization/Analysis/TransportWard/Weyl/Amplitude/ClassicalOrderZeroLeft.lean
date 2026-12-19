module

public import AnalysisFormalization.Analysis.TransportWard.Weyl.Amplitude.CompactBaseFourierModes

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace AnalysisFormalization.A03

open Filter MeasureTheory Metric Set Finset
open AnalysisFormalization.A02.FrequencySplit (E)
open scoped ContDiff ENNReal Topology BigOperators

/-- Order-zero bounds in a fixed chart for mixed spatial and frequency derivatives. -/
structure RadianOrderZeroSymbolSeminorms (r : E → E → ℂ) : Prop where
  jets : CompactBaseFrequencyJets r univ
  estimate : ∀ n m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
    (1+‖ξ‖)^n * ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (r y) ξ) x‖ ≤ C

end AnalysisFormalization.A03
