module

public import AnalysisFormalization.Algebra.RicciSymbol

@[expose] public section

/-! # Real contractions for two covariant tensors -/

noncomputable section

namespace AnalysisFormalization.RicciSymbol

open scoped BigOperators

def IsSymmetricTensor (k : Tensor2) : Prop :=
  ∀ a b, k a b = k b a

/-- Contract both covariant indices against the inverse metric. -/
def tensorPairing (gInv k l : Tensor2) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, gInv a c * gInv b d * k a b * l c d

/-- Contract the raised second index against the first index of the second factor. -/
def tensorSquare (gInv k : Tensor2) (b c : Index) : ℝ :=
  ∑ a, raiseSecond gInv k b a * k a c

/-- The contraction with its trace contribution subtracted. -/
def physicalPairing (gInv k l : Tensor2) : ℝ :=
  tensorPairing gInv k l - metricTrace gInv k * metricTrace gInv l / 2

end AnalysisFormalization.RicciSymbol
