module

public import AnalysisFormalization.Analysis.CubicEnergy.FourierPairing

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open scoped FourierTransform

/-- Multiply in the frequency variable and transform back to physical space. -/
def orderOneAction (b : E → ℝ) (v : SchwartzMap E ℂ) : E → ℂ :=
  𝓕⁻ (fun ξ => (b ξ : ℂ) * 𝓕 (v : E → ℂ) ξ)

/-- In the bilinear pairing the third Fourier factor is evaluated at the negative sum. -/
def bilinearFourierWeight (a : Joint → ℝ) (f v w : SchwartzMap E ℂ) (p : Joint) : ℂ :=
  (a p : ℂ) * 𝓕 (f : E → ℂ) p.1 * 𝓕 (v : E → ℂ) p.2 * 𝓕 (w : E → ℂ) (-(p.1 + p.2))

end AnalysisFormalization.A02.FrequencySplit
