module

public import Mathlib.Analysis.Fourier.FourierTransform

@[expose] public section

/-! # Translation in frequency by modulation -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Fourier

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def modulate (k : V) (f : V → ℂ) (x : V) : ℂ :=
  Real.fourierChar ⟪x, k⟫ • f x

theorem fourier_modulate (k : V) (f : V → ℂ) (ξ : V) :
    𝓕 (modulate k f) ξ = 𝓕 f (ξ - k) := by
  simp only [Real.fourier_eq, modulate, Circle.smul_def, smul_eq_mul]
  apply integral_congr_ae
  filter_upwards with x
  have phase : -⟪x, ξ⟫ + ⟪x, k⟫ = -⟪x, ξ - k⟫ := by rw [inner_sub_right]; ring
  rw [← mul_assoc, ← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul, phase]

end AnalysisFormalization.Fourier
