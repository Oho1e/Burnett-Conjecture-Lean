module

public import AnalysisFormalization.Analysis.Fourier.SchwartzTail

@[expose] public section

noncomputable section

namespace AnalysisFormalization.Fourier

open MeasureTheory Complex
open scoped FourierTransform RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem fourier_conj_eq_conj_inverse (f : V → ℂ) (ξ : V) :
    𝓕 (fun x => conj (f x)) ξ = conj (𝓕⁻ f ξ) := by
  rw [Real.fourier_eq', Real.fourierInv_eq', ← integral_conj]
  refine integral_congr_ae <| Filter.Eventually.of_forall fun x => ?_
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  push_cast
  ring

theorem fourier_integral_pairing (f g : V → ℂ)
    (hf : Integrable f (volume : Measure V)) (hg : Integrable g volume) :
    (∫ ξ, 𝓕 f ξ * g ξ) = ∫ x, f x * 𝓕 g x := by
  simpa only [FourierTransform.fourier, Real.instFourierTransform, flip_innerₗ, smul_eq_mul] using
    VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ V) Real.continuous_fourierChar continuous_inner hf hg

/-- Parseval's identity with the real Fourier integral on complex Schwartz functions. -/
theorem schwartz_parseval (f : SchwartzMap V ℂ) :
    (∫ ξ, ‖𝓕 (f : V → ℂ) ξ‖^2) = ∫ x, ‖f x‖^2 := by
  simpa only [SchwartzMap.fourier_coe] using SchwartzMap.integral_norm_sq_fourier f

end AnalysisFormalization.Fourier
