module

public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.RadianFrequency
public import AnalysisFormalization.Analysis.H1FourierEnergy

@[expose] public section

/-! # The Fourier symbol of a coordinate derivative in radian variables -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A07

open AnalysisFormalization.A02.FrequencySplit (E radianFourier radianFourier_scaled tau)
open AnalysisFormalization.Analysis.HminusWeightedDual (fourier_pderiv)
open LineDeriv
open scoped FourierTransform

def coordinateDerivative (a : Fin 4) : SchwartzMap E ℂ →L[ℂ] SchwartzMap E ℂ :=
  lineDerivOpCLM ℂ (SchwartzMap E ℂ) (EuclideanSpace.single a (1:ℝ))

theorem radianFourier_coordinateDerivative (a : Fin 4) (f : SchwartzMap E ℂ) (p : E) :
    radianFourier (coordinateDerivative a f) p = Complex.I * (p a : ℂ) * radianFourier f p := by
  have tau_positive : 0<tau := mul_pos (by norm_num) Real.pi_pos
  have scales : tau • (tau⁻¹ • p) = p := by
    rw [smul_smul, mul_inv_cancel₀ tau_positive.ne', one_smul]
  have rescale (v : E → ℂ) : 𝓕 v (tau⁻¹ • p) = radianFourier v p := by
    rw [← radianFourier_scaled, scales]
  have derivative : coordinateDerivative a f = ∂_{EuclideanSpace.single a (1:ℝ)} f := rfl
  rw [← rescale (coordinateDerivative a f), derivative, fourier_pderiv, EuclideanSpace.inner_single_right]
  simp only [one_mul, conj_trivial, rescale, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have cast_tau : (2 : ℂ) * (Real.pi : ℂ) = (tau : ℂ) := by norm_num [tau]
  have inverse : (tau : ℂ) * ((tau⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ tau_positive.ne', Complex.ofReal_one]
  rw [cast_tau]
  calc
    _ = ((tau : ℂ) * ((tau⁻¹ : ℝ) : ℂ)) * (Complex.I * (p a : ℂ) * radianFourier f p) := by ac_rfl
    _ = _ := by rw [inverse, one_mul]

end AnalysisFormalization.A07
