module

public import AnalysisFormalization.Analysis.ShiftedFourierWindow.SchwartzMaximal

@[expose] public section

/-! # The physical kernel of a shifted Fourier window -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.ShiftedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory FourierTransform
open scoped ENNReal FourierTransform RealInnerProductSpace

def LowPassFourierAux.kernelPhase (t : ℝ) : ℂ := Complex.exp ((↑(2*Real.pi*t) : ℂ)*Complex.I)

open LowPassFourierAux

private theorem kernelPhase_norm (t : ℝ) : ‖kernelPhase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

private theorem kernelPhase_add (a b : ℝ) : kernelPhase (a+b) = kernelPhase a * kernelPhase b := by
  unfold kernelPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Dilate the reference symbol and apply its modulation at the same scale. -/
def shiftedWindowOperator (a f : SchwartzMap Space ℂ) (s : ℝ) (q x : Space) : ℂ :=
  ∫ ξ : Space, (kernelPhase (inner ℝ ξ x) * kernelPhase (inner ℝ (s • ξ) q) * a (s • ξ)) *
    𝓕 (f : Space → ℂ) ξ

private theorem scaled_window_kernel (a : SchwartzMap Space ℂ) (s : ℝ) (hs : 0<s) (u q : Space) :
    (s^4)⁻¹ • ((fourierCLE ℂ (SchwartzMap Space ℂ)).symm a) (s⁻¹ • u + q) =
    ∫ ξ : Space, kernelPhase (inner ℝ ξ u) * kernelPhase (inner ℝ (s • ξ) q) * a (s • ξ) := by
  let z := s⁻¹ • u + q
  let integrand (η : Space) := kernelPhase (inner ℝ η z) * a η
  have inversion : (∫ η, integrand η) = ((fourierCLE ℂ (SchwartzMap Space ℂ)).symm a) z := by
    have inverse_coe : ((fourierCLE ℂ (SchwartzMap Space ℂ)).symm a : Space → ℂ) = 𝓕⁻ (a : Space → ℂ) :=
      SchwartzMap.fourierInv_coe a
    simp only [inverse_coe, Real.fourierInv_eq', smul_eq_mul, kernelPhase, integrand]
  have scaled := Measure.integral_comp_smul_of_nonneg volume integrand s (hR := hs.le)
  rw [show Module.finrank ℝ Space = 4 from finrank_euclideanSpace_fin, inversion] at scaled
  change (s^4)⁻¹ • ((fourierCLE ℂ (SchwartzMap Space ℂ)).symm a) z = _
  rw [← scaled]
  apply integral_congr_ae
  filter_upwards with ξ
  dsimp only [integrand, z]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_left, ← mul_assoc,
    inv_mul_cancel₀ hs.ne', one_mul, kernelPhase_add]

theorem shifted_window_physical (a f : SchwartzMap Space ℂ) (s : ℝ) (hs : 0<s) (q x : Space) :
    shiftedWindowOperator a f s q x =
    ∫ y : Space, ((s^4)⁻¹ • ((fourierCLE ℂ (SchwartzMap Space ℂ)).symm a) (s⁻¹ • (x-y)+q)) * f y := by
  let symbol (ξ : Space) := kernelPhase (inner ℝ ξ x) * kernelPhase (inner ℝ (s • ξ) q) * a (s • ξ)
  let integrand (y ξ : Space) := symbol ξ * (kernelPhase (-inner ℝ y ξ) * f y)
  have continuous_integrand : Continuous (Function.uncurry integrand) := by
    change Continuous (fun p : Space × Space => kernelPhase (inner ℝ p.2 x) * kernelPhase (inner ℝ (s • p.2) q) *
      a (s • p.2) * (kernelPhase (-inner ℝ p.1 p.2) * f p.1))
    unfold kernelPhase
    fun_prop
  have integrable_product : Integrable (Function.uncurry integrand) ((volume : Measure Space).prod volume) := by
    apply (f.integrable.norm.mul_prod (a.integrable.comp_smul hs.ne').norm).mono'
      continuous_integrand.aestronglyMeasurable
    filter_upwards with p
    rcases p with ⟨y, ξ⟩
    simp only [Function.uncurry_apply_pair, integrand, symbol, norm_mul, kernelPhase_norm, one_mul]
    exact le_of_eq (mul_comm _ _)
  have frequency (ξ : Space) : symbol ξ * 𝓕 (f : Space → ℂ) ξ = ∫ y, integrand y ξ := by
    rw [Real.fourier_eq', ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [integrand, kernelPhase, smul_eq_mul, mul_neg, neg_mul]
  have physical (y : Space) :
      ((s^4)⁻¹ • ((fourierCLE ℂ (SchwartzMap Space ℂ)).symm a) (s⁻¹ • (x-y)+q)) * f y =
        ∫ ξ, integrand y ξ := by
    rw [scaled_window_kernel a s hs, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [inner_sub_right, real_inner_comm y ξ, sub_eq_add_neg, kernelPhase_add]
    dsimp only [integrand, symbol]
    ring
  change (∫ ξ, symbol ξ * 𝓕 (f : Space → ℂ) ξ) = _
  simp_rw [frequency, physical]
  exact (integral_integral_swap integrable_product).symm

end AnalysisFormalization.Analysis.ShiftedFourierWindow
