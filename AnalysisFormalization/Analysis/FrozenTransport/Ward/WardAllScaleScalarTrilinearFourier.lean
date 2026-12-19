module

public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualRadialWindowFourier
public import AnalysisFormalization.Analysis.CubicEnergy.CompleteEnergy.RadianOrderOnePairing

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

noncomputable section

namespace AnalysisFormalization.C02

open MeasureTheory AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.Analysis.CapFourier
open AnalysisFormalization.Microlocal.AngularCommutator (fourier_mul_inverse_eq_integral)
open scoped FourierTransform RealInnerProductSpace

private theorem radianForm_eq_rescaled (m : Joint → ℂ) (f g h : SchwartzMap E ℂ) :
    radianTrilinearForm m f g h =
      ∫ p : Joint, m (tau • p) * (𝓕 (f : E → ℂ) p.1 * 𝓕 (g : E → ℂ) p.2) *
        𝓕 (h : E → ℂ) (-(p.1 + p.2)) := by
  let := jointVolume_haar
  have dimE : Module.finrank ℝ E = 4 := finrank_euclideanSpace_fin
  have dimJoint : Module.finrank ℝ Joint = 8 := by rw [Module.finrank_prod, dimE]
  have radius_pos : 0 < tau := mul_pos (by norm_num) Real.pi_pos
  have changeFreq := Measure.integral_comp_smul_of_nonneg (volume : Measure Joint)
    (radianTrilinearWeight m f g h) tau (hR := radius_pos.le)
  rw [dimJoint] at changeFreq
  rw [radianTrilinearForm, ← changeFreq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [radianTrilinearWeight, radianWeight, Complex.ofReal_one, one_mul, Prod.smul_fst,
    Prod.smul_snd, ← smul_add, ← smul_neg, radianFourier_scaled, mul_assoc]

/-- The frequency formula for one inverse-transform factor and two
Schwartz factors uses their actual signed third frequency. -/
private theorem wardInverseFourier_mul_two (F : E → ℂ) (hF : Integrable F)
    (g h : SchwartzMap E ℂ) :
    (∫ x, (𝓕⁻ F) x * g x * h x) =
      ∫ p : Joint, (F p.1 * 𝓕 (g : E → ℂ) p.2) * 𝓕 (h : E → ℂ) (-(p.1+p.2)) := by
  let G := SchwartzMap.fourierTransformCLM ℂ g
  let H := SchwartzMap.fourierTransformCLM ℂ h
  let B : E → ℂ := fun x => h x * g x
  let I : E → ℂ := 𝓕⁻ F
  let K (p : Joint) : ℂ := (F p.1 * G p.2) * H (-(p.1 + p.2))
  have hInv : (𝓕⁻ (G : E → ℂ)) = (g : E → ℂ) :=
    g.continuous.fourierInv_fourier_eq g.integrable G.integrable
  have hB : Integrable B :=
    g.integrable.bdd_mul h.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (h.norm_le_seminorm ℝ))
  have hConv (ξ : E) : 𝓕 B ξ = ∫ q, H (ξ-q) * G q := by
    have hc := fourier_mul_inverse_eq_integral (h : E → ℂ) (G : E → ℂ) h.integrable G.integrable ξ
    rw [hInv] at hc
    exact hc
  have hProd : Integrable K ((volume : Measure E).prod volume) := by
    have hH : Continuous (fun p : Joint => H (-(p.1+p.2))) :=
      H.continuous.comp (continuous_fst.add continuous_snd).neg
    have hFG : Integrable (fun p : Joint => F p.1 * G p.2) ((volume : Measure E).prod volume) :=
      hF.mul_prod G.integrable
    exact hFG.mul_bdd hH.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => H.norm_le_seminorm ℝ (-(p.1 + p.2)))
  have hZero :
      (∫ x : E, I x * g x * h x) = 𝓕 (fun x : E => B x * I x) (0 : E) := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with x
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    change I x * g x * h x = (h x * g x) * I x
    rw [mul_comm (h x) (g x), mul_comm (g x * h x) (I x), ← mul_assoc]
  have hConvZero :
      𝓕 (fun x : E => B x * I x) (0 : E) = ∫ p : E, 𝓕 B ((0 : E) - p) * F p :=
    fourier_mul_inverse_eq_integral B F hB hF (0 : E)
  have hIter :
      (∫ p : E, 𝓕 B ((0 : E) - p) * F p) = ∫ p : E, ∫ q : E, K (p, q) := by
    apply integral_congr_ae
    filter_upwards with p
    rw [hConv, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with q
    change H ((0 : E) - p - q) * G q * F p = (F p * G q) * H (-(p + q))
    have he : (0 : E) - p - q = -(p + q) := by abel
    rw [he]
    ac_rfl
  have hFinish : (∫ p : E, ∫ q : E, K (p, q)) = ∫ p : Joint, K p := by
    rw [Measure.volume_eq_prod E E]
    exact (integral_prod K hProd).symm
  exact hZero.trans (hConvZero.trans (hIter.trans hFinish))

/-- The scalar order-one action tested against two Schwartz factors
uses radian Fourier normalization in both frequency variables. -/
theorem wardRadianAction_mul_two_eq_trilinearForm {b : E → ℝ}
    (f g h : SchwartzMap E ℂ) (hf : Integrable (radianActionSpectrum b f)) :
    (∫ x, radianAction b f x * g x * h x) =
      radianTrilinearForm (fun x => (b x.1 : ℂ)) f g h := by
  rw [← radianActionSpectrum_inverse, wardInverseFourier_mul_two _ hf g h, radianForm_eq_rescaled]
  apply integral_congr_ae
  filter_upwards with p
  change ((b (tau • p.1) : ℂ) * 𝓕 (f : E → ℂ) p.1 * 𝓕 (g : E → ℂ) p.2) *
      𝓕 (h : E → ℂ) (-(p.1+p.2)) =
    (b (tau • p.1) : ℂ) * (𝓕 (f : E → ℂ) p.1 * 𝓕 (g : E → ℂ) p.2) *
      𝓕 (h : E → ℂ) (-(p.1+p.2))
  ring

end AnalysisFormalization.C02
