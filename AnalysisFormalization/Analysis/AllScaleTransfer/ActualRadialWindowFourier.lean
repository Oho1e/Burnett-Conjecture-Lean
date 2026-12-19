module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.JointDyadicWindows
public import AnalysisFormalization.Analysis.AllScaleTransfer.RadianTrilinearChange

@[expose] public section

/-! # Fourier representation of the separated trilinear windows -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

namespace AnalysisFormalization.A05

open FourierTransform MeasureTheory
open AnalysisFormalization.Analysis.ShiftedFourierWindow
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.Analysis.CapFourier (radianTrilinearForm radianTrilinearWeight)
open scoped FourierTransform RealInnerProductSpace

def ActualRadialWindowFourierAux.phase (t : ℝ) : ℂ := Complex.exp ((↑(tau * t) : ℂ) * Complex.I)

open ActualRadialWindowFourierAux

private theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (tau * t)

private theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  simp only [phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

def ActualRadialWindowFourierAux.shiftedProfile (a : SchwartzMap E ℂ) (s : ℝ) (q ξ : E) : ℂ :=
  phase (inner ℝ (s • ξ) q) * a (s • ξ)

/-- Two modulated windows and one unmodulated window, in radian frequencies. -/
def radianSeparatedWindowSymbol (a b d : SchwartzMap E ℂ) (t u v : ℝ)
    (q r : E) (p : Joint) : ℂ :=
  let ξ := tau⁻¹ • p.1
  let η := tau⁻¹ • p.2
  shiftedProfile a t q ξ * shiftedProfile b u r η * d (v • (-(ξ + η)))

private theorem integrable_profile_fourier (a f : SchwartzMap E ℂ) (s : ℝ) (q : E) :
    Integrable (fun ξ => shiftedProfile a s q ξ * 𝓕 (f : E → ℂ) ξ) := by
  have profile_continuous : Continuous (shiftedProfile a s q) := by
    unfold shiftedProfile phase
    fun_prop
  have profile_bounded (ξ : E) : ‖shiftedProfile a s q ξ‖ ≤ SchwartzMap.seminorm ℝ 0 0 a := by
    rw [shiftedProfile, norm_mul, phase_norm, one_mul]
    exact a.norm_le_seminorm ℝ _
  exact (𝓕 f : SchwartzMap E ℂ).integrable.bdd_mul
    profile_continuous.aestronglyMeasurable (Filter.Eventually.of_forall profile_bounded)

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

/-- The integral of the three spatial windows has the retained third frequency
`-(p.1 + p.2)` in the normalized trilinear form. -/
theorem shiftedWindowProduct_radianTrilinear
    (a b d f g h : SchwartzMap E ℂ) (t u v : ℝ) (hv : 0 < v) (q r : E) :
    (∫ x, shiftedWindowOperator a f t q x * shiftedWindowOperator b g u r x *
      shiftedWindowOperator d h v 0 x) =
      radianTrilinearForm (radianSeparatedWindowSymbol a b d t u v q r) f g h := by
  let H := windowTest d h v
  let A (ξ : E) := shiftedProfile a t q ξ * 𝓕 (f : E → ℂ) ξ
  let B (η : E) := shiftedProfile b u r η * 𝓕 (g : E → ℂ) η
  let weight (p : Joint) := A p.1 * B p.2
  let wave (x : E) (p : Joint) := phase (inner ℝ p.1 x + inner ℝ p.2 x)
  let integrand (x : E) (p : Joint) := weight p * (wave x p * H x)
  have integrable_weight : Integrable weight := by
    rw [Measure.volume_eq_prod E E]
    exact (integrable_profile_fourier a f t q).mul_prod
      (integrable_profile_fourier b g u r)
  have continuous_integrand : Continuous (Function.uncurry integrand) := by
    have hf : Continuous (𝓕 (f : E → ℂ)) := (𝓕 f : SchwartzMap E ℂ).continuous
    have hg : Continuous (𝓕 (g : E → ℂ)) := (𝓕 g : SchwartzMap E ℂ).continuous
    change Continuous (fun z : E × Joint =>
      (A z.2.1 * B z.2.2) * (wave z.1 z.2 * H z.1))
    dsimp only [A, B, wave, shiftedProfile, phase]
    fun_prop
  have integrable_product : Integrable (Function.uncurry integrand)
      ((volume : Measure E).prod volume) := by
    refine (H.integrable.norm.mul_prod integrable_weight.norm).mono'
      continuous_integrand.aestronglyMeasurable ?_
    filter_upwards with z
    change ‖weight z.2 * (wave z.1 z.2 * H z.1)‖ ≤ ‖H z.1‖ * ‖weight z.2‖
    simp only [wave, norm_mul, phase_norm, one_mul]
    exact le_of_eq (mul_comm _ _)
  have unmodulated (x : E) : shiftedWindowOperator d h v 0 x = H x := by
    simpa only [H, neg_zero, zero_div, smul_zero, sub_zero] using
      (windowTest_translate d h v 0 hv x (0 : E)).symm
  have expanded (c k : SchwartzMap E ℂ) (s : ℝ) (y x : E) :
      shiftedWindowOperator c k s y x =
        ∫ ξ, phase (inner ℝ ξ x) * (shiftedProfile c s y ξ * 𝓕 (k : E → ℂ) ξ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    change phase _ * phase _ * c _ * 𝓕 (k : E → ℂ) ξ =
      phase _ * (shiftedProfile c s y ξ * 𝓕 (k : E → ℂ) ξ)
    simp only [shiftedProfile, mul_assoc]
  have spatial_product (x : E) :
      shiftedWindowOperator a f t q x * shiftedWindowOperator b g u r x *
        shiftedWindowOperator d h v 0 x = ∫ p, integrand x p := by
    rw [expanded a f t q, expanded b g u r, unmodulated,
      ← integral_prod_mul (fun ξ => phase (inner ℝ ξ x) * A ξ) (fun η => phase (inner ℝ η x) * B η),
      ← integral_mul_const, ← Measure.volume_eq_prod E E]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [integrand, weight, wave, phase_add]
    ring
  have fourier_third (p : Joint) :
      (∫ x, wave x p * H x) = 𝓕 (H : E → ℂ) (-(p.1 + p.2)) := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [wave, phase, inner_neg_right, inner_add_right, real_inner_comm x p.1,
      real_inner_comm x p.2, smul_eq_mul, neg_mul, mul_neg, neg_neg]
  have htau : tau ≠ 0 := (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
  simp_rw [spatial_product]
  rw [integral_integral_swap integrable_product, radianForm_eq_rescaled]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  change (∫ x, weight p * (wave x p * H x)) = _
  rw [integral_const_mul, fourier_third, windowTest_fourier]
  simp only [weight, A, B, radianSeparatedWindowSymbol, Prod.smul_fst, Prod.smul_snd, smul_smul,
    inv_mul_cancel₀ htau, one_smul]
  ring

end AnalysisFormalization.A05
