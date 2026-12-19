module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.BlockMultiplier

@[expose] public section

/-! # Fourier representation of a dilated bilinear convolution block -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace ContDiff

private def wave (t : ℝ) : ℂ := (Real.fourierChar t : ℂ)

private theorem wave_exp (t : ℝ) : wave t = Complex.exp ((↑(2*Real.pi*t) : ℂ)*Complex.I) :=
  Real.fourierChar_apply t

private theorem wave_norm (t : ℝ) : ‖wave t‖ = 1 := Circle.norm_coe _

private theorem wave_continuous : Continuous wave := continuous_subtype_val.comp Real.continuous_fourierChar

private theorem wave_add (a b : ℝ) : wave (a+b) = wave a * wave b := by
  unfold wave
  rw [Real.fourierChar.map_add_eq_mul, Circle.coe_mul]

private theorem reconstruct (f : SchwartzMap E ℂ) (x : E) :
    (∫ η, wave (inner ℝ η x) * (𝓕 f) η) = f x := by
  have inversion := congrFun (f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable) x
  simpa only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, wave, SchwartzMap.fourier_coe] using inversion

private def carrier (f v : SchwartzMap E ℂ) (x : E) (p : Joint) : ℂ :=
  wave (inner ℝ p.1 x + inner ℝ p.2 x) * ((𝓕 f) p.1 * (𝓕 v) p.2)

private def modulation (s : ℝ) (y p : Joint) : ℂ :=
  wave (-(inner ℝ (s • y.1) p.1 + inner ℝ (s • y.2) p.2))

private theorem translated_pair (f v : SchwartzMap E ℂ) (x : E) (s : ℝ) (y : Joint) :
    (∫ p, modulation s y p * carrier f v x p) = f (x-s • y.1) * v (x-s • y.2) := by
  rw [← reconstruct f, ← reconstruct v, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [modulation, carrier, inner_sub_right]
  rw [← mul_assoc, ← wave_add]
  have phase_eq : -(inner ℝ (s • y.1) p.1 + inner ℝ (s • y.2) p.2) + (inner ℝ p.1 x + inner ℝ p.2 x) =
      (inner ℝ p.1 x - inner ℝ p.1 (s • y.1)) + (inner ℝ p.2 x - inner ℝ p.2 (s • y.2)) := by
    have swap₁ : inner ℝ (s • y.1) p.1 = inner ℝ p.1 (s • y.1) := real_inner_comm _ _
    have swap₂ : inner ℝ (s • y.2) p.2 = inner ℝ p.2 (s • y.2) := real_inner_comm _ _
    rw [swap₁, swap₂]
    ring
  rw [phase_eq, wave_add]
  ring

private theorem mixed_integrable (a : Joint → ℂ) (ha : HasCompactSupport a) (hs : ContDiff ℝ ∞ a)
    (s : ℝ) (f v : SchwartzMap E ℂ) (x : E) :
    Integrable (Function.uncurry (fun (y p : Joint) => (modulation s y p * blockKernel a y) * carrier f v x p))
      ((volume : Measure Joint).prod volume) := by
  obtain ⟨integrable_kernel, continuous_kernel⟩ := blockKernel_integrable a ha hs
  have integrable_spectra : Integrable (fun p : Joint => (𝓕 f) p.1 * (𝓕 v) p.2) :=
    (𝓕 f).integrable.mul_prod (𝓕 v).integrable
  have continuous_modulation : Continuous (fun q : Joint × Joint => modulation s q.1 q.2) := by
    unfold modulation
    apply wave_continuous.comp
    fun_prop
  have continuous_carrier : Continuous (carrier f v x) := by
    unfold carrier
    exact (wave_continuous.comp (by fun_prop)).mul
      (((𝓕 f).continuous.comp continuous_fst).mul ((𝓕 v).continuous.comp continuous_snd))
  refine (integrable_kernel.norm.mul_prod integrable_spectra.norm).mono'
    ((continuous_modulation.mul (continuous_kernel.comp continuous_fst)).mul
      (continuous_carrier.comp continuous_snd)).aestronglyMeasurable ?_
  filter_upwards with q
  rcases q with ⟨y,p⟩
  simp only [Function.uncurry_apply_pair, modulation, carrier, norm_mul, wave_norm, one_mul, le_refl]

theorem block_operator_fourier (a : Joint → ℂ) (ha : HasCompactSupport a) (hs : ContDiff ℝ ∞ a)
    (s : ℝ) (f v : SchwartzMap E ℂ) (x : E) :
    (∫ y : Joint, blockKernel a y * (f (x-s • y.1)*v (x-s • y.2))) =
    ∫ p : Joint, a (s • p) * (Complex.exp ((↑(2*Real.pi*(inner ℝ p.1 x + inner ℝ p.2 x)) : ℂ)*Complex.I)
      * (𝓕 (f : E → ℂ) p.1 * 𝓕 (v : E → ℂ) p.2)) := by
  let integrand (y p : Joint) := (modulation s y p * blockKernel a y) * carrier f v x p
  have physical (y : Joint) : blockKernel a y * (f (x-s • y.1)*v (x-s • y.2)) = ∫ p, integrand y p := by
    rw [← translated_pair f v x s y, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    dsimp only [integrand]
    ring
  have frequency (p : Joint) : (∫ y, integrand y p) = a (s • p) * carrier f v x p := by
    rw [← blockKernel_multiplier a ha hs s p, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    simp only [integrand, modulation, wave_exp, mul_neg, neg_mul]
  have carrier_eq (p : Joint) : carrier f v x p =
      Complex.exp ((↑(2*Real.pi*(inner ℝ p.1 x + inner ℝ p.2 x)) : ℂ)*Complex.I)
        * (𝓕 (f : E → ℂ) p.1 * 𝓕 (v : E → ℂ) p.2) := by
    simp only [carrier, wave_exp, SchwartzMap.fourier_coe]
  calc
    _ = ∫ y, ∫ p, integrand y p := integral_congr_ae (Filter.Eventually.of_forall physical)
    _ = ∫ p, ∫ y, integrand y p := integral_integral_swap (mixed_integrable a ha hs s f v x)
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun p => (frequency p).trans (congrArg _ (carrier_eq p)))

end AnalysisFormalization.A02.FrequencySplit
