module

public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.CMBilinearDualInputs

@[expose] public section

/-! # The physical pairing for integrable input spectra -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open Filter MeasureTheory
open scoped FourierTransform RealInnerProductSpace

theorem jointSpectralBilinear_pairing (m : Joint → ℝ) (hm : Measurable m)
    {D : ℝ} (hD : ∀ y, ‖m y‖ ≤ D) (F G : E → ℂ)
    (hF : Integrable F) (hG : Integrable G) (h : SchwartzMap E ℂ) :
    Integrable (fun x => jointSpectralBilinear m F G x * h x) ∧
      Integrable (fun y : Joint => (m y : ℂ) * F y.1 * G y.2 * 𝓕 (h : E → ℂ) (-(y.1 + y.2))) ∧
      (∫ x, jointSpectralBilinear m F G x * h x) =
        ∫ y : Joint, (m y : ℂ) * F y.1 * G y.2 * 𝓕 (h : E → ℂ) (-(y.1 + y.2)) := by
  let amplitude (y : Joint) := (m y : ℂ) * (F y.1 * G y.2)
  let phase (x : E) (y : Joint) :=
    Complex.exp ((↑(2 * Real.pi * (inner ℝ y.1 x + inner ℝ y.2 x)) : ℂ) * Complex.I)
  let H : SchwartzMap E ℂ := 𝓕 h
  have amplitude_integrable : Integrable amplitude :=
    (hF.mul_prod hG).bdd_mul (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        simpa only [Function.comp_apply, Complex.norm_real] using hD y)
  have phase_norm (x : E) (y : Joint) : ‖phase x y‖ = 1 := by simp [phase, Complex.norm_exp]
  let integrand (x : E) (y : Joint) := amplitude y * (phase x y * h x)
  have integrable_pair : Integrable (Function.uncurry integrand) ((volume : Measure E).prod volume) := by
    have phase_continuous : Continuous (fun z : E × Joint => phase z.1 z.2) := by
      dsimp only [phase]
      fun_prop
    have amplitude_measurable : AEStronglyMeasurable (fun z : E × Joint => amplitude z.2)
        ((volume : Measure E).prod volume) :=
      amplitude_integrable.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have integrand_measurable : AEStronglyMeasurable (Function.uncurry integrand)
        ((volume : Measure E).prod volume) :=
      amplitude_measurable.mul
        (phase_continuous.aestronglyMeasurable.mul (h.continuous.comp continuous_fst).aestronglyMeasurable)
    refine (h.integrable.norm.mul_prod amplitude_integrable.norm).mono' integrand_measurable ?_
    filter_upwards with z
    change ‖amplitude z.2 * (phase z.1 z.2 * h z.1)‖ ≤ ‖h z.1‖ * ‖amplitude z.2‖
    simp only [norm_mul, phase_norm, one_mul, mul_comm, le_refl]
  have physical (x : E) : jointSpectralBilinear m F G x * h x = ∫ y, integrand x y := by
    rw [jointSpectralBilinear, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    change (m y : ℂ) * (phase x y * (F y.1 * G y.2)) * h x = amplitude y * (phase x y * h x)
    unfold amplitude
    ring
  have fourier (y : Joint) : (∫ x, phase x y * h x) = 𝓕 (h : E → ℂ) (-(y.1 + y.2)) := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with x
    simp only [phase, inner_neg_right, inner_add_right, real_inner_comm x y.1, real_inner_comm x y.2,
      smul_eq_mul, neg_mul, mul_neg, neg_neg]
  refine ⟨integrable_pair.integral_prod_left.congr (Eventually.of_forall fun x => (physical x).symm), ?_, ?_⟩
  · have H_continuous : Continuous (fun y : Joint => H (-(y.1 + y.2))) :=
      H.continuous.comp (continuous_fst.add continuous_snd).neg
    refine (amplitude_integrable.bdd_mul H_continuous.aestronglyMeasurable
      (Eventually.of_forall fun y => H.norm_le_seminorm ℂ (-(y.1 + y.2)))).congr ?_
    filter_upwards with y
    change 𝓕 (h : E → ℂ) (-(y.1 + y.2)) * amplitude y = _
    unfold amplitude
    ring
  · calc
      _ = ∫ x, ∫ y, integrand x y := integral_congr_ae (Eventually.of_forall physical)
      _ = ∫ y, ∫ x, integrand x y := integral_integral_swap integrable_pair
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with y
        dsimp only [integrand]
        rw [integral_const_mul, fourier]
        unfold amplitude
        ring

end AnalysisFormalization.A02.FrequencySplit
