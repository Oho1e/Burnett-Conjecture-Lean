module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.PhysicalBandLimit

@[expose] public section

/-! # The Fourier formula for the trilinear pairing of a joint block -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open Filter MeasureTheory
open scoped ContDiff FourierTransform RealInnerProductSpace

private def phase (x : E) (p : Joint) : ℂ := (Real.fourierChar (inner ℝ p.1 x + inner ℝ p.2 x) : ℂ)

private theorem phase_exp (x : E) (p : Joint) : phase x p =
    Complex.exp ((↑(2 * Real.pi * (inner ℝ p.1 x + inner ℝ p.2 x)) : ℂ) * Complex.I) :=
  Real.fourierChar_apply _

private theorem phase_norm (x : E) (p : Joint) : ‖phase x p‖ = 1 := Circle.norm_coe _

private theorem phase_integral (h : SchwartzMap E ℂ) (p : Joint) :
    (∫ x, phase x p * h x) = 𝓕 (h : E → ℂ) (-(p.1 + p.2)) := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  simp only [phase_exp, inner_neg_right, inner_add_right, real_inner_comm x p.1, real_inner_comm x p.2,
    smul_eq_mul, neg_mul, mul_neg, neg_neg]

theorem block_trilinear_fourier (a : Joint → ℂ) (ha : HasCompactSupport a) (hs : ContDiff ℝ ∞ a)
    (s : ℝ) (f g h : SchwartzMap E ℂ) :
    (∫ x, (∫ y : Joint, blockKernel a y * (f (x - s • y.1) * g (x - s • y.2))) * h x) =
      ∫ p : Joint, a (s • p) * (𝓕 (f : E → ℂ) p.1 * 𝓕 (g : E → ℂ) p.2) * 𝓕 (h : E → ℂ) (-(p.1 + p.2)) := by
  let F : SchwartzMap E ℂ := 𝓕 f
  let G : SchwartzMap E ℂ := 𝓕 g
  let amplitude (p : Joint) := a (s • p) * (F p.1 * G p.2)
  have dilation : Continuous (fun p : Joint => s • p) := by fun_prop
  have dilated_continuous : Continuous (fun p : Joint => a (s • p)) := hs.continuous.comp dilation
  obtain ⟨point, maximum⟩ := hs.continuous.norm.exists_forall_ge_of_hasCompactSupport ha.norm
  have amplitude_integrable : Integrable amplitude :=
    (F.integrable.mul_prod G.integrable).bdd_mul dilated_continuous.aestronglyMeasurable
      (Eventually.of_forall fun p => maximum (s • p))
  have amplitude_continuous : Continuous amplitude := by
    exact dilated_continuous.mul ((F.continuous.comp continuous_fst).mul (G.continuous.comp continuous_snd))
  let integrand (x : E) (p : Joint) := amplitude p * (phase x p * h x)
  have integrable : Integrable (Function.uncurry integrand) ((volume : Measure E).prod volume) := by
    have phase_continuous : Continuous (fun q : E × Joint => phase q.1 q.2) := by
      unfold phase
      exact (continuous_subtype_val.comp Real.continuous_fourierChar).comp (by fun_prop)
    refine (h.integrable.norm.mul_prod amplitude_integrable.norm).mono'
      ((amplitude_continuous.comp continuous_snd).mul (phase_continuous.mul (h.continuous.comp continuous_fst))).aestronglyMeasurable ?_
    filter_upwards with q
    change ‖amplitude q.2 * (phase q.1 q.2 * h q.1)‖ ≤ ‖h q.1‖ * ‖amplitude q.2‖
    simp only [norm_mul, phase_norm, one_mul, mul_comm, le_refl]
  have physical (x : E) : (∫ y : Joint, blockKernel a y * (f (x - s • y.1) * g (x - s • y.2))) * h x =
      ∫ p, integrand x p := by
    rw [block_operator_fourier a ha hs, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with p
    simp only [integrand, amplitude, phase_exp, F, G, SchwartzMap.fourier_coe]
    ring
  calc
    _ = ∫ x, ∫ p, integrand x p := integral_congr_ae (Eventually.of_forall physical)
    _ = ∫ p, ∫ x, integrand x p := integral_integral_swap integrable
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with p
      dsimp only [integrand]
      rw [integral_const_mul, phase_integral]
      simp only [amplitude, F, G, SchwartzMap.fourier_coe]

end AnalysisFormalization.A02.FrequencySplit
