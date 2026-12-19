module

public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.FourierConvention
public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.PhysicalBandLimit

@[expose] public section

/-! # Physical and Fourier pairings for a bounded measurable symbol -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open Filter MeasureTheory
open scoped ContDiff FourierTransform RealInnerProductSpace

def jointBilinear (m : Joint → ℝ) (f g : SchwartzMap E ℂ) (x : E) : ℂ :=
  ∫ p, (m p : ℂ) * testCarrier f g x p

private def fourierAmplitude (m : Joint → ℝ) (f g : SchwartzMap E ℂ) (p : Joint) : ℂ :=
  (m p : ℂ) * (𝓕 (f : E → ℂ) p.1 * 𝓕 (g : E → ℂ) p.2)

private theorem fourierAmplitude_measurable (m : Joint → ℝ) (hm : Measurable m)
    (f g : SchwartzMap E ℂ) : Measurable (fourierAmplitude m f g) := by
  let F : SchwartzMap E ℂ := 𝓕 f
  let G : SchwartzMap E ℂ := 𝓕 g
  exact (Complex.continuous_ofReal.measurable.comp hm).mul
    ((F.continuous.measurable.comp measurable_fst).mul
      (G.continuous.measurable.comp measurable_snd))

private theorem fourierAmplitude_integrable (m : Joint → ℝ) (hm : Measurable m)
    {D : ℝ} (bound : ∀ p, ‖m p‖ ≤ D) (f g : SchwartzMap E ℂ) :
    Integrable (fourierAmplitude m f g) := by
  let F : SchwartzMap E ℂ := 𝓕 f
  let G : SchwartzMap E ℂ := 𝓕 g
  exact (F.integrable.mul_prod G.integrable).bdd_mul
    (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
    (Eventually.of_forall fun p => by simpa only [Complex.norm_real] using bound p)

private def bilinearPhase (x : E) (p : Joint) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * (inner ℝ p.1 x + inner ℝ p.2 x)) : ℂ) * Complex.I)

private theorem bilinearPhase_norm (x : E) (p : Joint) : ‖bilinearPhase x p‖ = 1 := by
  simp [bilinearPhase, Complex.norm_exp]

private theorem bilinearPhase_continuous : Continuous (fun z : E × Joint => bilinearPhase z.1 z.2) := by
  unfold bilinearPhase
  fun_prop

private theorem bilinearPhase_integral (h : SchwartzMap E ℂ) (p : Joint) :
    (∫ x, bilinearPhase x p * h x) = 𝓕 (h : E → ℂ) (-(p.1 + p.2)) := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  simp only [bilinearPhase, inner_neg_right, inner_add_right, real_inner_comm x p.1,
    real_inner_comm x p.2, smul_eq_mul, neg_mul, mul_neg, neg_neg]

private theorem jointBilinear_eq_integral (m : Joint → ℝ) (f g : SchwartzMap E ℂ) (x : E) :
    jointBilinear m f g x = ∫ p, fourierAmplitude m f g p * bilinearPhase x p := by
  apply integral_congr_ae
  filter_upwards with p
  unfold fourierAmplitude testCarrier bilinearPhase
  ring

theorem jointBilinear_continuous_bounded (m : Joint → ℝ) (hm : Measurable m)
    {D : ℝ} (hD : ∀ p, ‖m p‖ ≤ D) (f g : SchwartzMap E ℂ) :
    Continuous (jointBilinear m f g) ∧ ∃ B : ℝ, ∀ x, ‖jointBilinear m f g x‖ ≤ B := by
  let A := fourierAmplitude m f g
  have integrable_A := fourierAmplitude_integrable m hm hD f g
  have amplitude_norm (x : E) (p : Joint) : ‖A p * bilinearPhase x p‖ = ‖A p‖ := by
    rw [norm_mul, bilinearPhase_norm, mul_one]
  constructor
  · have eq : jointBilinear m f g = fun x => ∫ p, A p * bilinearPhase x p :=
      funext (jointBilinear_eq_integral m f g)
    rw [eq]
    refine continuous_of_dominated (bound := fun p => ‖A p‖) ?_ ?_ integrable_A.norm ?_
    · intro x
      have smooth_phase : Continuous (bilinearPhase x) := by unfold bilinearPhase; fun_prop
      exact integrable_A.aestronglyMeasurable.mul smooth_phase.aestronglyMeasurable
    · exact fun x => Eventually.of_forall fun p => (amplitude_norm x p).le
    · refine Eventually.of_forall fun p => continuous_const.mul ?_
      unfold bilinearPhase
      fun_prop
  · refine ⟨∫ p, ‖A p‖, fun x => ?_⟩
    rw [jointBilinear_eq_integral]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (Eventually.of_forall (amplitude_norm x)))

theorem jointBilinear_schwartz_pairing (m : Joint → ℝ) (hm : Measurable m)
    {D : ℝ} (hD : ∀ p, ‖m p‖ ≤ D) (f g h : SchwartzMap E ℂ) :
    Integrable (fun x => jointBilinear m f g x * h x) ∧
      Integrable (bilinearFourierWeight m f g h) ∧
      (∫ x, jointBilinear m f g x * h x) = ∫ p, bilinearFourierWeight m f g h p := by
  let A := fourierAmplitude m f g
  let H : SchwartzMap E ℂ := 𝓕 h
  have integrable_A := fourierAmplitude_integrable m hm hD f g
  obtain ⟨continuous_out, B, bound_out⟩ := jointBilinear_continuous_bounded m hm hD f g
  refine ⟨h.integrable.bdd_mul continuous_out.aestronglyMeasurable
    (Eventually.of_forall bound_out), ?_, ?_⟩
  · have continuous_H : Continuous (fun p : Joint => H (-(p.1 + p.2))) :=
      H.continuous.comp (continuous_fst.add continuous_snd).neg
    have integrable_weight := integrable_A.bdd_mul continuous_H.aestronglyMeasurable
      (Eventually.of_forall fun p => H.norm_le_seminorm ℂ (-(p.1 + p.2)))
    refine integrable_weight.congr (Eventually.of_forall fun p => ?_)
    change 𝓕 (h : E → ℂ) (-(p.1 + p.2)) * A p = bilinearFourierWeight m f g h p
    simp only [A, fourierAmplitude, bilinearFourierWeight]
    ring
  let integrand (x : E) (p : Joint) := A p * (bilinearPhase x p * h x)
  have integrable_pair : Integrable (Function.uncurry integrand) ((volume : Measure E).prod volume) := by
    have measurable_pair : Measurable (Function.uncurry integrand) :=
      ((fourierAmplitude_measurable m hm f g).comp measurable_snd).mul
        (bilinearPhase_continuous.measurable.mul (h.continuous.measurable.comp measurable_fst))
    refine (h.integrable.norm.mul_prod integrable_A.norm).mono' measurable_pair.aestronglyMeasurable ?_
    exact Eventually.of_forall fun q => by
      change ‖A q.2 * (bilinearPhase q.1 q.2 * h q.1)‖ ≤ ‖h q.1‖ * ‖A q.2‖
      simp [bilinearPhase_norm, mul_comm]
  have physical (x : E) : jointBilinear m f g x * h x = ∫ p, integrand x p := by
    rw [jointBilinear_eq_integral, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with p
    exact mul_assoc _ _ _
  calc
    _ = ∫ x, ∫ p, integrand x p := integral_congr_ae (Eventually.of_forall physical)
    _ = ∫ p, ∫ x, integrand x p := integral_integral_swap integrable_pair
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with p
      dsimp only [integrand]
      rw [integral_const_mul, bilinearPhase_integral]
      simp only [A, fourierAmplitude, bilinearFourierWeight, mul_assoc]

theorem homogeneous_joint_symbol_measurable_bounded (m : Joint → ℝ)
    (hs : ContDiffOn ℝ ∞ m {p | p ≠ 0}) (hh : ∀ t : ℝ, 0 < t → ∀ p, m (t • p) = m p) :
    Measurable m ∧ ∃ D : ℝ, ∀ p, ‖m p‖ ≤ D := by
  refine ⟨measurable_of_continuousOn_compl_singleton 0 hs.continuousOn, ?_⟩
  obtain ⟨D, _, bound⟩ := degreeZero_derivative_bounds m hs hh 0
  refine ⟨max D ‖m 0‖, fun p => ?_⟩
  by_cases hp : p = 0
  · simpa only [hp] using le_max_right D ‖m 0‖
  · exact (by simpa using bound p hp : ‖m p‖ ≤ D).trans (le_max_left _ _)

end AnalysisFormalization.A02.FrequencySplit
