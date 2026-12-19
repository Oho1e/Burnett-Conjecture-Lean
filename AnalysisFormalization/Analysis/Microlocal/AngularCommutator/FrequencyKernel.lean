module

public import AnalysisFormalization.Analysis.Microlocal.AngularCommutator.AngularSymbol
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! # The frequency kernel of an angular multiplier commutator -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Microlocal.AngularCommutator

open Set MeasureTheory Function
open scoped FourierTransform ContDiff ENNReal RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def highCommutatorKernel (m χ : V → ℂ) (R : ℝ) (x y : V) : ℂ :=
  if R ≤ ‖y‖ then (m x - m y) * (𝓕 χ) (x - y) else 0

theorem integrable_cutoff_fourier_first_moment (χ : V → ℂ)
    (hsχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) :
    Integrable (fun z => ‖z‖ * ‖(𝓕 χ) z‖) (volume : Measure V) := by
  let χS : SchwartzMap V ℂ := hcχ.toSchwartzMap hsχ
  have spectrum : ((𝓕 χS : SchwartzMap V ℂ) : V → ℂ) = 𝓕 χ := rfl
  have moment := (𝓕 χS).integrable_pow_mul volume 1
  simpa only [pow_one, spectrum] using moment

private theorem cutoff_fourier_continuous (χ : V → ℂ)
    (hsχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) : Continuous (𝓕 χ) :=
  (𝓕 (hcχ.toSchwartzMap hsχ)).continuous

theorem highCommutatorKernel_row_column_le (m χ : V → ℂ)
    (hsm : ContDiffOn ℝ ∞ m ({0}ᶜ : Set V)) (hh : DegreeZero m)
    (B : ℝ) (hb : ∀ x, ‖m x‖ ≤ B)
    (hsχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ≥0∞, A < ⊤ ∧
      A = (∫⁻ z, ENNReal.ofReal (‖z‖ * ‖(𝓕 χ) z‖) ∂(volume : Measure V)) ∧
      ∀ R : ℝ, 0 < R →
      (∀ x, (∫⁻ y, ENNReal.ofReal ‖highCommutatorKernel m χ R x y‖ ∂(volume : Measure V)) ≤
        ENNReal.ofReal (C / R) * A) ∧
      (∀ y, (∫⁻ x, ENNReal.ofReal ‖highCommutatorKernel m χ R x y‖ ∂(volume : Measure V)) ≤
        ENNReal.ofReal (C / R) * A) := by
  let μ := (volume : Measure V)
  let g (z : V) := ENNReal.ofReal (‖z‖ * ‖(𝓕 χ) z‖)
  let A := ∫⁻ z, g z ∂μ
  have measurable : Measurable g := (continuous_norm.mul (cutoff_fourier_continuous χ hsχ hcχ).norm).measurable.ennreal_ofReal
  have nonnegative (z : V) : 0 ≤ ‖z‖ * ‖(𝓕 χ) z‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have finite : A < ⊤ := (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall nonnegative)).mp
    (integrable_cutoff_fourier_first_moment χ hsχ hcχ).hasFiniteIntegral
  obtain ⟨C, nonnegative_C, estimate⟩ := norm_high_input_kernel_le m (𝓕 χ) hsm hh B hb
  refine ⟨C, nonnegative_C, A, finite, rfl, ?_⟩
  intro R positive_R
  have nonnegative_ratio := div_nonneg nonnegative_C positive_R.le
  have dominates (x y : V) : ENNReal.ofReal ‖highCommutatorKernel m χ R x y‖ ≤
      ENNReal.ofReal (C / R) * g (x-y) := by
    by_cases high : R ≤ ‖y‖
    · simp only [highCommutatorKernel, ite_eq_left high, g, ← ENNReal.ofReal_mul nonnegative_ratio]
      exact ENNReal.ofReal_le_ofReal (estimate R positive_R x y high)
    · simp [highCommutatorKernel, high]
  constructor
  · intro x
    apply (lintegral_mono (dominates x)).trans_eq
    have row_measurable : Measurable (fun y : V => g (x-y)) := measurable.comp (measurable_const.sub measurable_id)
    rw [lintegral_const_mul _ row_measurable, (μ.measurePreserving_sub_left x).lintegral_comp measurable]
  · intro y
    apply (lintegral_mono (fun x => dominates x y)).trans_eq
    have col_measurable : Measurable (fun x : V => g (x-y)) := measurable.comp (measurable_id.sub measurable_const)
    have preserve : MeasurePreserving (fun x : V => x-y) μ μ := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right μ (-y)
    rw [lintegral_const_mul _ col_measurable, preserve.lintegral_comp measurable]

private theorem square_half_power (a : ℝ≥0∞) : (a^(1/2:ℝ))^(2:ℕ) = a := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

private theorem weighted_square {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (w g : Y → ℝ≥0∞) (hw : Measurable w) (hg : Measurable g) :
    (∫⁻ y, w y*g y ∂ν)^(2:ℕ) ≤ (∫⁻ y, w y ∂ν) * ∫⁻ y, w y*(g y)^2 ∂ν := by
  let u (y : Y) := w y ^ (1/2:ℝ)
  let v (y : Y) := u y * g y
  have hu : Measurable u := by dsimp only [u]; fun_prop
  have hv : Measurable v := hu.mul hg
  have holder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hu.aemeasurable hv.aemeasurable
  have product (y : Y) : u y * v y = w y*g y := by
    dsimp only [v, u]
    rw [← mul_assoc, ← pow_two, square_half_power]
  have square_u (y : Y) : u y^(2:ℝ) = w y := by
    dsimp only [u]
    rw [ENNReal.rpow_two, square_half_power]
  have square_v (y : Y) : v y^(2:ℝ) = w y*(g y)^2 := by
    dsimp only [v, u]
    rw [ENNReal.rpow_two, mul_pow, square_half_power]
  simp only [Pi.mul_apply, product, square_u, square_v] at holder
  refine (pow_le_pow_left' holder 2).trans_eq ?_
  rw [mul_pow, square_half_power, square_half_power]

theorem schur_squared_integral_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (K : X → Y → ℂ) (hK : Measurable (uncurry K)) (f : Y → ℂ) (hf : Measurable f)
    (A B : ℝ≥0∞) (hA : ∀ x, (∫⁻ y, ‖K x y‖ₑ ∂ν) ≤ A)
    (hB : ∀ y, (∫⁻ x, ‖K x y‖ₑ ∂μ) ≤ B) :
    (∫⁻ x, ‖∫ y, K x y * f y ∂ν‖ₑ ^ (2 : ℕ) ∂μ) ≤ A * B * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℕ) ∂ν := by
  let w (x : X) (y : Y) := ‖K x y‖ₑ
  let g (y : Y) := ‖f y‖ₑ
  have measurable_w : Measurable (uncurry w) := hK.eNorm
  have measurable_g : Measurable g := hf.eNorm
  have measurable_square : Measurable (fun y => (g y)^2) := measurable_g.pow_const (2:ℕ)
  have integrand_measurable : Measurable (uncurry (fun x y => w x y*(g y)^2)) :=
    measurable_w.mul (measurable_square.comp measurable_snd)
  have row (x : X) : Measurable (w x) := measurable_w.comp (measurable_const.prodMk measurable_id)
  have column (y : Y) : Measurable (fun x => w x y) := measurable_w.comp (measurable_id.prodMk measurable_const)
  have pointwise (x : X) : ‖∫ y, K x y * f y ∂ν‖ₑ ^ (2 : ℕ) ≤ A * ∫⁻ y, w x y * (g y)^2 ∂ν := by
    calc
      _ ≤ (∫⁻ y, w x y * g y ∂ν)^(2:ℕ) := by
        apply pow_le_pow_left' _ 2
        simpa only [w, g, eNorm_mul] using eNorm_integral_le_lintegral_eNorm (μ := ν) (fun y => K x y * f y)
      _ ≤ (∫⁻ y, w x y ∂ν) * ∫⁻ y, w x y * (g y)^2 ∂ν := weighted_square ν (w x) g (row x) measurable_g
      _ ≤ _ := mul_le_mul_left (hA x) _
  refine (lintegral_mono pointwise).trans ?_
  rw [lintegral_const_mul _ integrand_measurable.lintegral_prod_right, lintegral_lintegral_swap integrand_measurable.aemeasurable,
    mul_assoc]
  apply mul_le_mul_right
  calc
    _ ≤ ∫⁻ y, B*(g y)^2 ∂ν := by
      refine lintegral_mono fun y => ?_
      change (∫⁻ x, w x y*(g y)^2 ∂μ) ≤ _
      rw [lintegral_mul_const _ (column y)]
      exact mul_le_mul_left (hB y) _
    _ = _ := lintegral_const_mul _ measurable_square

theorem measurable_of_angular_smooth (m : V → ℂ) (hs : ContDiffOn ℝ ∞ m ({0}ᶜ : Set V)) : Measurable m := by
  classical
  let punctured : Set V := {0}ᶜ
  have hm : Measurable (punctured.piecewise m (fun _ => m 0)) :=
    hs.continuousOn.measurable_piecewise continuous_const.continuousOn (measurableSet_singleton _).compl
  have same : punctured.piecewise m (fun _ => m 0) = m := by
    funext x
    by_cases hx : x=0 <;> simp [punctured, hx]
  exact same ▸ hm

theorem measurable_highCommutatorKernel (m χ : V → ℂ)
    (hsm : ContDiffOn ℝ ∞ m ({0}ᶜ : Set V)) (hsχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (R : ℝ) : Measurable (uncurry (highCommutatorKernel m χ R)) := by
  have hm := measurable_of_angular_smooth m hsm
  have hχ := (cutoff_fourier_continuous χ hsχ hcχ).measurable
  change Measurable (fun p : V × V => if R ≤ ‖p.2‖ then (m p.1 - m p.2) * (𝓕 χ) (p.1 - p.2) else 0)
  exact Measurable.ite (measurableSet_le measurable_const measurable_snd.norm)
    (((hm.comp measurable_fst).sub (hm.comp measurable_snd)).mul (hχ.comp (measurable_fst.sub measurable_snd))) measurable_const

theorem highCommutatorKernel_squared_integral_le
    (m χ : V → ℂ) (hsm : ContDiffOn ℝ ∞ m ({0}ᶜ : Set V)) (hh : DegreeZero m)
    (B : ℝ) (hb : ∀ x, ‖m x‖ ≤ B)
    (hsχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ≥0∞, A < ⊤ ∧
      A = (∫⁻ z, ENNReal.ofReal (‖z‖ * ‖(𝓕 χ) z‖) ∂(volume : Measure V)) ∧
      ∀ R : ℝ, 0 < R → ∀ f : V → ℂ, Measurable f →
      (∫⁻ x, ‖∫ y, highCommutatorKernel m χ R x y * f y‖ₑ ^ (2 : ℕ)) ≤
        (ENNReal.ofReal (C / R) * A)^2 * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℕ) := by
  obtain ⟨C, hC, A, hA, formula, estimate⟩ := highCommutatorKernel_row_column_le m χ hsm hh B hb hsχ hcχ
  refine ⟨C, hC, A, hA, formula, ?_⟩
  intro R positive f hf
  obtain ⟨row, column⟩ := estimate R positive
  rw [pow_two]
  exact schur_squared_integral_le volume volume _ (measurable_highCommutatorKernel m χ hsm hsχ hcχ R) f hf _ _
    (by simpa only [ofReal_norm] using row) (by simpa only [ofReal_norm] using column)

private def phase (t : ℝ) : ℂ := (Real.fourierChar t : ℂ)

private theorem phase_continuous : Continuous phase :=
  continuous_subtype_val.comp Real.continuous_fourierChar

private theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := Circle.norm_coe _

private theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  unfold phase
  rw [Real.fourierChar.map_add_eq_mul, Circle.coe_mul]

theorem fourier_mul_inverse_eq_integral (χ F : V → ℂ)
    (hχ : Integrable χ (volume : Measure V)) (hF : Integrable F (volume : Measure V)) (ξ : V) :
    (𝓕 (fun x => χ x * (𝓕⁻ F) x)) ξ = ∫ η, (𝓕 χ) (ξ - η) * F η := by
  let μ := (volume : Measure V)
  let integrand (x y : V) := (phase (-⟪x, ξ⟫) * phase ⟪y,x⟫) * (χ x * F y)
  have phase_pair : Continuous (fun z : V × V => phase (-⟪z.1,ξ⟫) * phase ⟪z.2,z.1⟫) :=
    (phase_continuous.comp ((continuous_fst.inner continuous_const).neg)).mul
      (phase_continuous.comp (continuous_snd.inner continuous_fst))
  have product_integrable : Integrable (fun z : V × V => χ z.1 * F z.2) (μ.prod μ) := hχ.mul_prod hF
  have integrable_in_both : Integrable (uncurry integrand) (μ.prod μ) := by
    refine product_integrable.mono (phase_pair.aestronglyMeasurable.mul product_integrable.aestronglyMeasurable) ?_
    filter_upwards with z
    simp only [uncurry, integrand, norm_mul, phase_norm, one_mul, le_refl]
  calc
    _ = ∫ x, ∫ y, integrand x y := by
      rw [Real.fourier_eq]
      apply integral_congr_ae
      filter_upwards with x
      simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      change phase (-⟪x,ξ⟫) * (χ x * (phase ⟪y,x⟫ * F y)) = _
      unfold integrand
      ring
    _ = ∫ y, ∫ x, integrand x y := integral_integral_swap integrable_in_both
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [Real.fourier_eq, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with x
      have argument : -⟪x,ξ⟫ + ⟪y,x⟫ = -⟪x,ξ-y⟫ := by
        rw [inner_sub_right, real_inner_comm y x]
        ring
      change (phase (-⟪x,ξ⟫) * phase ⟪y,x⟫) * (χ x * F y) = phase (-⟪x,ξ-y⟫) * χ x * F y
      rw [← phase_add, argument]
      ring

theorem fourier_commutator_eq_kernel (m χ F : V → ℂ)
    (hm : Measurable m) (B : ℝ) (hb : ∀ x, ‖m x‖ ≤ B)
    (hsχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hF : Integrable F (volume : Measure V)) (ξ : V) :
    m ξ * (𝓕 (fun x => χ x * (𝓕⁻ F) x)) ξ -
      (𝓕 (fun x => χ x * (𝓕⁻ (fun y => m y * F y)) x)) ξ =
      ∫ η, ((m ξ - m η) * (𝓕 χ) (ξ - η)) * F η := by
  let ψ : SchwartzMap V ℂ := hcχ.toSchwartzMap hsχ
  let k := 𝓕 ψ
  have integrable_χ : Integrable χ (volume : Measure V) := ψ.integrable
  have integrable_mF : Integrable (fun y => m y * F y) (volume : Measure V) :=
    hF.bdd_mul hm.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have continuous_row : Continuous (fun y : V => (𝓕 χ) (ξ-y)) :=
    (cutoff_fourier_continuous χ hsχ hcχ).comp (continuous_const.sub continuous_id)
  have uniform (y : V) : ‖(𝓕 χ) (ξ-y)‖ ≤ SchwartzMap.seminorm ℝ 0 0 k := SchwartzMap.norm_le_seminorm ℝ k (ξ-y)
  have row_aemeasurable := continuous_row.aestronglyMeasurable (μ := (volume : Measure V))
  have row_bounded : ∀ᵐ y ∂(volume : Measure V), ‖(𝓕 χ) (ξ-y)‖ ≤ SchwartzMap.seminorm ℝ 0 0 k :=
    Filter.Eventually.of_forall uniform
  have first := hF.bdd_mul row_aemeasurable row_bounded
  have second := integrable_mF.bdd_mul row_aemeasurable row_bounded
  rw [fourier_mul_inverse_eq_integral χ F integrable_χ hF,
    fourier_mul_inverse_eq_integral χ (fun y => m y * F y) integrable_χ integrable_mF,
    ← integral_const_mul, ← integral_sub (first.const_mul (m ξ)) second]
  apply integral_congr_ae
  filter_upwards with y
  ring

end AnalysisFormalization.Microlocal.AngularCommutator
