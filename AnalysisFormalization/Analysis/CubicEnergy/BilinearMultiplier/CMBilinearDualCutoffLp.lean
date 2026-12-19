module

public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.CMBilinearDualCutoff
public import AnalysisFormalization.Analysis.ShiftedFourierWindow.SchwartzMaximal
public import AnalysisFormalization.Analysis.CenteredMaximal.MaximalLp

@[expose] public section

/-! # Strong convergence of the annular Fourier approximants -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit.CMBilinearDual

open AnalysisFormalization.Analysis.CenteredMaximal
open AnalysisFormalization.Analysis.ShiftedFourierWindow
open FourierTransform MeasureTheory Filter
open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace Topology

private def phase (t : ℝ) : ℂ := Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)

private theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by simp [phase, Complex.norm_exp]

private theorem phase_add (t u : ℝ) : phase (t + u) = phase t * phase u := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private def lowInverse (a : SchwartzMap E ℂ) (F : E → ℂ) (s : ℝ) : E → ℂ :=
  𝓕⁻ (fun ξ => a (s • ξ) * F ξ)

private theorem lowInverse_kernel (a : SchwartzMap E ℂ) (F : E → ℂ)
    (hF : Measurable F) (hi : Integrable F) {s : ℝ} (hs : 0 < s) (x : E) :
    lowInverse a F s x =
      ∫ y, ((s ^ 4)⁻¹ • (fourierCLE ℂ (SchwartzMap E ℂ)).symm a (s⁻¹ • (x - y))) * 𝓕⁻ F y := by
  let φ := (fourierCLE ℂ (SchwartzMap E ℂ)).symm a
  let T (z ξ : E) := φ z * (phase (inner ℝ ξ (x - s • z)) * F ξ)
  have continuous_phase : Continuous (fun p : E × E => phase (inner ℝ p.2 (x - s • p.1))) := by
    unfold phase
    fun_prop
  have measurable_T : Measurable (Function.uncurry T) :=
    (φ.continuous.measurable.comp measurable_fst).mul
      (continuous_phase.measurable.mul (hF.comp measurable_snd))
  have integrable_T : Integrable (Function.uncurry T) ((volume : Measure E).prod volume) := by
    refine (φ.integrable.norm.mul_prod hi.norm).mono' measurable_T.aestronglyMeasurable ?_
    filter_upwards with z
    change ‖φ z.1 * (phase (inner ℝ z.2 (x - s • z.1)) * F z.2)‖ ≤ ‖φ z.1‖ * ‖F z.2‖
    simp only [norm_mul, phase_norm, one_mul, le_refl]
  have physical (z : E) : φ z * 𝓕⁻ F (x - s • z) = ∫ ξ, T z ξ := by
    rw [Real.fourierInv_eq', ← integral_const_mul]
    rfl
  have frequency (ξ : E) : phase (inner ℝ ξ x) * (a (s • ξ) * F ξ) = ∫ z, T z ξ := by
    have transform : 𝓕 (φ : E → ℂ) (s • ξ) = a (s • ξ) :=
      congrArg (fun f : SchwartzMap E ℂ => f (s • ξ)) ((fourierCLE ℂ (SchwartzMap E ℂ)).apply_symm_apply a)
    rw [← transform, Real.fourier_eq']
    simp only [smul_eq_mul, ← integral_mul_const, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    have translate : phase (inner ℝ ξ (x - s • z)) =
        phase (inner ℝ ξ x) * phase (-inner ℝ z (s • ξ)) := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm ξ z,
        sub_eq_add_neg, phase_add]
    change phase (inner ℝ ξ x) * (Complex.exp ((↑(-2 * Real.pi * inner ℝ z (s • ξ)) : ℂ) * Complex.I) *
      φ z * F ξ) = φ z * (phase (inner ℝ ξ (x - s • z)) * F ξ)
    rw [translate]
    simp only [phase, mul_neg, neg_mul]
    ring
  have integral_eq : lowInverse a F s x = ∫ z, φ z * 𝓕⁻ F (x - s • z) := by
    rw [lowInverse, Real.fourierInv_eq']
    simp only [smul_eq_mul]
    change (∫ ξ, phase (inner ℝ ξ x) * (a (s • ξ) * F ξ)) = _
    simp_rw [frequency, physical]
    exact (integral_integral_swap integrable_T).symm
  let H (y : E) := φ (s⁻¹ • y) * 𝓕⁻ F (x - y)
  have scaled := Measure.integral_comp_smul_of_nonneg (volume : Measure E) H s (hR := hs.le)
  rw [show Module.finrank ℝ E = 4 from finrank_euclideanSpace_fin] at scaled
  have unscale (z : E) : H (s • z) = φ z * 𝓕⁻ F (x - s • z) := by
    simp only [H, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have reflected : (∫ y, φ (s⁻¹ • (x - y)) * 𝓕⁻ F y) = ∫ y, H y := by
    have preserves : MeasurePreserving (MeasurableEquiv.subLeft x) (volume : Measure E) volume :=
      (volume : Measure E).measurePreserving_sub_left x
    have eq := preserves.integral_comp' H
    change (∫ y, H (x - y)) = ∫ y, H y at eq
    simpa only [H, sub_sub_cancel] using eq
  change lowInverse a F s x = ∫ y, ((s ^ 4)⁻¹ • φ (s⁻¹ • (x - y))) * 𝓕⁻ F y
  rw [integral_eq]
  simp_rw [smul_mul_assoc]
  rw [integral_smul, reflected]
  simpa only [unscale] using scaled

private theorem cut_sub_low (F : E → ℂ) (hF : ContDiffOn ℝ ∞ F {ξ | ξ ≠ 0})
    (hi : Integrable F) (n : ℕ) (x : E) :
    annularInput F hF n x =
      lowInverse (schwartzBump mikhlinBall) F (inputCutoffRadius n)⁻¹ x -
        lowInverse (schwartzBump mikhlinBall) F (inputCutoffRadius n) x := by
  let a := schwartzBump mikhlinBall
  let w (ξ : E) := phase (inner ℝ ξ x)
  have continuous_w : Continuous w := by
    dsimp only [w, phase]
    fun_prop
  have integrable_product (s : ℝ) : Integrable (fun ξ => w ξ * (a (s • ξ) * F ξ)) := by
    have continuous_factor : Continuous (fun ξ => a (s • ξ)) :=
      a.continuous.comp (show Continuous (fun ξ : E => s • ξ) by fun_prop)
    have product := hi.bdd_mul continuous_factor.aestronglyMeasurable
      (Eventually.of_forall fun ξ => a.norm_le_seminorm ℂ (s • ξ))
    exact product.bdd_mul continuous_w.aestronglyMeasurable
      (Eventually.of_forall fun ξ => (phase_norm (inner ℝ ξ x)).le)
  simp only [show annularInput F hF n x = 𝓕⁻ (fun ξ => (inputAnnularMask n ξ : ℂ) * F ξ) x from
      congrFun (annularInput_eq_inverse F hF n) x, lowInverse, Real.fourierInv_eq', smul_eq_mul]
  change (∫ ξ, w ξ * ((inputAnnularMask n ξ : ℂ) * F ξ)) =
    (∫ ξ, w ξ * (a ((inputCutoffRadius n)⁻¹ • ξ) * F ξ)) -
      ∫ ξ, w ξ * (a (inputCutoffRadius n • ξ) * F ξ)
  rw [← integral_sub (integrable_product _) (integrable_product _)]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [inputAnnularMask, Complex.ofReal_sub, a, schwartzBump_apply, sub_mul, mul_sub]

private theorem eLpNorm_tendsto_zero_of_domination {v : ℕ → E → ℂ} {p : ℝ} (hp : 0 < p)
    (D : E → ℝ≥0∞) (hD : eLpNorm D (ENNReal.ofReal p) volume < ⊤)
    (hv : ∀ n, AEStronglyMeasurable (v n) volume) (hb : ∀ n x, ‖v n x‖ₑ ≤ D x)
    (hlim : ∀ᵐ x ∂(volume : Measure E), Tendsto (fun n => v n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (v n) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  have hp_ne := (ENNReal.ofReal_pos.mpr hp).ne'
  have integrable_D : (∫⁻ x, D x ^ p ∂(volume : Measure E)) ≠ ⊤ := by
    simpa only [eNorm_eq_self, ENNReal.toReal_ofReal hp.le] using
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp_ne ENNReal.ofReal_ne_top hD).ne
  have powers : Tendsto (fun n => ∫⁻ x, ‖v n x‖ₑ ^ p ∂(volume : Measure E)) atTop (𝓝 0) := by
    have convergence := tendsto_lintegral_of_dominated_convergence' (f := fun _ => 0) (fun x => D x ^ p)
      (fun n => (hv n).aemeasurable.eNorm.pow_const p)
      (fun n => Eventually.of_forall fun x => ENNReal.rpow_le_rpow (hb n x) hp.le) integrable_D
      (hlim.mono fun x hx => by
        have continuous_power : Continuous (fun a : ℝ≥0∞ => a ^ p) := ENNReal.continuous_rpow_const
        simpa only [Function.comp_def, eNorm_zero, ENNReal.zero_rpow_of_pos hp] using
          (continuous_power.tendsto ‖(0 : ℂ)‖ₑ).comp ((continuous_eNorm.tendsto (0 : ℂ)).comp hx))
    simpa only [lintegral_zero] using convergence
  have norm_eq (n : ℕ) : eLpNorm (v n) (ENNReal.ofReal p) volume =
      (∫⁻ x, ‖v n x‖ₑ ^ p ∂(volume : Measure E)) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top (hv n),
      ENNReal.toReal_ofReal hp.le]
  have continuous_root : Continuous (fun a : ℝ≥0∞ => a ^ (1 / p)) := ENNReal.continuous_rpow_const
  simpa only [norm_eq, Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)] using
    (continuous_root.tendsto (0 : ℝ≥0∞)).comp powers

/-- The same annular Schwartz inputs converge to the inverse integral in Lᵖ. -/
theorem annularInput_tendsto_eLpNorm (F : E → ℂ)
    (hF : ContDiffOn ℝ ∞ F {ξ | ξ ≠ 0}) (hi : Integrable F)
    {p : ℝ} (hp : 1 < p) (hu : MemLp (𝓕⁻ F) (ENNReal.ofReal p) volume) :
    Tendsto (fun n => eLpNorm ((annularInput F hF n : E → ℂ) - 𝓕⁻ F) (ENNReal.ofReal p) volume)
      atTop (𝓝 0) := by
  let U := 𝓕⁻ F
  let a := schwartzBump mikhlinBall
  let φ := (fourierCLE ℂ (SchwartzMap E ℂ)).symm a
  let g (x : E) := ‖U x‖ₑ
  let P := ENNReal.ofReal p
  have positive : 0 < p := zero_lt_one.trans hp
  have one_le : 1 ≤ P := by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  have continuous_U : Continuous U := by
    rw [show U = (𝓕 F) ∘ (fun x : E => -x) from funext (Real.fourierInv_eq_fourier_neg F)]
    exact (VectorFourier.fourierIntegral_continuous (L := innerₗ E)
      Real.continuous_fourierChar continuous_inner hi).comp continuous_neg
  have measurable_F : Measurable F := measurable_of_continuousOn_compl_singleton 0 hF.continuousOn
  have measurable_g : Measurable g := continuous_U.measurable.eNorm
  obtain ⟨C, finite_C, kernel_bound⟩ := shifted_schwartz_kernel_maximal φ
  let M := centeredMax g
  let A (x : E) := C * M x
  have measurable_A : AEStronglyMeasurable A volume :=
    (measurable_const.mul (centeredMax_measurable g)).aestronglyMeasurable
  have finite_M : eLpNorm M P volume < ⊤ := (centeredMax_complex_Lp U continuous_U.measurable p hp).trans_lt
    (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr positive).le (maximalConstant_finite p).ne)
      hu.eLpNorm_lt_top)
  have finite_A : eLpNorm A P volume < ⊤ := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' P (f := A) (g := M) (c := C) measurable_A
      (Eventually.of_forall fun _ => le_rfl)).trans_lt (ENNReal.mul_lt_top finite_C finite_M)
  have finite_g : eLpNorm g P volume < ⊤ :=
    (eLpNorm_eNorm U continuous_U.aestronglyMeasurable).trans_lt hu.eLpNorm_lt_top
  have finite_sum : eLpNorm ((A + A) + g) P volume < ⊤ :=
    (eLpNorm_add_le one_le).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(eLpNorm_add_le one_le).trans_lt (ENNReal.add_lt_top.mpr ⟨finite_A, finite_A⟩), finite_g⟩)
  have low (s : ℝ) (hs : 0 < s) (x : E) : ‖lowInverse a F s x‖ₑ ≤ A x := by
    rw [lowInverse_kernel a F measurable_F hi hs]
    have maximal := kernel_bound g measurable_g 0 x s hs
    simp only [norm_zero, add_zero, one_pow, ENNReal.ofReal_one, mul_one] at maximal
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans ?_ maximal)
    apply lintegral_mono
    intro y
    change ‖((s ^ 4)⁻¹ • φ (s⁻¹ • (x - y))) * U y‖ₑ ≤ _
    rw [← ofReal_norm, norm_mul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (pow_pos hs _)), inv_mul_eq_div,
      ENNReal.ofReal_mul (div_nonneg (norm_nonneg _) (pow_nonneg hs.le _))]
    simp only [ofReal_norm, g, le_refl]
  have triangle (z w : ℂ) : ‖z - w‖ₑ ≤ ‖z‖ₑ + ‖w‖ₑ := by
    simpa only [← sub_eq_add_neg, eNorm_neg] using eNorm_add_le z (-w)
  refine eLpNorm_tendsto_zero_of_domination positive _ finite_sum
    (fun n => ((annularInput F hF n).continuous.sub continuous_U).aestronglyMeasurable) ?_ ?_
  · intro n x
    change ‖annularInput F hF n x - U x‖ₑ ≤ A x + A x + g x
    refine (triangle _ _).trans (add_le_add ?_ le_rfl)
    rw [cut_sub_low F hF hi]
    exact (triangle _ _).trans
      (add_le_add (low _ (inv_pos.mpr (inputCutoffRadius_pos n)) x) (low _ (inputCutoffRadius_pos n) x))
  · filter_upwards with x
    simpa only [Pi.sub_apply, U, sub_self] using
      (annularInput_tendsto_pointwise F hF hi x).sub (tendsto_const_nhds (x := U x))

end AnalysisFormalization.A02.FrequencySplit.CMBilinearDual
