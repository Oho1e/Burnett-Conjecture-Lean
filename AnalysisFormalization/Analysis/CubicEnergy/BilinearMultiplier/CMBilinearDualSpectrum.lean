module

public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.CMBilinearDualFourier
public import AnalysisFormalization.Analysis.SignedFourierWindow.KernelDualPower
public import AnalysisFormalization.Analysis.Microlocal.AngularCommutator.FourierRepresentation

@[expose] public section

/-! # The spectrum of a bilinear multiplier at the sum frequency -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open AnalysisFormalization.Analysis.SignedFourierWindow
open Filter MeasureTheory AnalysisFormalization.Fourier AnalysisFormalization.Microlocal.AngularCommutator
open scoped FourierTransform RealInnerProductSpace

def jointBilinearSpectrum (m : Joint → ℝ) (f g : SchwartzMap E ℂ) (ζ : E) : ℂ :=
  ∫ ξ, (m (ζ - ξ, ξ) : ℂ) *
    (𝓕 (f : E → ℂ) (ζ - ξ) * 𝓕 (g : E → ℂ) ξ)

private def outputShear : Joint ≃ᵐ Joint :=
  (MeasurableEquiv.prodComm : Joint ≃ᵐ Joint).trans
    ((MeasurableEquiv.shearSubRight E).trans MeasurableEquiv.prodComm)

private theorem outputShear_measurePreserving :
    MeasurePreserving outputShear (volume : Measure Joint) volume := by
  rw [Measure.volume_eq_prod E E]
  exact measurePreserving_sub_prod (volume : Measure E) volume

private theorem amplitude_with_phase_integrable (m : Joint → ℝ) (hm : Measurable m)
    {D : ℝ} (hD : ∀ y, ‖m y‖ ≤ D) (f g : SchwartzMap E ℂ) (x : E) :
    Integrable (fun y => (m y : ℂ) * testCarrier f g x y) :=
  (testCarrier_integrable f g x).bdd_mul
    (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
    (Eventually.of_forall fun y => by simpa only [Complex.norm_real] using hD y)

private theorem spectral_slice_bound (m : Joint → ℝ) (hm : Measurable m)
    {D : ℝ} (hD : ∀ y, ‖m y‖ ≤ D) (f g : SchwartzMap E ℂ) :
    ∃ B : ℝ, ∀ ζ, Integrable (fun ξ => (m (ζ - ξ, ξ) : ℂ) *
      (𝓕 (f : E → ℂ) (ζ - ξ) * 𝓕 (g : E → ℂ) ξ)) ∧
      ‖jointBilinearSpectrum m f g ζ‖ ≤ B := by
  let F : SchwartzMap E ℂ := 𝓕 f
  let G : SchwartzMap E ℂ := 𝓕 g
  obtain ⟨A, bound_F⟩ : ∃ A : ℝ, ∀ ξ : E, ‖F ξ‖ ≤ A :=
    ⟨_, fun ξ => F.norm_le_seminorm ℂ ξ⟩
  have nonneg_D := (norm_nonneg (m 0)).trans (hD 0)
  refine ⟨∫ ξ, D * A * ‖G ξ‖, fun ζ => ?_⟩
  let W (ξ : E) := (m (ζ - ξ, ξ) : ℂ) * (F (ζ - ξ) * G ξ)
  have shift : Measurable (fun ξ : E => ζ - ξ) := measurable_const.sub measurable_id
  have measurable_W : Measurable W :=
    (Complex.continuous_ofReal.measurable.comp (hm.comp (shift.prodMk measurable_id))).mul
      ((F.continuous.measurable.comp shift).mul G.continuous.measurable)
  have bound_W (ξ : E) : ‖W ξ‖ ≤ D * A * ‖G ξ‖ := by
    change ‖(m (ζ - ξ, ξ) : ℂ) * (F (ζ - ξ) * G ξ)‖ ≤ D * A * ‖G ξ‖
    rw [norm_mul, norm_mul, Complex.norm_real, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hD _) (bound_F _) (norm_nonneg _) nonneg_D) (norm_nonneg _)
  have bound_integrable : Integrable (fun ξ : E => D * A * ‖G ξ‖) := G.integrable.norm.const_mul (D * A)
  have integral_W : Integrable W := bound_integrable.mono' measurable_W.aestronglyMeasurable
    (Eventually.of_forall bound_W)
  exact ⟨integral_W, (norm_integral_le_integral_norm W).trans (integral_mono integral_W.norm bound_integrable bound_W)⟩

theorem jointBilinearSpectrum_integrable_memLp (m : Joint → ℝ) (hm : Measurable m)
    {D : ℝ} (hD : ∀ y, ‖m y‖ ≤ D) (f g : SchwartzMap E ℂ) :
    Integrable (jointBilinearSpectrum m f g) ∧ MemLp (jointBilinearSpectrum m f g) 2 volume := by
  have sheared := outputShear_measurePreserving.integrable_comp_of_integrable
    (amplitude_with_phase_integrable m hm hD f g 0)
  rw [Measure.volume_eq_prod E E] at sheared
  have integrable : Integrable (jointBilinearSpectrum m f g) := by
    apply sheared.integral_prod_left.congr
    filter_upwards with ζ
    apply integral_congr_ae
    filter_upwards with ξ
    change (m (ζ - ξ, ξ) : ℂ) * testCarrier f g 0 (ζ - ξ, ξ) = _
    simp [testCarrier]
  obtain ⟨B, bound⟩ := spectral_slice_bound m hm hD f g
  refine ⟨integrable, (memLp_two_iff_integrable_sq_norm integrable.aestronglyMeasurable).mpr ?_⟩
  simpa only [Real.rpow_two] using
    bounded_L1_norm_power integrable B (fun ζ => (bound ζ).2) 2 (by norm_num)

theorem jointBilinear_eq_inverse_spectrum (m : Joint → ℝ) (hm : Measurable m)
    {D : ℝ} (hD : ∀ y, ‖m y‖ ≤ D) (f g : SchwartzMap E ℂ) :
    jointBilinear m f g = 𝓕⁻ (jointBilinearSpectrum m f g) := by
  funext x
  let A (y : Joint) := (m y : ℂ) * testCarrier f g x y
  have sheared := outputShear_measurePreserving.integrable_comp_of_integrable
    (amplitude_with_phase_integrable m hm hD f g x)
  rw [Measure.volume_eq_prod E E] at sheared
  calc
    jointBilinear m f g x = ∫ y : Joint, A y := rfl
    _ = ∫ y : Joint, (A ∘ outputShear) y := (outputShear_measurePreserving.integral_comp' A).symm
    _ = ∫ ζ : E, ∫ ξ : E, (A ∘ outputShear) (ζ, ξ) := by
      simpa only [Measure.volume_eq_prod E E] using integral_prod (A ∘ outputShear) sheared
    _ = 𝓕⁻ (jointBilinearSpectrum m f g) x := by
      rw [Real.fourierInv_eq']
      apply integral_congr_ae
      filter_upwards with ζ
      rw [smul_eq_mul, jointBilinearSpectrum, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ξ
      change (m (ζ - ξ, ξ) : ℂ) * testCarrier f g x (ζ - ξ, ξ) = _
      simp only [testCarrier, ← inner_add_left, sub_add_cancel]
      ring

theorem jointBilinear_fourierL2 (m : Joint → ℝ) (hm : Measurable m)
    {D : ℝ} (hD : ∀ y, ‖m y‖ ≤ D) (f g : SchwartzMap E ℂ) :
    ∃ hu : MemLp (jointBilinear m f g) 2 volume,
      (fourierL2Equiv (hu.toLp (jointBilinear m f g)) : E → ℂ) =ᵐ[volume]
        jointBilinearSpectrum m f g := by
  obtain ⟨integrable, square_integrable⟩ := jointBilinearSpectrum_integrable_memLp m hm hD f g
  let v := square_integrable.toLp (jointBilinearSpectrum m f g)
  let T := fourierL2Equiv (V := E)
  have physical : (T.symm v : E → ℂ) =ᵐ[volume] jointBilinear m f g := by
    rw [jointBilinear_eq_inverse_spectrum m hm hD f g]
    exact fourierL2Equiv_symm_eq_inverse_ae_of_integrable _ integrable square_integrable
  have hu := (Lp.memLp (T.symm v)).ae_eq physical
  have representative : hu.toLp (jointBilinear m f g) = T.symm v :=
    Lp.ext (hu.coeFn_toLp.trans physical.symm)
  refine ⟨hu, ?_⟩
  rw [representative]
  change (T (T.symm v) : E → ℂ) =ᵐ[volume] _
  rw [T.apply_symm_apply]
  exact square_integrable.coeFn_toLp

private theorem jointBilinearSpectrum_mul_output (m : Joint → ℝ) (c : E → ℝ)
    (f g : SchwartzMap E ℂ) (ζ : E) :
    jointBilinearSpectrum (fun y => c (y.1 + y.2) * m y) f g ζ =
      (c ζ : ℂ) * jointBilinearSpectrum m f g ζ := by
  unfold jointBilinearSpectrum
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [sub_add_cancel, Complex.ofReal_mul, mul_assoc]

theorem jointBilinear_fourierMultiplier_output (m : Joint → ℝ) (hm : Measurable m)
    {D : ℝ} (hD : ∀ y, ‖m y‖ ≤ D) (c : E → ℝ) (hc : Measurable c)
    (M : BoundedSymbol E) (hM : ∀ ζ, M ζ = (c ζ : ℂ)) (f g : SchwartzMap E ℂ) :
    ∃ hu : MemLp (jointBilinear m f g) 2 volume,
      (fourierMultiplier M (hu.toLp (jointBilinear m f g)) : E → ℂ) =ᵐ[volume]
        jointBilinear (fun y => c (y.1 + y.2) * m y) f g := by
  obtain ⟨hu, transform⟩ := jointBilinear_fourierL2 m hm hD f g
  refine ⟨hu, ?_⟩
  let v := symbolL2 M (fourierL2Equiv (hu.toLp (jointBilinear m f g)))
  let W (ζ : E) := M ζ * jointBilinearSpectrum m f g ζ
  have representative : (v : E → ℂ) =ᵐ[volume] W := by
    refine (symbolL2_ae M _).trans ?_
    filter_upwards [transform] with ζ h
    simp only [W, h]
  have hW := (Lp.memLp v).ae_eq representative
  have v_eq : v = hW.toLp W := Lp.ext (representative.trans hW.coeFn_toLp.symm)
  have integrable : Integrable W := (jointBilinearSpectrum_integrable_memLp m hm hD f g).1.bdd_mul
    M.measurable (Eventually.of_forall M.norm_le)
  change (fourierL2Equiv.symm v : E → ℂ) =ᵐ[volume] _
  rw [v_eq]
  refine (fourierL2Equiv_symm_eq_inverse_ae_of_integrable W integrable hW).trans (.of_forall ?_)
  intro x
  let a (y : Joint) := c (y.1 + y.2) * m y
  have measurable_a : Measurable a := (hc.comp (measurable_fst.add measurable_snd)).mul hm
  have bounded_a (y : Joint) : ‖a y‖ ≤ M.bound * D := by
    change ‖c (y.1 + y.2) * m y‖ ≤ M.bound * D
    rw [norm_mul, ← Complex.norm_real, ← hM (y.1 + y.2)]
    exact mul_le_mul (M.norm_le _) (hD y) (norm_nonneg _) M.bound_nonneg
  have spectrum_eq : jointBilinearSpectrum a f g = W := funext fun ζ => by
    rw [jointBilinearSpectrum_mul_output, ← hM]
  change 𝓕⁻ W x = jointBilinear a f g x
  rw [jointBilinear_eq_inverse_spectrum a measurable_a bounded_a f g, spectrum_eq]

end AnalysisFormalization.A02.FrequencySplit
