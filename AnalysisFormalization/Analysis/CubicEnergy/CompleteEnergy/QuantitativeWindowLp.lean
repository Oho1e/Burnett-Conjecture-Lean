module

public import AnalysisFormalization.Analysis.CubicEnergy.CompleteEnergy.QuantitativeWindowHormander
public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.MikhlinFinite
public import AnalysisFormalization.Analysis.SignedFourierWindow.SignWindowSum
public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonWeakType
public import AnalysisFormalization.Analysis.SignedFourierWindow.InterpolationMoment
public import AnalysisFormalization.Analysis.SignedFourierWindow.KernelBilinearDual

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open AnalysisFormalization.Analysis.SignedFourierWindow
open MeasureTheory AnalysisFormalization.Fourier
open scoped NNReal ENNReal

private def interpolationCoefficient (B H : ℝ) (p : ℝ) : ℝ≥0∞ :=
  let W : ℝ≥0∞ := 2*(4096+768*(ENNReal.ofReal B)^2+2*ENNReal.ofReal H)
  (ENNReal.ofReal ((2:ℝ)^p*p) *
    (W*ENNReal.ofReal (p-1)⁻¹ + (ENNReal.ofReal B)^2*ENNReal.ofReal (2-p)⁻¹))^(1/p)

private theorem interpolationCoefficient_lt_top (B H : ℝ) (p : ℝ) (hp : 1<p) :
    interpolationCoefficient B H p < ⊤ := by
  have p_pos : 0 < p := zero_lt_one.trans hp
  dsimp only [interpolationCoefficient]
  apply ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr p_pos.le)
  finiteness

private theorem convolution_weak_one (K : E → ℂ) (hK : Continuous K) (h2 : MemLp K 2 volume)
    (D : ℝ) (hD : ∀ z, ‖K z‖ ≤ D) (B : ℝ) (hB : 0 ≤ B)
    (test : ∀ f : SchwartzMap E ℂ, ∃ u : ComplexL2 E,
      (u : E → ℂ) =ᵐ[volume] kernelApply K f ∧ ‖u‖ ≤ B*‖f.toLp 2 volume‖)
    (H : ℝ) (hH : ∀ h : E, (∫⁻ z in {z : E | 2*‖h‖ ≤ ‖z‖}, ‖K (z-h)-K z‖ₑ) ≤ ENNReal.ofReal H)
    (f : E → ℂ) (hf : Integrable f) (level : ℝ) (hl : 0 < level) :
    ENNReal.ofReal level * volume {x | level < ‖kernelApply K f x‖} ≤
      (2*(4096+768*(ENNReal.ofReal B)^2+2*ENNReal.ofReal H))*∫⁻ y, ‖f y‖ₑ := by
  let g := hf.aestronglyMeasurable.mk f
  have hg : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have ae_eq : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have apply_eq (x : E) : kernelApply K f x = kernelApply K g x :=
    integral_congr_ae (ae_eq.mono fun y hy => congrArg (fun z => K (x-y) * z) hy)
  have integral_eq : (∫⁻ y, ‖g y‖ₑ) = ∫⁻ y, ‖f y‖ₑ :=
    lintegral_congr_ae (ae_eq.symm.fun_comp (fun z => ‖z‖ₑ))
  have weak := kernel_weak_type K hK h2 D hD B hB test (ENNReal.ofReal H) hH g hg (hf.congr ae_eq)
    level.toNNReal (Real.toNNReal_pos.mpr hl)
  change ENNReal.ofReal level * volume {x | ENNReal.ofReal level < ‖kernelApply K g x‖ₑ} ≤ _ at weak
  have levels : {x | ENNReal.ofReal level < ‖kernelApply K g x‖ₑ} =
      {x | level < ‖kernelApply K g x‖} := by
    ext x
    simp only [Set.mem_ofPred_eq, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl.le]
  simp_rw [apply_eq]
  rwa [levels, integral_eq] at weak

private theorem convolution_lower_Lp (K : E → ℂ) (hK : Continuous K) (hI : Integrable K)
    (h2 : MemLp K 2 volume) (D : ℝ) (hD : ∀ z, ‖K z‖ ≤ D) (B : ℝ) (hB : 0 ≤ B)
    (test : ∀ f : SchwartzMap E ℂ, ∃ u : ComplexL2 E,
      (u : E → ℂ) =ᵐ[volume] kernelApply K f ∧ ‖u‖ ≤ B*‖f.toLp 2 volume‖)
    (H : ℝ) (hH : ∀ h : E, (∫⁻ z in {z : E | 2*‖h‖ ≤ ‖z‖}, ‖K (z-h)-K z‖ₑ) ≤ ENNReal.ofReal H)
    (p : ℝ) (hp : 1<p) (hp2 : p<2) (f : E → ℂ) (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (kernelApply K f) (ENNReal.ofReal p) volume ≤
      interpolationCoefficient B H p * eLpNorm f (ENNReal.ofReal p) volume := by
  have strong := kernelApply_L2_extension K h2 B hB test
  have weak := convolution_weak_one K hK h2 D hD B hB test H hH
  apply kernelLp_exhaustion K hK hI D hD p hp.le _ _ f hf
  intro g hg hgi
  have moments := kernel_interpolation_moment K hK D hD _ (ENNReal.ofReal B) weak strong g hg hgi p hp hp2
  have p_pos : 0 < p := zero_lt_one.trans hp
  have power_nonneg : 0 ≤ 1 / p := (one_div_pos.mpr p_pos).le
  have estimate := ENNReal.rpow_le_rpow moments power_nonneg
  rw [ENNReal.mul_rpow_of_nonneg _ _ power_nonneg] at estimate
  have p_ne := (ENNReal.ofReal_pos.mpr p_pos).ne'
  have apply_meas : AEStronglyMeasurable (kernelApply K g) volume :=
    (measurable_kernelApply K g hK hg).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p_ne ENNReal.ofReal_ne_top apply_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal p_ne ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal p_pos.le]
  exact estimate

private theorem convolution_reflection (K : E → ℂ) (f : E → ℂ) :
    kernelApply (fun x => K (-x)) f = (kernelApply K (f ∘ Neg.neg)) ∘ Neg.neg := by
  funext x
  let g (y : E) := K (-x - y) * f (-y)
  change (∫ y, K (-(x - y)) * f y) = ∫ y, g y
  have reflected (y : E) : K (-(x - y)) * f y = g (-y) := by
    have h : -(x - y) = -x - -y := by abel
    simp only [g, h, neg_neg]
  simp_rw [reflected]
  exact (Measure.measurePreserving_neg (volume : Measure E)).integral_comp
    (LinearIsometryEquiv.neg ℝ (E := E)).toHomeomorph.measurableEmbedding g

private theorem reflected_norm_bound (K : E → ℂ) (hK : Continuous K) (p C : ℝ≥0∞)
    (est : ∀ f : E → ℂ, MemLp f p volume → eLpNorm (kernelApply K f) p volume ≤ C * eLpNorm f p volume)
    (f : E → ℂ) (hf : MemLp f p volume) :
    eLpNorm (kernelApply (fun x => K (-x)) f) p volume ≤ C * eLpNorm f p volume := by
  have preserves_measure := Measure.measurePreserving_neg (volume : Measure E)
  have reflected_mem := hf.comp_measurePreserving preserves_measure
  have reflected_apply : AEStronglyMeasurable (kernelApply K (f ∘ Neg.neg)) volume :=
    (kernelApply_measurable_ae K hK (f ∘ Neg.neg) reflected_mem.aestronglyMeasurable).aestronglyMeasurable
  rw [convolution_reflection, eLpNorm_comp_measurePreserving reflected_apply preserves_measure]
  calc
    _ ≤ C * eLpNorm (f ∘ Neg.neg) p volume := est _ reflected_mem
    _ = _ := by rw [eLpNorm_comp_measurePreserving hf.aestronglyMeasurable preserves_measure]

private theorem mikhlinBands_L2_test (a : SchwartzMap E ℂ) (ac : HasCompactSupport (a : E → ℂ))
    (cut : ∀ ξ, a ξ ≠ 0 → 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 2) (A : ℝ) (hA : 0 ≤ A) (sup : ∀ ξ, ‖a ξ‖ ≤ A)
    (t : ℝ) (ht : 0<t) (I : Finset ℕ) (f : SchwartzMap E ℂ) :
    let K := finiteWindowKernel ((FourierTransform.fourierCLE ℂ (SchwartzMap E ℂ)).symm a) t 0 I (fun _ => 1)
    ∃ u : ComplexL2 E, (u : E → ℂ) =ᵐ[volume] kernelApply K f ∧ ‖u‖ ≤ (2*A)*‖f.toLp 2 volume‖ := by
  intro K
  let F := f.toLp 2 volume
  let m := mikhlinBands a cut t ht I
  have seminorm_le : SchwartzMap.seminorm ℝ 0 0 a ≤ A :=
    SchwartzMap.seminorm_le_bound ℝ 0 0 a hA
      (by simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using sup)
  refine ⟨fourierMultiplier m F, mikhlinBands_test a ac cut t ht I f, ?_⟩
  exact (fourierMultiplier_norm_le m F).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left seminorm_le zero_le_two) (norm_nonneg _))

/-- A uniform Lᵖ estimate for finite window sums follows from the kernel
moment, the weighted derivative bound and the frequency supremum. -/
theorem unmodulated_window_all_Lp (A : ℝ) (hA : 0 ≤ A) (p : ℝ) (hp : 1<p) :
    ∃ V : ℝ≥0∞, V < ⊤ ∧ ∀ (a : SchwartzMap E ℂ), HasCompactSupport (a : E → ℂ) →
      (∀ ξ, a ξ ≠ 0 → 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 2) → (∀ ξ, ‖a ξ‖ ≤ A) →
      let φ := (FourierTransform.fourierCLE ℂ (SchwartzMap E ℂ)).symm a
      ((∫ z, ‖z‖ * ‖φ z‖) ≤ A) →
      (∀ z, (1+‖z‖)^5 * ‖fderiv ℝ φ z‖ ≤ A) →
      ∀ (t : ℝ), 0<t → ∀ (I : Finset ℕ) (f : E → ℂ), MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (kernelApply (finiteWindowKernel φ t 0 I (fun _ => 1)) f) (ENNReal.ofReal p) volume ≤
          V * eLpNorm f (ENNReal.ofReal p) volume := by
  let B := 2 * A
  have B_nonneg : 0 ≤ B := mul_nonneg zero_le_two hA
  let H := annularHormanderBound A
  have lower (r : ℝ) (hr : 1<r) (hr2 : r<2) (a : SchwartzMap E ℂ)
      (ac : HasCompactSupport (a : E → ℂ)) (cut : ∀ ξ, a ξ ≠ 0 → 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 2)
      (sup : ∀ ξ, ‖a ξ‖ ≤ A) :
      let φ := (FourierTransform.fourierCLE ℂ (SchwartzMap E ℂ)).symm a
      ((∫ z, ‖z‖ * ‖φ z‖) ≤ A) → (∀ z, (1+‖z‖)^5 * ‖fderiv ℝ φ z‖ ≤ A) →
      ∀ (t : ℝ), 0<t → ∀ (I : Finset ℕ) (f : E → ℂ), MemLp f (ENNReal.ofReal r) volume →
      eLpNorm (kernelApply (finiteWindowKernel φ t 0 I (fun _ => 1)) f) (ENNReal.ofReal r) volume ≤
        interpolationCoefficient B H r * eLpNorm f (ENNReal.ofReal r) volume := by
    intro φ moment derivative t ht I f hf
    let K := finiteWindowKernel φ t 0 I (fun _ => 1)
    obtain ⟨contK, intK, L2K, D, boundedK⟩ := finite_kernel_regular φ t ht 0 I (fun _ => 1)
    have hormander := kernel_hormander_enorm K intK H (unmodulated_window_hormander φ A hA moment derivative t ht I)
    exact convolution_lower_Lp K contK intK L2K D boundedK B B_nonneg
      (mikhlinBands_L2_test a ac cut A hA sup t ht I) H hormander r hr hr2 f hf
  rcases lt_trichotomy p 2 with p_lt | rfl | p_gt
  · exact ⟨interpolationCoefficient B H p, interpolationCoefficient_lt_top B H p hp, lower p hp p_lt⟩
  · refine ⟨ENNReal.ofReal B, ENNReal.ofReal_lt_top, ?_⟩
    intro a ac cut sup φ _ _ t ht I f hf
    let K := finiteWindowKernel φ t 0 I (fun _ => 1)
    obtain ⟨_, _, L2K, _, _⟩ := finite_kernel_regular φ t ht 0 I (fun _ => 1)
    have h := kernelApply_L2_extension K L2K B B_nonneg
      (mikhlinBands_L2_test a ac cut A hA sup t ht I) f (by simpa using hf)
    simpa using h
  · let r := p / (p - 1)
    have denominator : 0 < p - 1 := sub_pos.mpr hp
    have r_gt : 1 < r := (lt_div_iff₀ denominator).mpr (by linarith)
    have r_lt : r < 2 := (div_lt_iff₀ denominator).mpr (by linarith only [p_gt])
    refine ⟨interpolationCoefficient B H r, interpolationCoefficient_lt_top B H r r_gt, ?_⟩
    intro a ac cut sup φ moment derivative t ht I f hf
    let K := finiteWindowKernel φ t 0 I (fun _ => 1)
    obtain ⟨contK, intK, _, D, boundedK⟩ := finite_kernel_regular φ t ht 0 I (fun _ => 1)
    have dual := reflected_norm_bound K contK _ _ (lower r r_gt r_lt a ac cut sup moment derivative t ht I)
    exact kernelLp_of_reflected_conjugate K contK intK D boundedK p p_gt _ dual f hf

end AnalysisFormalization.A02.FrequencySplit
