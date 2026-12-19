module

public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.CMBilinearDualDensity
public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.MikhlinPartition

@[expose] public section

/-! # Annular approximation of Fourier inputs -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit.CMBilinearDual

open FourierTransform MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace Topology

def inputCutoffRadius (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem radius_one_le (n : ℕ) : 1 ≤ inputCutoffRadius n := by
  unfold inputCutoffRadius
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

theorem inputCutoffRadius_pos (n : ℕ) : 0 < inputCutoffRadius n :=
  zero_lt_one.trans_le (radius_one_le n)

/-- The two dilations cut off frequencies near zero and outside a bounded annulus. -/
def inputAnnularMask (n : ℕ) (ξ : E) : ℝ :=
  mikhlinBall ((inputCutoffRadius n)⁻¹ • ξ) - mikhlinBall (inputCutoffRadius n • ξ)

theorem inputAnnularMask_contDiff (n : ℕ) : ContDiff ℝ ∞ (inputAnnularMask n) :=
  (mikhlinBall.contDiff.comp (ContDiff.const_smul (inputCutoffRadius n)⁻¹ contDiff_id)).sub
    (mikhlinBall.contDiff.comp (ContDiff.const_smul (inputCutoffRadius n) contDiff_id))

theorem inputAnnularMask_norm_le (n : ℕ) (ξ : E) : ‖inputAnnularMask n ξ‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  unfold inputAnnularMask
  constructor <;> linarith [mikhlinBall.nonneg (x := (inputCutoffRadius n)⁻¹ • ξ),
    mikhlinBall.le_one (x := (inputCutoffRadius n)⁻¹ • ξ), mikhlinBall.nonneg (x := inputCutoffRadius n • ξ),
    mikhlinBall.le_one (x := inputCutoffRadius n • ξ)]

private theorem bump_one {ξ : E} (h : ‖ξ‖ ≤ 1) : mikhlinBall ξ = 1 :=
  mikhlinBall.one_of_mem_closedBall (by simpa only [mikhlinBall, mem_closedBall, dist_zero_right] using h)

private theorem bump_zero {ξ : E} (h : 2 ≤ ‖ξ‖) : mikhlinBall ξ = 0 :=
  mikhlinBall.zero_of_le_dist (by simpa only [mikhlinBall, dist_zero_right] using h)

private theorem dilations_order (n : ℕ) (ξ : E) :
    ‖(inputCutoffRadius n)⁻¹ • ξ‖ ≤ ‖inputCutoffRadius n • ξ‖ := by
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (inputCutoffRadius_pos n).le),
    Real.norm_of_nonneg (inputCutoffRadius_pos n).le]
  exact mul_le_mul_of_nonneg_right
    ((inv_le_one_of_one_le₀ (radius_one_le n)).trans (radius_one_le n)) (norm_nonneg _)

theorem CMBilinearDualCutoffAux.mask_near_zero (n : ℕ) {ξ : E} (h : ‖ξ‖ ≤ (inputCutoffRadius n)⁻¹) :
    inputAnnularMask n ξ = 0 := by
  have positive := inputCutoffRadius_pos n
  have small : ‖inputCutoffRadius n • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg positive.le]
    exact (mul_le_mul_of_nonneg_left h positive.le).trans_eq (mul_inv_cancel₀ positive.ne')
  rw [inputAnnularMask, bump_one ((dilations_order n ξ).trans small), bump_one small, sub_self]

open CMBilinearDualCutoffAux

theorem CMBilinearDualCutoffAux.mask_far_zero (n : ℕ) {ξ : E} (h : 2 * inputCutoffRadius n ≤ ‖ξ‖) :
    inputAnnularMask n ξ = 0 := by
  have positive := inputCutoffRadius_pos n
  have large : 2 ≤ ‖(inputCutoffRadius n)⁻¹ • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr positive.le), ← div_eq_inv_mul]
    exact (le_div_iff₀ positive).mpr h
  rw [inputAnnularMask, bump_zero large, bump_zero (large.trans (dilations_order n ξ)), sub_self]

theorem inputAnnularMask_eventually_one {ξ : E} (hn : ξ ≠ 0) :
    ∀ᶠ n : ℕ in atTop, inputAnnularMask n ξ = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max ‖ξ‖ (2 / ‖ξ‖))
  filter_upwards [eventually_ge_atTop N] with n hnN
  have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
  have radius : max ‖ξ‖ (2 / ‖ξ‖) ≤ inputCutoffRadius n := by
    unfold inputCutoffRadius
    linarith
  have positive := inputCutoffRadius_pos n
  have small : ‖(inputCutoffRadius n)⁻¹ • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr positive.le), ← div_eq_inv_mul]
    exact (div_le_one positive).mpr ((le_max_left _ _).trans radius)
  have large : 2 ≤ ‖inputCutoffRadius n • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg positive.le]
    exact (div_le_iff₀ (norm_pos_iff.mpr hn)).mp ((le_max_right _ _).trans radius)
  rw [inputAnnularMask, bump_one small, bump_zero large, sub_zero]

def CMBilinearDualCutoffAux.maskedSpectrum (F : E → ℂ) (hF : ContDiffOn ℝ ∞ F {ξ | ξ ≠ 0}) (n : ℕ) :
    SchwartzMap E ℂ := by
  let A (ξ : E) := (inputAnnularMask n ξ : ℂ) * F ξ
  have compact : HasCompactSupport A := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (2 * inputCutoffRadius n))
    intro ξ hξ
    by_contra outside
    have large : 2 * inputCutoffRadius n < ‖ξ‖ := by
      simpa only [mem_closedBall, dist_zero_right, not_le] using outside
    exact hξ (by simp [A, mask_far_zero n large.le])
  have smooth : ContDiff ℝ ∞ A := by
    apply contDiff_iff_contDiffAt.mpr
    intro ξ
    by_cases hξ : ξ = 0
    · subst ξ
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (0 : ℂ)) 0).congr_of_eventuallyEq
      filter_upwards [ball_mem_nhds (0 : E) (inv_pos.mpr (inputCutoffRadius_pos n))] with y hy
      have small : ‖y‖ < (inputCutoffRadius n)⁻¹ := by simpa only [mem_ball, dist_zero_right] using hy
      simp [A, mask_near_zero n small.le]
    · have smooth_mask := (Complex.ofRealCLM.contDiff.comp (inputAnnularMask_contDiff n)).contDiffAt (x := ξ)
      exact smooth_mask.mul (hF.contDiffAt (isOpen_compl_singleton.mem_nhds hξ))
  exact compact.toSchwartzMap smooth

/-- Pull the smooth compact annular spectrum back to a Schwartz input. -/
def annularInput (F : E → ℂ) (hF : ContDiffOn ℝ ∞ F {ξ | ξ ≠ 0}) (n : ℕ) : SchwartzMap E ℂ :=
  (fourierCLE ℂ (SchwartzMap E ℂ)).symm (maskedSpectrum F hF n)

theorem annularInput_fourier (F : E → ℂ) (hF : ContDiffOn ℝ ∞ F {ξ | ξ ≠ 0}) (n : ℕ) (ξ : E) :
    𝓕 (annularInput F hF n : E → ℂ) ξ = (inputAnnularMask n ξ : ℂ) * F ξ :=
  congrArg (fun f : SchwartzMap E ℂ => f ξ)
    ((fourierCLE ℂ (SchwartzMap E ℂ)).apply_symm_apply (maskedSpectrum F hF n))

theorem annularInput_eq_inverse (F : E → ℂ) (hF : ContDiffOn ℝ ∞ F {ξ | ξ ≠ 0}) (n : ℕ) :
    (annularInput F hF n : E → ℂ) = 𝓕⁻ (fun ξ => (inputAnnularMask n ξ : ℂ) * F ξ) :=
  SchwartzMap.fourierInv_coe (maskedSpectrum F hF n)

private theorem annular_mask_ae :
    ∀ᵐ ξ ∂(volume : Measure E), ∀ᶠ n : ℕ in atTop, inputAnnularMask n ξ = 1 := by
  filter_upwards [(Set.countable_singleton (0 : E)).ae_notMem volume] with ξ hξ
  exact inputAnnularMask_eventually_one hξ

/-- The cutoffs converge to the exact spectrum in frequency L¹. -/
theorem annularInput_fourier_L1 (F : E → ℂ) (hF : ContDiffOn ℝ ∞ F {ξ | ξ ≠ 0}) (hi : Integrable F) :
    Tendsto (fun n => eLpNorm ((𝓕 (annularInput F hF n : E → ℂ)) - F) 1 volume) atTop (𝓝 0) := by
  let G (n : ℕ) (ξ : E) := (inputAnnularMask n ξ : ℂ) * F ξ
  have convergence : ∀ᵐ ξ ∂(volume : Measure E), Tendsto (fun n => G n ξ) atTop (𝓝 (F ξ)) :=
    annular_mask_ae.mono fun ξ h => tendsto_const_nhds.congr' (h.mono fun n hn => by
      simp only [G, hn, Complex.ofReal_one, one_mul])
  have measurable_G (n : ℕ) : AEStronglyMeasurable (G n) volume :=
    (Complex.continuous_ofReal.comp (inputAnnularMask_contDiff n).continuous).aestronglyMeasurable.mul
      hi.aestronglyMeasurable
  have bound (n : ℕ) (ξ : E) : ‖G n ξ‖ ≤ ‖F ξ‖ := by
    dsimp only [G]
    rw [norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (inputAnnularMask_norm_le n ξ)
  have norm_eq (n : ℕ) : eLpNorm ((𝓕 (annularInput F hF n : E → ℂ)) - F) 1 volume =
      ∫⁻ ξ, ENNReal.ofReal ‖G n ξ - F ξ‖ := by
    rw [show 𝓕 (annularInput F hF n : E → ℂ) = G n from funext (annularInput_fourier F hF n)]
    rw [eLpNorm_one_eq_lintegral_eNorm ((measurable_G n).sub hi.aestronglyMeasurable)]
    simp only [Pi.sub_apply, ofReal_norm]
  simpa only [norm_eq] using tendsto_lintegral_norm_of_dominated_convergence
    measurable_G hi.norm.hasFiniteIntegral (fun n => Eventually.of_forall (bound n)) convergence

/-- The inverse integral of the cutoff spectrum converges at every physical point. -/
theorem annularInput_tendsto_pointwise (F : E → ℂ) (hF : ContDiffOn ℝ ∞ F {ξ | ξ ≠ 0})
    (hi : Integrable F) (x : E) :
    Tendsto (fun n => annularInput F hF n x) atTop (𝓝 (𝓕⁻ F x)) := by
  let w (ξ : E) := Complex.exp ((↑(2 * Real.pi * inner ℝ ξ x) : ℂ) * Complex.I)
  have continuous_w : Continuous w := by
    dsimp only [w]
    fun_prop
  have norm_w (ξ : E) : ‖w ξ‖ = 1 := by simp [w, Complex.norm_exp]
  simp_rw [show ∀ n, annularInput F hF n x =
      𝓕⁻ (fun ξ => (inputAnnularMask n ξ : ℂ) * F ξ) x from
    fun n => congrFun (annularInput_eq_inverse F hF n) x, Real.fourierInv_eq', smul_eq_mul]
  refine tendsto_integral_of_dominated_convergence (fun ξ => ‖F ξ‖) (fun n => ?_) hi.norm
    (fun n => Eventually.of_forall fun ξ => ?_) (annular_mask_ae.mono fun ξ h => ?_)
  · exact continuous_w.aestronglyMeasurable.mul
      ((Complex.continuous_ofReal.comp (inputAnnularMask_contDiff n).continuous).aestronglyMeasurable.mul
        hi.aestronglyMeasurable)
  · change ‖w ξ * ((inputAnnularMask n ξ : ℂ) * F ξ)‖ ≤ ‖F ξ‖
    rw [norm_mul, norm_w, one_mul, norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (inputAnnularMask_norm_le n ξ)
  · apply tendsto_const_nhds.congr'
    filter_upwards [h] with n hn
    rw [hn, Complex.ofReal_one, one_mul]

end AnalysisFormalization.A02.FrequencySplit.CMBilinearDual
