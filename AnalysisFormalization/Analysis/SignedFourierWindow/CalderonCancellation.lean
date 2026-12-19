module

public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonColumn

@[expose] public section

/-! # Convolution with a mean-zero block -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Metric Set
open scoped ENNReal

def kernelApply (K b : Space → ℂ) (x : Space) : ℂ := ∫ y, K (x-y)*b y

theorem kernel_integrand (K : Space → ℂ) (hK : Continuous K) (D : ℝ) (hD : ∀ z, ‖K z‖ ≤ D)
    {b : Space → ℂ} (hb : Integrable b) (x : Space) : Integrable (fun y : Space => K (x-y)*b y) :=
  hb.bdd_mul (hK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => hD (x-y))

theorem kernel_bad_block_exterior (K : Space → ℂ) (hK : Continuous K) (D : ℝ) (hD : ∀ z, ‖K z‖ ≤ D)
    (A : ℝ≥0∞) (hA : ∀ h : Space, (∫⁻ z in {z : Space | 2*‖h‖ ≤ ‖z‖}, ‖K (z-h)-K z‖ₑ) ≤ A)
    (b : Space → ℂ) (hm : Measurable b) (hb : Integrable b) (hz : (∫ y, b y) = 0)
    (p : Space) (r : ℝ) (hs : ∀ y ∉ closedBall p (4*r), b y = 0) :
    (∫⁻ x in (closedBall p (8*r))ᶜ, ‖kernelApply K b x‖ₑ) ≤ A * ∫⁻ y, ‖b y‖ₑ := by
  let S := (closedBall p (8*r))ᶜ
  let F (x y : Space) := ‖K (x-y)-K (x-p)‖ₑ * ‖b y‖ₑ
  have cancellation (x : Space) : kernelApply K b x = ∫ y, (K (x-y)-K (x-p))*b y := by
    simp_rw [sub_mul]
    rw [integral_sub (kernel_integrand K hK D hD hb x) (hb.const_mul (K (x-p))),
      integral_const_mul, hz, mul_zero, sub_zero]
    rfl
  have majorization (x : Space) : ‖kernelApply K b x‖ₑ ≤ ∫⁻ y, F x y := by
    rw [cancellation]
    simpa only [F, eNorm_mul] using eNorm_integral_le_lintegral_eNorm
      (μ := (volume : Measure Space)) (fun y : Space => (K (x-y)-K (x-p))*b y)
  have continuous_diff : Continuous (fun z : Space × Space => K (z.1-z.2)-K (z.1-p)) :=
    (hK.comp (continuous_fst.sub continuous_snd)).sub (hK.comp (continuous_fst.sub continuous_const))
  have joint : Measurable (Function.uncurry F) := continuous_diff.measurable.eNorm.mul (hm.comp measurable_snd).eNorm
  have column (y : Space) : (∫⁻ x in S, F x y) ≤ A * ‖b y‖ₑ := by
    by_cases hy : y ∈ closedBall p (4*r)
    · change (∫⁻ x in S, ‖K (x-y)-K (x-p)‖ₑ * ‖b y‖ₑ) ≤ _
      rw [lintegral_mul_const' _ _ eNorm_ne_top]
      exact mul_le_mul_left (exterior_kernel_column K A hA p y r hy) _
    · simp [F, hs y hy]
  calc
    _ ≤ ∫⁻ x in S, ∫⁻ y, F x y := lintegral_mono majorization
    _ = ∫⁻ y, ∫⁻ x in S, F x y := lintegral_lintegral_swap joint.aemeasurable
    _ ≤ ∫⁻ y, A * ‖b y‖ₑ := lintegral_mono column
    _ = _ := lintegral_const_mul _ hm.eNorm

end AnalysisFormalization.Analysis.SignedFourierWindow
