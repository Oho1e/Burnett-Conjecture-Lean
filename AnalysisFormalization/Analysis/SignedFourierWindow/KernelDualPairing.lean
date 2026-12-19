module

public import AnalysisFormalization.Analysis.SignedFourierWindow.KernelLpExhaustion
public import Mathlib.Analysis.Convolution

@[expose] public section

/-! # The bilinear pairing with the reflected convolution kernel -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory
open scoped ENNReal

theorem kernelApply_bilinear_reflection (K : Space → ℂ) (hK : Continuous K)
    (D : ℝ) (hD : ∀ z, ‖K z‖ ≤ D) (f h : Space → ℂ) (mf : Measurable f) (mh : Measurable h)
    (hf : Integrable f) (hh : Integrable h) :
    (∫ x, kernelApply K f x * h x) = ∫ y, f y * kernelApply (fun z => K (-z)) h y := by
  let H (x y : Space) := K (x-y) * f y * h x
  have kernel_measurable : Measurable (fun z : Space × Space => K (z.1-z.2)) :=
    hK.measurable.comp (measurable_fst.sub measurable_snd)
  have measurable : Measurable (fun z : Space × Space => H z.1 z.2) :=
    (kernel_measurable.mul (mf.comp measurable_snd)).mul (mh.comp measurable_fst)
  have integrable : Integrable (fun z : Space × Space => H z.1 z.2) (volume.prod volume) := by
    refine ((hh.norm.mul_prod hf.norm).const_mul D).mono' measurable.aestronglyMeasurable ?_
    filter_upwards with z
    change ‖K (z.1-z.2) * f z.2 * h z.1‖ ≤ D * (‖h z.1‖ * ‖f z.2‖)
    rw [norm_mul, norm_mul, mul_comm (‖h z.1‖) (‖f z.2‖), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hD (z.1-z.2)) (norm_nonneg _)) (norm_nonneg _)
  calc
    _ = ∫ x, ∫ y, H x y := integral_congr_ae (Filter.Eventually.of_forall fun x => (integral_mul_const _ _).symm)
    _ = ∫ y, ∫ x, H x y := integral_integral_swap integrable
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [kernelApply, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [H, neg_sub]
      ring

theorem kernelApply_L1_bounded (K : Space → ℂ) (hK : Integrable K) (D : ℝ) (hD : ∀ z, ‖K z‖ ≤ D)
    (f : Space → ℂ) (hf : Integrable f) : Integrable (kernelApply K f) ∧
    ∀ x, ‖kernelApply K f x‖ ≤ D * ∫ y, ‖f y‖ := by
  constructor
  · have eq : kernelApply K f = MeasureTheory.convolution f K (ContinuousLinearMap.mul ℂ ℂ) volume := by
      funext x
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)
    rw [eq]
    exact hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hK
  · intro x
    calc
      _ ≤ ∫ y, ‖K (x-y) * f y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, D * ‖f y‖ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _)
          (hf.norm.const_mul D) ?_
        filter_upwards with y
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hD (x-y)) (norm_nonneg _)
      _ = _ := integral_const_mul _ _

end AnalysisFormalization.Analysis.SignedFourierWindow
