module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.BlockMultiplier

@[expose] public section

/-! # Mixed polynomial moments of a joint inverse Fourier kernel -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open MeasureTheory FourierTransform
open scoped ContDiff FourierTransform RealInnerProductSpace

private theorem weight_bound (r : ℝ) (hr : 0 ≤ r) (k : ℕ) : (1+r)^k ≤ 2^k*(1+r^k) := by
  by_cases small : r ≤ 1
  · calc
      _ ≤ (2:ℝ)^k := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) k) (pow_nonneg hr k)]
  · calc
      _ ≤ (2*r)^k := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 2^k*r^k := mul_pow ..
      _ ≤ _ := by nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤2) k]

private theorem schwartz_moment (K : SchwartzMap Freq8 ℂ) (k : ℕ) :
    Integrable (fun u => (1+‖u‖)^k * ‖K u‖) := by
  have majorant := (K.integrable.norm.add (K.integrable_pow_mul volume k)).const_mul ((2:ℝ)^k)
  have continuous : Continuous (fun u => (1+‖u‖)^k * ‖K u‖) :=
    ((continuous_const.add continuous_norm).pow k).mul K.continuous.norm
  refine majorant.mono' continuous.aestronglyMeasurable ?_
  filter_upwards with u
  change ‖(1+‖u‖)^k * ‖K u‖‖ ≤ 2^k*(‖K u‖+‖u‖^k*‖K u‖)
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right (weight_bound _ (norm_nonneg u) k) (norm_nonneg (K u))).trans_eq (by ring)

theorem blockKernel_mixed_moment (a : Joint → ℂ) (ha : HasCompactSupport a) (hs : ContDiff ℝ ∞ a) (j k : ℕ) :
    Integrable (fun y : Joint => (1+‖y.1‖)^j*(1+‖y.2‖)^k*‖blockKernel a y‖) := by
  let symbol : SchwartzMap Freq8 ℂ :=
    (ha.comp_homeomorph splitFreq.toHomeomorph).toSchwartzMap (hs.comp splitFreq.contDiff)
  let K := (fourierCLE ℂ (SchwartzMap Freq8 ℂ)).symm symbol
  have coe_kernel : (K : Freq8 → ℂ) = 𝓕⁻ (fun ξ : Freq8 => a (splitFreq ξ)) := SchwartzMap.fourierInv_coe symbol
  have pointwise (y : Joint) : blockKernel a y = K (splitFreq.symm y) := (congrFun coe_kernel (splitFreq.symm y)).symm
  have preserves := splitFreq_preserves_volume.symm splitFreq.toHomeomorph.toMeasurableEquiv
  have majorant := preserves.integrable_comp_of_integrable (schwartz_moment K (j+k))
  have continuous_kernel := (blockKernel_integrable a ha hs).2
  refine majorant.mono' (by fun_prop) ?_
  filter_upwards with y
  have sum_sq := splitFreq_inner (splitFreq.symm y) (splitFreq.symm y)
  simp only [real_inner_self_eq_norm_sq, ContinuousLinearEquiv.apply_symm_apply] at sum_sq
  have left : ‖y.1‖ ≤ ‖splitFreq.symm y‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith only [sum_sq, sq_nonneg ‖y.2‖])
  have right : ‖y.2‖ ≤ ‖splitFreq.symm y‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith only [sum_sq, sq_nonneg ‖y.1‖])
  change ‖(1+‖y.1‖)^j*(1+‖y.2‖)^k*‖blockKernel a y‖‖ ≤ (1+‖splitFreq.symm y‖)^(j+k) * ‖K (splitFreq.symm y)‖
  rw [Real.norm_of_nonneg (by positivity), pointwise, pow_add]
  gcongr

end AnalysisFormalization.A02.FrequencySplit
