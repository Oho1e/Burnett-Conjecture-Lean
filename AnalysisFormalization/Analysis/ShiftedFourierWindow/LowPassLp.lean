module

public import AnalysisFormalization.Analysis.ShiftedFourierWindow.LowPassFourier

@[expose] public section

/-! # The maximal Lᵖ estimate for shifted Fourier windows -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.ShiftedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Set FourierTransform
open scoped ENNReal

theorem shiftedWindow_continuous (a f : SchwartzMap Space ℂ) (s : ℝ) (hs : 0<s) (q : Space) :
    Continuous (shiftedWindowOperator a f s q) := by
  let φ := (fourierCLE ℂ (SchwartzMap Space ℂ)).symm a
  let integrand (x y : Space) := ((s^4)⁻¹ • φ (s⁻¹ • (x-y)+q)) * f y
  have convolution : shiftedWindowOperator a f s q = fun x => ∫ y, integrand x y :=
    funext (shifted_window_physical a f s hs q)
  rw [convolution]
  let bound := ‖(s^4)⁻¹‖ * SchwartzMap.seminorm ℝ 0 0 φ
  refine continuous_of_dominated (bound := fun y => bound * ‖f y‖) ?_ ?_
    (f.integrable.norm.const_mul bound) ?_
  · intro x
    exact (show Continuous (integrand x) by dsimp only [integrand]; fun_prop).aestronglyMeasurable
  · intro x
    filter_upwards with y
    rw [show ‖integrand x y‖ = ‖(s^4)⁻¹‖ * ‖φ (s⁻¹ • (x-y)+q)‖ * ‖f y‖ by
      simp only [integrand, norm_mul, norm_smul]]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ φ _) (norm_nonneg _)) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun y => by dsimp only [integrand]; fun_prop

/-- The supremum of window magnitudes over all positive scales. -/
def maximalShiftedWindow (a f : SchwartzMap Space ℂ) (q x : Space) : ℝ≥0∞ :=
  ⨆ s : {s : ℝ // 0<s}, ‖shiftedWindowOperator a f s q x‖ₑ

theorem maximalShiftedWindow_measurable (a f : SchwartzMap Space ℂ) (q : Space) :
    Measurable (maximalShiftedWindow a f q) := by
  apply measurable_of_Ioi
  intro level
  have superlevel : (maximalShiftedWindow a f q) ⁻¹' Ioi level =
      ⋃ s : {s : ℝ // 0<s}, {x | level < ‖shiftedWindowOperator a f s q x‖ₑ} := by
    ext x
    simp only [mem_preimage, mem_Ioi, maximalShiftedWindow, lt_iSup_iff, mem_iUnion, mem_ofPred_eq]
  rw [superlevel]
  refine (isOpen_iUnion fun s : {s : ℝ // 0<s} => ?_).measurableSet
  exact isOpen_lt continuous_const (shiftedWindow_continuous a f s s.2 q).eNorm

theorem maximalShiftedWindow_Lp (a : SchwartzMap Space ℂ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (f : SchwartzMap Space ℂ) (q : Space) (p : ℝ), 1 < p →
      eLpNorm (maximalShiftedWindow a f q) (ENNReal.ofReal p) volume ≤
        (C * ENNReal.ofReal ((1+‖q‖)^5) * maximalConstant p ^ (1/p)) *
          eLpNorm (f : Space → ℂ) (ENNReal.ofReal p) volume := by
  let φ := (fourierCLE ℂ (SchwartzMap Space ℂ)).symm a
  obtain ⟨C, finite, kernel_bound⟩ := shifted_schwartz_kernel_maximal φ
  refine ⟨C, finite, ?_⟩
  intro f q p hp
  let g (y : Space) := ‖f y‖ₑ
  let D := C * ENNReal.ofReal ((1+‖q‖)^5)
  have measurable_g : Measurable g := f.continuous.measurable.eNorm
  have pointwise (x : Space) : maximalShiftedWindow a f q x ≤ D * centeredMax g x := by
    refine iSup_le fun s => ?_
    rw [shifted_window_physical a f s s.2 q]
    apply (eNorm_integral_le_lintegral_eNorm _).trans
    apply le_trans _ (kernel_bound g measurable_g q x s s.2)
    refine lintegral_mono fun y => le_of_eq ?_
    change ‖((s.val^4)⁻¹ • φ (s.val⁻¹ • (x-y)+q)) * f y‖ₑ =
      ENNReal.ofReal (‖φ (s.val⁻¹ • (x-y)+q)‖ / s.val^4) * g y
    rw [← ofReal_norm, norm_mul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (pow_pos s.2 _)), inv_mul_eq_div, ENNReal.ofReal_mul (by positivity)]
    rw [ofReal_norm]
  have estimate := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (μ := (volume : Measure Space))
    (f := maximalShiftedWindow a f q) (g := centeredMax g) (c := D) (ENNReal.ofReal p)
    (maximalShiftedWindow_measurable a f q).aestronglyMeasurable (Filter.Eventually.of_forall pointwise)
  have centered_bound := centeredMax_complex_Lp (f : Space → ℂ) f.continuous.measurable p hp
  calc
    _ ≤ D * eLpNorm (centeredMax g) (ENNReal.ofReal p) volume := estimate
    _ ≤ D * (maximalConstant p ^ (1/p) * eLpNorm (f : Space → ℂ) (ENNReal.ofReal p) volume) :=
      mul_le_mul_right centered_bound D
    _ = _ := (mul_assoc _ _ _).symm

end AnalysisFormalization.Analysis.ShiftedFourierWindow
