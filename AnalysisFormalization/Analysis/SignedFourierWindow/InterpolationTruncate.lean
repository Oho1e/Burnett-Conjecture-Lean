module

public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonWeakEstimate

@[expose] public section

/-! # Splitting a convolution input at a positive level -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal (Space upperTail)
open MeasureTheory Set
open scoped ENNReal

/-- The upper part has the L¹ tail mass. The lower part has the truncated square mass. -/
theorem kernel_height_split (K : Space → ℂ) (hK : Continuous K) (D : ℝ) (hD : ∀ z, ‖K z‖ ≤ D)
    (f : Space → ℂ) (hm : Measurable f) (hf : Integrable f) (t : ℝ) (ht : 0 < t) :
    ∃ (h l : Space → ℂ), Integrable h ∧ Measurable l ∧ MemLp l 2 volume ∧
      (∀ x, kernelApply K f x = kernelApply K h x + kernelApply K l x) ∧
      (∫⁻ x, ‖h x‖ₑ) = (∫⁻ x, upperTail (fun y => ENNReal.ofReal ‖f y‖) (ENNReal.ofReal t) x) ∧
      (eLpNorm l 2 volume) ^ 2 =
        ∫⁻ x in {x : Space | ‖f x‖ ≤ t}, (ENNReal.ofReal ‖f x‖) ^ 2 := by
  classical
  let H : Set Space := {x | t < ‖f x‖}
  let L : Set Space := {x | ‖f x‖ ≤ t}
  have hH : MeasurableSet H := measurableSet_lt measurable_const hm.norm
  have hL : MeasurableSet L := measurableSet_le hm.norm measurable_const
  let h := H.indicator f
  let l := L.indicator f
  have hi : Integrable h := hf.indicator hH
  have li : Integrable l := hf.indicator hL
  have lm : Measurable l := hm.indicator hL
  have cutoff (x : Space) : ‖l x‖ ≤ t := by
    by_cases hx : x ∈ L
    · simpa only [l, indicator_of_mem hx] using (show ‖f x‖ ≤ t from hx)
    · simp only [l, indicator_of_notMem hx, norm_zero]
      exact ht.le
  have l2 : MemLp l 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm lm.aestronglyMeasurable).mpr
    refine (li.norm.const_mul t).mono' (lm.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with x
    change ‖‖l x‖ ^ 2‖ ≤ t * ‖l x‖
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (cutoff x) (norm_nonneg _)
  refine ⟨h, l, hi, lm, l2, ?_, ?_, ?_⟩
  · intro x
    have partition (y : Space) : f y = h y + l y := by
      by_cases hy : t < ‖f y‖
      · simp [h, l, H, L, hy, not_le.mpr hy]
      · simp [h, l, H, L, hy, not_lt.mp hy]
    calc
      kernelApply K f x = ∫ y, (K (x - y) * h y + K (x - y) * l y) := by
        apply integral_congr_ae
        filter_upwards with y
        rw [partition y, mul_add]
      _ = _ := integral_add (kernel_integrand K hK D hD hi x) (kernel_integrand K hK D hD li x)
  · refine lintegral_congr fun x => ?_
    change ‖h x‖ₑ = if ENNReal.ofReal t < ENNReal.ofReal ‖f x‖ then ENNReal.ofReal ‖f x‖ else 0
    by_cases hx : t < ‖f x‖
    · have above := (ENNReal.ofReal_lt_ofReal_iff (ht.trans hx)).mpr hx
      rw [ite_eq_left above, show h x = f x from indicator_of_mem (show x ∈ H from hx) f, ofReal_norm]
    · have below := not_lt_of_ge (ENNReal.ofReal_le_ofReal (not_lt.mp hx))
      rw [ite_eq_right below, show h x = 0 from indicator_of_notMem (show x ∉ H from hx) f, eNorm_zero]
  · have square : eLpNorm l 2 volume ^ 2 = ∫⁻ x, ‖l x‖ₑ ^ 2 := by
      simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) lm.aestronglyMeasurable
    rw [square, ← lintegral_indicator hL]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ L <;> simp [l, hx, ofReal_norm]

end AnalysisFormalization.Analysis.SignedFourierWindow
