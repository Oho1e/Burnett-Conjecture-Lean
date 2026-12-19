module

public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonSplit
public import AnalysisFormalization.Analysis.SignedFourierWindow.SignedWindowOperator

@[expose] public section

/-! # Kernel differences on the complement of an enlarged ball -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Metric Set
open scoped ENNReal

theorem exterior_kernel_column (K : Space → ℂ) (A : ℝ≥0∞)
    (hK : ∀ h : Space, (∫⁻ z in {z : Space | 2*‖h‖ ≤ ‖z‖}, ‖K (z-h)-K z‖ₑ) ≤ A)
    (p y : Space) (r : ℝ) (hy : y ∈ closedBall p (4*r)) :
    (∫⁻ x in (closedBall p (8*r))ᶜ, ‖K (x-y)-K (x-p)‖ₑ) ≤ A := by
  let outside := (closedBall p (8*r))ᶜ
  let translated := {z : Space | 2*‖y-p‖ ≤ ‖z‖}
  let difference (z : Space) := ‖K (z-(y-p))-K z‖ₑ
  have measurable_outside : MeasurableSet outside := measurableSet_closedBall.compl
  have measurable_translated : MeasurableSet translated := (isClosed_le continuous_const continuous_norm).measurableSet
  have comparison (x : Space) : outside.indicator (fun w => ‖K (w-y)-K (w-p)‖ₑ) x ≤
      translated.indicator difference (x-p) := by
    by_cases hx : x ∈ outside
    · have far : 8*r < ‖x-p‖ := by simpa only [outside, mem_compl_iff, mem_closedBall, not_le, dist_eq_norm] using hx
      have close : ‖y-p‖ ≤ 4*r := by simpa only [mem_closedBall, dist_eq_norm] using hy
      have inside : x-p ∈ translated := by
        change 2*‖y-p‖ ≤ ‖x-p‖
        linarith
      rw [indicator_of_mem hx, indicator_of_mem inside]
      simp only [difference, sub_sub_sub_cancel_right, le_refl]
    · rw [indicator_of_notMem hx]
      exact zero_le
  have preserve := measurePreserving_add_right (volume : Measure Space) (-p)
  rw [← lintegral_indicator measurable_outside]
  calc
    _ ≤ ∫⁻ x, translated.indicator difference (x-p) := lintegral_mono comparison
    _ = ∫⁻ z in translated, difference z := by
      rw [← lintegral_indicator measurable_translated]
      simpa only [sub_eq_add_neg] using preserve.lintegral_comp_emb
        (Homeomorph.addRight (-p)).measurableEmbedding (translated.indicator difference)
    _ ≤ A := hK (y-p)

theorem kernel_hormander_enorm (K : Space → ℂ) (hI : Integrable K) (C : ℝ)
    (bound : ∀ h : Space, (∫ z in {z : Space | 2*‖h‖ ≤ ‖z‖}, ‖K (z-h)-K z‖) ≤ C) (h : Space) :
    (∫⁻ z in {z : Space | 2*‖h‖ ≤ ‖z‖}, ‖K (z-h)-K z‖ₑ) ≤ ENNReal.ofReal C := by
  have shifted : Integrable (fun z : Space => K (z-h)) := by
    simp only [sub_eq_add_neg]
    exact ((measurePreserving_add_right (volume : Measure Space) (-h)).integrable_comp_emb
      (Homeomorph.addRight (-h)).measurableEmbedding (g := K)).2 hI
  have integrable_difference : IntegrableOn (fun z : Space => K (z-h)-K z) {z : Space | 2*‖h‖ ≤ ‖z‖} :=
    (shifted.sub hI).integrableOn
  rw [← ofReal_integral_norm_eq_lintegral_eNorm integrable_difference]
  exact ENNReal.ofReal_le_ofReal (bound h)

end AnalysisFormalization.Analysis.SignedFourierWindow
