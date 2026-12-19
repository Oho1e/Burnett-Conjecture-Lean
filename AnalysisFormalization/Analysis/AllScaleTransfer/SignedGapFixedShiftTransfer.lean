module

public import AnalysisFormalization.Analysis.AllScaleTransfer.SignedRadianGapSeries
public import AnalysisFormalization.Analysis.AllScaleTransfer.FixedShiftRadianBoxTransfer

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A05

open Filter MeasureTheory
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A05.BoxFourier
open AnalysisFormalization.Analysis.CapFourier (radianTrilinearForm)

/-- The fixed-shift box realizes the signed-gap form on the active Fourier windows. -/
theorem radianTrilinearForm_signedGap_eq_fixedShiftBoxForm
    (m : Joint → ℂ) (d : SchwartzMap E ℂ) (G : BoxSpace → ℂ)
    (k : ℤ) (f g h : SchwartzMap E ℂ)
    (hMatch : ∀ (j : ℤ) (p : Joint), radianWeight (fun _ => 1) f g h p ≠ 0 →
      integerRadialWindow (j+k) p.1 ≠ 0 → integerRadialWindow j p.2 ≠ 0 →
      G (joinedInputs ((2 : ℝ)^(-(j+k)) • p.1) ((2 : ℝ)^(-j) • p.2)) *
        d ((2 : ℝ)^(-j) • (-(p.1+p.2))) = m p) :
    radianTrilinearForm (radianSignedGapSymbol m k) f g h =
      radianFixedShiftBoxForm d G k f g h := by
  unfold radianFixedShiftBoxForm radianTrilinearForm
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  let W := radianWeight (fun _ => 1) f g h p
  change radianSignedGapSymbol m k p * W =
    (∑' j : ℤ, radianFixedShiftBoxBlock d G k j p) * W
  by_cases zero : W = 0
  · simp only [zero, mul_zero]
  apply congrArg (fun z : ℂ => z * W)
  obtain ⟨I, _, outside⟩ := exists_integerRadialWindow_support_card_le_three p.2
  have window_zero (j : ℤ) (hj : j ∉ I) : integerRadialWindow (j+k) p.1 *
      integerRadialWindow j p.2 = 0 := by rw [outside j hj, mul_zero]
  have block_zero (j : ℤ) (hj : j ∉ I) : radianFixedShiftBoxBlock d G k j p = 0 := by
    simp only [radianFixedShiftBoxBlock, outside j hj, Complex.ofReal_zero, mul_zero, zero_mul]
  rw [radianSignedGapSymbol, tsum_eq_sum (s := I) window_zero, tsum_eq_sum (s := I) block_zero,
    Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold radianFixedShiftBoxBlock
  by_cases low_zero : integerRadialWindow (j+k) p.1 = 0
  · simp only [low_zero, Complex.ofReal_zero, mul_zero, zero_mul]
  by_cases high_zero : integerRadialWindow j p.2 = 0
  · simp only [high_zero, Complex.ofReal_zero, mul_zero, zero_mul]
  rw [← hMatch j p zero low_zero high_zero, Complex.ofReal_mul]
  ring

end AnalysisFormalization.A05
