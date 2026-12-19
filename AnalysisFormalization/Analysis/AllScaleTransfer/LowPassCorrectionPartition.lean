module

public import AnalysisFormalization.Analysis.AllScaleTransfer.LowPassCorrectionNormalized

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4100000

noncomputable section

namespace AnalysisFormalization.A05

open Finset
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A05.BoxFourier
open AnalysisFormalization.Analysis.CapFourier

def lowPassCorrectionShifts (C H : ℕ) : Finset ℤ :=
  Finset.Icc (-((C : ℤ)+1)) (H : ℤ)

theorem radianLowPassCorrectionBlock_factor (χ₀ : ℝ → ℝ) (A : E ≃L[ℝ] E)
    (C : ℕ) (M₀ : Joint → ℂ) (d : SchwartzMap E ℂ) (k j : ℤ) (p : Joint) :
    radianFixedShiftBoxBlock d (normalizedLowPassCorrection χ₀ A C M₀ k) k j p =
      radianLowPassCorrectionBlock χ₀ A C M₀ j p *
        ((integerRadialWindow (j+k) p.1 : ℂ) * d ((2 : ℝ)^(-j) • (-(p.1+p.2)))) := by
  unfold radianFixedShiftBoxBlock radianLowPassCorrectionBlock
  rw [normalizedLowPassCorrection_at_frequencies]
  ring

/-- On each high window, a fixed interval of first-slot shifts recovers the correction. -/
theorem exists_lowPassCorrection_fixedShift_partition {χ₀ : ℝ → ℝ}
    (L U l u : ℝ) (hL : 0 < L) (hU : 0 < U) (hl : 0 < l) (hu : 0 ≤ u) (hu1 : u < 1)
    (hOne : ∀ t, 0 ≤ t → t ≤ l → χ₀ t = 1) (hZero : ∀ t, u ≤ t → χ₀ t = 0) :
    ∃ C H : ℕ, 3 ≤ C ∧ 4*(U/L)/(2 : ℝ)^C ≤ l ∧
      ∀ (A : E ≃L[ℝ] E), (∀ x : E, ‖A x‖ ≤ U*‖x‖) →
      ∀ M₀ : Joint → ℂ,
      (∀ (j : ℤ) (p : Joint), radianLowPassCorrectionBlock χ₀ A C M₀ j p ≠ 0 →
        L*‖p.1‖ ≤ ‖A p.1‖ ∧ L*‖p.2‖ ≤ ‖A p.2‖) →
      ∀ (j : ℤ) (p : Joint),
        let d := lowPassCorrectionThirdProfile L U u hL hU hu1
        (∑ k ∈ lowPassCorrectionShifts C H,
          radianFixedShiftBoxBlock d (normalizedLowPassCorrection χ₀ A C M₀ k) k j p) =
          radianLowPassCorrectionBlock χ₀ A C M₀ j p := by
  obtain ⟨C, H, gap, thin, support⟩ := exists_radialRatioCorrection_finiteShifts
    (div_pos hL hU) (div_pos hU hL) hl hOne hZero
  refine ⟨C, H, gap, thin, ?_⟩
  intro A upper M₀ input j p d
  by_cases zero : radianLowPassCorrectionBlock χ₀ A C M₀ j p = 0
  · simp only [radianLowPassCorrectionBlock_factor, zero, zero_mul, Finset.sum_const_zero]
  obtain ⟨lower_p, lower_q⟩ := input j p zero
  have high_ne : integerRadialWindow j p.2 ≠ 0 := by
    intro high_zero
    exact zero (by simp only [radianLowPassCorrectionBlock, high_zero, Complex.ofReal_zero, zero_mul, mul_zero])
  have diff_ne : lowPassCorrectionDifference χ₀ A C j p.1 p.2 ≠ 0 := by
    intro diff_zero
    exact zero (by simp only [radianLowPassCorrectionBlock, diff_zero, Complex.ofReal_zero, mul_zero])
  have r_pos : 0 < (2 : ℝ)^j := by positivity
  obtain ⟨lower_band, upper_band⟩ := radialAnnularCutoff_nonzero r_pos high_ne
  have comparison := physical_ratio_compare_of_uniform_norms A hL hU
    ((show 0 < (2 : ℝ)^j/2 by positivity).trans lower_band) ⟨lower_p, upper p.1⟩ ⟨lower_q, upper p.2⟩
  have active := (support ((2 : ℝ)^j) r_pos p.1 p.2 (‖A p.1‖/‖A p.2‖)
    ⟨lower_band.le, upper_band.le⟩ comparison.1 comparison.2).2.2 diff_ne
  have first_ne : p.1 ≠ 0 := by
    intro first_zero
    have impossible : (L/U)/(2*(2 : ℝ)^C) < 0 := by
      simpa only [first_zero, map_zero, norm_zero, zero_div] using active.1
    exact (not_lt_of_ge (by positivity)) impossible
  have third_one : d ((2 : ℝ)^(-j) • (-(p.1+p.2))) = 1 :=
    lowPassCorrectionThirdProfile_at_dyadic A hL hU hu hu1 upper lower_p lower_q j
      ⟨lower_band.le, upper_band.le⟩ active.2.1
  let I := lowPassCorrectionShifts C H
  have outside (k : ℤ) (hk : k ∉ I) : integerRadialWindow (j+k) p.1 = 0 := by
    by_contra nonzero
    apply hk (active.2.2 k ?_)
    unfold integerRadialWindow at nonzero
    simpa only [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] using nonzero
  have partition := (Equiv.addLeft j).tsum_eq (fun k => integerRadialWindow k p.1)
  change (∑' k : ℤ, integerRadialWindow (j+k) p.1) = ∑' k : ℤ, integerRadialWindow k p.1 at partition
  rw [tsum_eq_sum outside, (integerRadialWindow_hasSum p.1).tsum_eq, ite_eq_right first_ne] at partition
  change (∑ k ∈ I, radianFixedShiftBoxBlock d (normalizedLowPassCorrection χ₀ A C M₀ k) k j p) = _
  simp only [radianLowPassCorrectionBlock_factor, third_one, mul_one, ← Finset.mul_sum, ← Complex.ofReal_sum]
  rw [partition, Complex.ofReal_one, mul_one]

end AnalysisFormalization.A05
