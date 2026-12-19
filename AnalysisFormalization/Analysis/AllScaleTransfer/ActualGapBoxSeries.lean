module

public import AnalysisFormalization.Analysis.AllScaleTransfer.GapBoxSeries
public import AnalysisFormalization.Analysis.AllScaleTransfer.LowRatioSplit

@[expose] public section

/-! # The box expansion evaluated at dyadically scaled frequency pairs -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

namespace AnalysisFormalization.A05.BoxFourier

open Set Metric MeasureTheory AnalysisFormalization.Analysis
open scoped ContDiff

def gapRatio (A : Frequency ≃L[ℝ] Frequency) (s : ℕ) (ζ υ : Frequency) : ℝ :=
  radialGapDecay s * (‖A ζ‖ / ‖A υ‖)

theorem gapRatio_eq_physical (A : Frequency ≃L[ℝ] Frequency) (j : ℤ) (s : ℕ)
    (ζ υ : Frequency) (hυ : υ ≠ 0) :
    gapRatio A s ζ υ =
      ‖A (((2 : ℝ)^(j - (s : ℤ))) • ζ)‖ / ‖A (((2 : ℝ)^j) • υ)‖ := by
  have twoPos : 0 < (2 : ℝ) := by norm_num
  have scalePos : 0 < (2 : ℝ)^j := zpow_pos twoPos _
  have gapPos : 0 < (2 : ℝ)^s := pow_pos twoPos _
  have denominator : ‖A υ‖ ≠ 0 := by
    intro zero
    exact hυ (A.injective ((norm_eq_zero.mp zero).trans A.map_zero.symm))
  rw [gapRatio, radialGapDecay, div_pow, one_pow, zpow_sub₀ twoPos.ne', zpow_natCast,
    map_smul, map_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (div_nonneg scalePos.le gapPos.le), Real.norm_of_nonneg scalePos.le]
  field_simp [scalePos.ne', gapPos.ne', denominator]

def normalizedGapRemainder (A : Frequency ≃L[ℝ] Frequency)
    (angular : BoxSpace → LowRatio.Angles) (M : LowRatio.Point → ℂ) (χ₀ : ℝ → ℝ)
    (s : ℕ) (z : BoxSpace) : ℂ :=
  let ρ := gapRatio A s (firstInput z) (secondInput z)
  ρ • LowRatio.remainder M χ₀ (angular z, ρ)

theorem normalizedGapRemainder_eq_physical (A : Frequency ≃L[ℝ] Frequency)
    (angular : BoxSpace → LowRatio.Angles) (M : LowRatio.Point → ℂ) (χ₀ : ℝ → ℝ)
    (j : ℤ) (s : ℕ) (ζ υ : Frequency) (hυ : υ ≠ 0) :
    let z := joinedInputs ζ υ
    let ρ := ‖A (((2 : ℝ)^(j - (s : ℤ))) • ζ)‖ / ‖A (((2 : ℝ)^j) • υ)‖
    normalizedGapRemainder A angular M χ₀ s z =
      ρ • LowRatio.remainder M χ₀ (angular z, ρ) := by
  simp only [normalizedGapRemainder, firstInput_joined, secondInput_joined, gapRatio_eq_physical A j s ζ υ hυ]

theorem exists_actual_gap_box_series (S P : ℝ) (hS : 0 < S) (hSP : S < P) :
    ∃ (χ : BoxSpace → ℝ) (C : ℝ),
      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ ball (0 : BoxSpace) P ∧
      (∀ z ∈ closedBall (0 : BoxSpace) S, χ z = 1) ∧ 0 ≤ C ∧
      ∀ (A : Frequency ≃L[ℝ] Frequency) (angular : BoxSpace → LowRatio.Angles)
        (M : LowRatio.Point → ℂ) (χ₀ : ℝ → ℝ) (g : ℕ → BoxSpace → ℂ) (B : ℝ),
        0 ≤ B →
        (∀ s, ContDiffOn ℝ 99 (g s) (ball (0 : BoxSpace) P)) →
        (∀ s n, n ≤ 40 → ∀ z ∈ ball (0 : BoxSpace) P,
          ‖iteratedFDeriv ℝ n (g s) z‖ ≤ B * radialGapDecay s) →
        ∀ s,
          let c (ab : FourierModePair) :=
            boxCubeFourierCoefficient P (modeIndex ab) (fun z => χ z • g s z)
          (∀ ab, ‖c ab‖ ≤ (C * B) * radialGapDecay s * modePairDecay ab) ∧
          ∀ (ζ υ : Frequency), υ ≠ 0 → let z := joinedInputs ζ υ
            z ∈ closedBall (0 : BoxSpace) S →
            g s z = normalizedGapRemainder A angular M χ₀ s z →
            ∀ j : ℤ,
              let ρ := ‖A (((2 : ℝ)^(j - (s : ℤ))) • ζ)‖ / ‖A (((2 : ℝ)^j) • υ)‖
              Summable (fun ab => ‖c ab * separatedBoxMode P ab z‖) ∧
              HasSum (fun ab => c ab * separatedBoxMode P ab z)
                (ρ • LowRatio.remainder M χ₀ (angular z, ρ)) := by
  obtain ⟨χ, C, smoothCutoff, support, one, positive, box⟩ :=
    exists_normalized_gap_box_series S P hS hSP
  refine ⟨χ, C, smoothCutoff, support, one, positive, fun A angular M χ₀ g B hB smooth bound s => ?_⟩
  obtain ⟨decay, series⟩ := box g B hB smooth bound s
  refine ⟨decay, ?_⟩
  intro ζ υ hυ z hz agrees j ρ
  obtain ⟨summable, sum⟩ := series z hz
  refine ⟨summable, ?_⟩
  rwa [agrees, normalizedGapRemainder_eq_physical A angular M χ₀ j s ζ υ hυ] at sum

end AnalysisFormalization.A05.BoxFourier
