module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.MikhlinPartition
public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.BlockMultiplier

@[expose] public section

/-! # An exact partition into three frequency slots on the joint annulus -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

def slotWhole (ξ : E) : ℝ := mikhlinBall ((1 / 4 : ℝ) • ξ)

def slotLow (ξ : E) : ℝ := mikhlinBall ((32 : ℝ) • ξ)

def slotHigh (ξ : E) : ℝ := slotWhole ξ - slotLow ξ

private theorem norm_join (η ξ : E) : ‖splitFreq.symm (η, ξ)‖ ^ 2 = ‖η‖ ^ 2 + ‖ξ‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq, ContinuousLinearEquiv.apply_symm_apply] using
    splitFreq_inner (splitFreq.symm (η, ξ)) (splitFreq.symm (η, ξ))

private theorem support_joint (m : Joint → ℝ) (η ξ : E) (h : symbolBlock m (η, ξ) ≠ 0) :
    1 / 2 < ‖splitFreq.symm (η, ξ)‖ ∧ ‖splitFreq.symm (η, ξ)‖ < 2 := by
  let u := splitFreq.symm (η, ξ)
  have inside (z : Freq8) (hz : ‖z‖ ≤ 1) : ballWindow z = 1 :=
    ballWindow.one_of_mem_closedBall (by simpa only [ballWindow, mem_closedBall, dist_zero_right] using hz)
  have outside (z : Freq8) (hz : 2 ≤ ‖z‖) : ballWindow z = 0 :=
    ballWindow.zero_of_le_dist (by simpa only [ballWindow, dist_zero_right] using hz)
  have scale : ‖(2 : ℝ) • u‖ = 2 * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have nonzero : ballWindow u - ballWindow ((2 : ℝ) • u) ≠ 0 := fun hz =>
    h (by
      change (((ballWindow u - ballWindow ((2 : ℝ) • u)) * m (η, ξ) : ℝ) : ℂ) = 0
      simp only [hz, zero_mul, Complex.ofReal_zero])
  change 1 / 2 < ‖u‖ ∧ ‖u‖ < 2
  constructor
  · by_contra! small
    have small_scaled : ‖(2 : ℝ) • u‖ ≤ 1 := by rw [scale]; linarith
    exact nonzero (by rw [inside u (by linarith), inside _ small_scaled, sub_self])
  · by_contra! large
    have large_scaled : 2 ≤ ‖(2 : ℝ) • u‖ := by rw [scale]; linarith
    exact nonzero (by rw [outside u large, outside _ large_scaled, sub_self])

private theorem whole_one (x : E) (hx : ‖x‖ ≤ 4) : slotWhole x = 1 := by
  apply mikhlinBall.one_of_mem_closedBall
  change dist ((1 / 4 : ℝ) • x) 0 ≤ 1
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  linarith

private theorem low_small (x : E) (hx : slotLow x ≠ 0) : ‖x‖ < 1 / 16 := by
  by_contra! h
  apply hx
  apply mikhlinBall.zero_of_le_dist
  change 2 ≤ dist ((32 : ℝ) • x) 0
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 32)]
  linarith

/-- The joint annulus admits the three terms obtained by choosing the low slot. -/
theorem symbolBlock_three_slots (m : Joint → ℝ) (η ξ : E) :
    let M := symbolBlock m (η, ξ)
    M = M * ((slotHigh η * slotHigh ξ * slotWhole (η + ξ) +
      slotLow η * slotHigh ξ * slotHigh (η + ξ) + slotHigh η * slotLow ξ * slotHigh (η + ξ) : ℝ) : ℂ) := by
  by_cases h : symbolBlock m (η, ξ) = 0
  · simp [h]
  obtain ⟨lo, hi⟩ := support_joint m η ξ h
  have joint_norm := norm_join η ξ
  have nonnegative := norm_nonneg (splitFreq.symm (η, ξ))
  have hη : ‖η‖ ≤ 2 := by nlinarith [sq_nonneg ‖ξ‖, sq_nonneg (‖splitFreq.symm (η, ξ)‖ - 2), norm_nonneg η]
  have hξ : ‖ξ‖ ≤ 2 := by nlinarith [sq_nonneg ‖η‖, sq_nonneg (‖splitFreq.symm (η, ξ)‖ - 2), norm_nonneg ξ]
  have sum_norm := norm_add_le η ξ
  have join_bound : ‖splitFreq.symm (η, ξ)‖ ≤ ‖η‖ + ‖ξ‖ := by
    nlinarith [mul_nonneg (norm_nonneg η) (norm_nonneg ξ), norm_nonneg η, norm_nonneg ξ]
  have second_bound : ‖ξ‖ ≤ ‖η + ξ‖ + ‖η‖ := by simpa using norm_sub_le (η + ξ) η
  have first_bound : ‖η‖ ≤ ‖η + ξ‖ + ‖ξ‖ := by simpa using norm_sub_le (η + ξ) ξ
  have partition : slotHigh η * slotHigh ξ * slotWhole (η + ξ) +
      slotLow η * slotHigh ξ * slotHigh (η + ξ) + slotHigh η * slotLow ξ * slotHigh (η + ξ) = 1 := by
    simp only [slotHigh, whole_one η (by linarith), whole_one ξ (by linarith), whole_one (η + ξ) (by linarith)]
    by_cases first : slotLow η = 0
    · by_cases second : slotLow ξ = 0
      · simp [first, second]
      · have third : slotLow (η + ξ) = 0 := by
          by_contra nz
          linarith [low_small ξ second, low_small _ nz]
        rw [first, third]
        ring
    · have second : slotLow ξ = 0 := by
        by_contra nz
        linarith [low_small η first, low_small ξ nz]
      have third : slotLow (η + ξ) = 0 := by
        by_contra nz
        linarith [low_small η first, low_small _ nz]
      rw [second, third]
      ring
  simp [partition]

theorem slot_high_seven :
    ∃ a : SchwartzMap E ℂ, HasCompactSupport (a : E → ℂ) ∧ (∀ ξ, a ξ ≠ 0 → 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 2) ∧
      ∀ ξ : E, (slotHigh ξ : ℂ) = ∑ k ∈ range 7, a (((2 : ℝ) ^ k * (1/4)) • ξ) := by
  obtain ⟨a, profile, compact, band⟩ := mikhlin_profile_exists (fun _ => (1 : ℝ)) contDiffOn_const
  refine ⟨a, compact, band, fun ξ => ?_⟩
  have telescope := mikhlin_telescope (fun _ => (1 : ℝ)) (fun _ _ _ => rfl) a profile (1/4) (by norm_num) ξ 7
  simpa only [slotHigh, slotWhole, slotLow, show (2 : ℝ) ^ 7 * (1/4) = 32 by norm_num, Complex.ofReal_one,
    mul_one] using telescope.symm

end AnalysisFormalization.A02.FrequencySplit
