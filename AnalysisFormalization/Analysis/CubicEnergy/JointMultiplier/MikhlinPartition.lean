module

public import AnalysisFormalization.Analysis.SignedFourierWindow.SignedWindowAllLp
public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.BandPartition

@[expose] public section

/-! # A dyadic profile for smooth degree-zero symbols -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open MeasureTheory Metric Filter Set
open scoped BigOperators Topology ContDiff ENNReal

def mikhlinBall : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩

def mikhlinWindow (ξ : E) : ℝ := mikhlinBall ξ - mikhlinBall ((2 : ℝ) • ξ)

private theorem bump_inner (ξ : E) (h : ‖ξ‖ ≤ 1) : mikhlinBall ξ = 1 :=
  mikhlinBall.one_of_mem_closedBall (by simpa only [mikhlinBall, mem_closedBall, dist_zero_right] using h)

private theorem bump_outer (ξ : E) (h : 2 ≤ ‖ξ‖) : mikhlinBall ξ = 0 :=
  mikhlinBall.zero_of_le_dist (by simpa only [mikhlinBall, dist_zero_right] using h)

private theorem window_inner (ξ : E) (h : ‖ξ‖ ≤ 1 / 2) : mikhlinWindow ξ = 0 := by
  have twice : ‖(2 : ℝ) • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  rw [mikhlinWindow, bump_inner ξ (by linarith), bump_inner _ twice, sub_self]

private theorem window_outer (ξ : E) (h : 2 ≤ ‖ξ‖) : mikhlinWindow ξ = 0 := by
  have twice : 2 ≤ ‖(2 : ℝ) • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  rw [mikhlinWindow, bump_outer ξ h, bump_outer _ twice, sub_self]

theorem mikhlin_profile_exists (m : E → ℝ) (hm : ContDiffOn ℝ ∞ m {ξ | ξ ≠ 0}) :
    ∃ a : SchwartzMap E ℂ, (∀ ξ, a ξ = ((mikhlinWindow ξ * m ξ : ℝ) : ℂ)) ∧
      HasCompactSupport (a : E → ℂ) ∧ (∀ ξ, a ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2) := by
  let A (ξ : E) : ℂ := ((mikhlinWindow ξ * m ξ : ℝ) : ℂ)
  have compact : HasCompactSupport A := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 2)
    intro ξ hξ
    by_contra outside
    have hx : 2 < ‖ξ‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using outside
    exact hξ (by simp [A, window_outer ξ hx.le])
  have smooth_dilation : ContDiff ℝ ∞ (fun ξ : E => (2 : ℝ) • ξ) :=
    ContDiff.const_smul (2 : ℝ) contDiff_id
  have smooth_window : ContDiff ℝ ∞ mikhlinWindow :=
    mikhlinBall.contDiff.sub (mikhlinBall.contDiff.comp smooth_dilation)
  have smooth : ContDiff ℝ ∞ A := by
    apply contDiff_iff_contDiffAt.mpr
    intro ξ
    by_cases hξ : ξ = 0
    · subst ξ
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (0 : ℂ)) 0).congr_of_eventuallyEq
      filter_upwards [ball_mem_nhds (0 : E) (by norm_num : 0 < (1 : ℝ) / 2)] with v hv
      have small : ‖v‖ < 1 / 2 := by simpa only [mem_ball, dist_zero_right] using hv
      simp [A, window_inner v small.le]
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
        (smooth_window.contDiffAt.mul (hm.contDiffAt (isOpen_compl_singleton.mem_nhds hξ)))
  refine ⟨compact.toSchwartzMap smooth, fun _ => rfl, compact, ?_⟩
  intro ξ hξ
  change A ξ ≠ 0 at hξ
  constructor
  · by_contra! small
    exact hξ (by simp [A, window_inner ξ small])
  · by_contra! large
    exact hξ (by simp [A, window_outer ξ large])

/-- The sum of finitely many dilated profiles is the difference of the two endpoint cutoffs. -/
theorem mikhlin_telescope (m : E → ℝ) (hh : ∀ t : ℝ, 0 < t → ∀ ξ, m (t • ξ) = m ξ)
    (a : SchwartzMap E ℂ) (ha : ∀ ξ, a ξ = ((mikhlinWindow ξ * m ξ : ℝ) : ℂ))
    (t : ℝ) (ht : 0 < t) (ξ : E) (l : ℕ) :
    (∑ k ∈ Finset.range l, a (((2 : ℝ) ^ k * t) • ξ)) =
      ((mikhlinBall (t • ξ) - mikhlinBall (((2 : ℝ) ^ l * t) • ξ) : ℝ) : ℂ) * (m ξ : ℂ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have positive : 0 < (2 : ℝ) ^ l * t := mul_pos (by positivity) ht
    have scale : (2 : ℝ) ^ (l + 1) * t = 2 * ((2 : ℝ) ^ l * t) := by
      rw [pow_succ', mul_assoc]
    rw [Finset.sum_range_succ, ih, ha, hh _ positive, mikhlinWindow, smul_smul, ← scale]
    push_cast
    ring

theorem mikhlin_scale_partition (m : E → ℝ) (hh : ∀ t : ℝ, 0 < t → ∀ ξ, m (t • ξ) = m ξ)
    (a : SchwartzMap E ℂ) (ha : ∀ ξ, a ξ = ((mikhlinWindow ξ * m ξ : ℝ) : ℂ))
    (ξ : E) (hne : ξ ≠ 0) :
    ∀ᶠ N : ℕ in atTop, (∑ k ∈ Finset.range (N + N), a (bandFactor N k • ξ)) = (m ξ : ℂ) := by
  have positive_norm := norm_pos_iff.mpr hne
  have large := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
    (eventually_ge_atTop (max ‖ξ‖ (2 / ‖ξ‖)))
  filter_upwards [large] with N hN
  have positive : 0 < (2 : ℝ) ^ N := pow_pos (by norm_num) _
  have small : ‖((2 : ℝ) ^ N)⁻¹ • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr positive.le)]
    exact (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hN)
      (inv_nonneg.mpr positive.le)).trans_eq (inv_mul_cancel₀ positive.ne')
  have big : 2 ≤ ‖(2 : ℝ) ^ N • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg positive.le]
    exact (div_le_iff₀ positive_norm).mp ((le_max_right _ _).trans hN)
  have endpoint : (2 : ℝ) ^ (N + N) * ((2 : ℝ) ^ N)⁻¹ = (2 : ℝ) ^ N := by
    rw [pow_add, mul_assoc, mul_inv_cancel₀ positive.ne', mul_one]
  simp only [bandFactor, mikhlin_telescope m hh a ha _ (inv_pos.mpr positive), endpoint,
    bump_inner _ small, bump_outer _ big, sub_zero, Complex.ofReal_one, one_mul]

end AnalysisFormalization.A02.FrequencySplit
