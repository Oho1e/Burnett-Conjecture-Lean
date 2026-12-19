module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # Difference estimates for smooth homogeneous angular symbols -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Microlocal.AngularCommutator

open Set Metric
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def DegreeZero (m : V → ℂ) : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ x, m (r • x) = m x

omit [FiniteDimensional ℝ V] in
private theorem norm_unit_rescale (y : V) (hy : y ≠ 0) : ‖‖y‖⁻¹ • y‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)

private theorem local_difference (m : V → ℂ) (hs : ContDiffOn ℝ ∞ m ({0}ᶜ : Set V)) (hh : DegreeZero m) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : V, y ≠ 0 → ‖x-y‖ ≤ ‖y‖/2 →
      ‖m x-m y‖ ≤ L*(‖x-y‖/‖y‖) := by
  let A : Set V := closedBall 0 (3/2) ∩ (ball 0 (1/2))ᶜ
  have compact : IsCompact A := (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl
  have avoids_zero : A ⊆ ({0}ᶜ : Set V) := by
    intro z hz hz0
    have equal : z = 0 := hz0
    exact hz.2 (equal ▸ mem_ball_self (by norm_num))
  have derivative_continuous : ContinuousOn (fderiv ℝ m) A :=
    (hs.continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl (by simp)).mono avoids_zero
  obtain ⟨L, positive_L, derivative_bound⟩ := (compact.image_of_continuousOn derivative_continuous).isBounded.exists_pos_norm_le
  refine ⟨L, positive_L.le, ?_⟩
  intro x y hy near
  let r := ‖y‖⁻¹
  have positive_y : 0<‖y‖ := norm_pos_iff.mpr hy
  have positive_r : 0<r := inv_pos.mpr positive_y
  have unit : ‖r • y‖ = 1 := norm_unit_rescale y hy
  let S := closedBall (r • y) (1/2)
  have contained : S ⊆ A := by
    intro z hz
    have distance : ‖z-r • y‖ ≤ 1/2 := by simpa only [S, mem_closedBall, dist_eq_norm] using hz
    have upper : ‖z‖ ≤ ‖z-r • y‖+1 := by simpa only [sub_add_cancel, unit] using norm_add_le (z-r • y) (r • y)
    have lower : 1 ≤ ‖z-r • y‖+‖z‖ := by
      simpa only [sub_add_cancel, unit, norm_sub_rev (r • y) z] using norm_add_le (r • y-z) z
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      linarith
    · rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt]
      linarith
  have scaled_distance : ‖r • x-r • y‖ = ‖x-y‖/‖y‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg positive_r.le]
    exact inv_mul_eq_div _ _
  have in_ball : r • x ∈ S := by
    change r • x ∈ closedBall (r • y) (1/2)
    rw [mem_closedBall, dist_eq_norm, scaled_distance]
    exact (div_le_iff₀ positive_y).mpr (by linarith)
  have differentiable_at (z : V) (hz : z ∈ S) : DifferentiableAt ℝ m z :=
    (hs.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (avoids_zero (contained hz)))).differentiableAt (by simp)
  have bound (z : V) (hz : z ∈ S) : ‖fderiv ℝ m z‖ ≤ L := derivative_bound _ (mem_image_of_mem _ (contained hz))
  have estimate := (convex_closedBall (r • y) (1/2)).norm_image_sub_le_of_norm_fderiv_le
    differentiable_at bound (mem_closedBall_self (by norm_num)) in_ball
  simpa only [hh r positive_r x, hh r positive_r y, scaled_distance] using estimate

theorem norm_angular_difference_le (m : V → ℂ) (hs : ContDiffOn ℝ ∞ m ({0}ᶜ : Set V)) (hh : DegreeZero m)
    (B : ℝ) (hb : ∀ x, ‖m x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : V, y ≠ 0 →
      ‖m x - m y‖ ≤ C * min 1 (‖x - y‖ / ‖y‖) := by
  obtain ⟨L, nonnegative_L, small_difference⟩ := local_difference m hs hh
  let C := max L (4*B)
  have le_C : L ≤ C := le_max_left _ _
  have upper_B : 4*B ≤ C := le_max_right _ _
  have nonnegative_B := (norm_nonneg (m 0)).trans (hb 0)
  have nonnegative_C := nonnegative_L.trans le_C
  refine ⟨C, nonnegative_C, ?_⟩
  intro x y hy
  have positive : 0<‖y‖ := norm_pos_iff.mpr hy
  have uniform : ‖m x-m y‖ ≤ 2*B := (norm_sub_le _ _).trans (by linarith [hb x, hb y])
  rw [mul_min_of_nonneg _ _ nonnegative_C, le_min_iff, mul_one]
  refine ⟨uniform.trans (by linarith), ?_⟩
  by_cases near : ‖x-y‖ ≤ ‖y‖/2
  · exact (small_difference x y hy near).trans (mul_le_mul_of_nonneg_right le_C (by positivity))
  · have ratio : 1/2 ≤ ‖x-y‖/‖y‖ := (le_div_iff₀ positive).mpr (by linarith)
    exact (uniform.trans (show 2*B ≤ C*(1/2) by linarith)).trans (mul_le_mul_of_nonneg_left ratio nonnegative_C)

theorem norm_high_input_kernel_le (m k : V → ℂ) (hs : ContDiffOn ℝ ∞ m ({0}ᶜ : Set V)) (hh : DegreeZero m)
    (B : ℝ) (hb : ∀ x, ‖m x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 0 < R → ∀ x y : V, R ≤ ‖y‖ →
      ‖(m x - m y) * k (x - y)‖ ≤ (C / R) * (‖x - y‖ * ‖k (x - y)‖) := by
  obtain ⟨C, nonnegative, estimate⟩ := norm_angular_difference_le m hs hh B hb
  refine ⟨C, nonnegative, ?_⟩
  intro R positive x y large
  have nonzero : y ≠ 0 := norm_pos_iff.mp (positive.trans_le large)
  rw [norm_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ C * (‖x-y‖/‖y‖) := (estimate x y nonzero).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) nonnegative)
    _ ≤ C * (‖x-y‖/R) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (norm_nonneg _) positive large) nonnegative
    _ = _ := by ring

theorem exists_global_bound_of_degreeZero (m : V → ℂ)
    (hs : ContDiffOn ℝ ∞ m ({0}ᶜ : Set V)) (hh : DegreeZero m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖m x‖ ≤ B := by
  let S : Set V := sphere 0 1
  have avoids_zero : S ⊆ ({0}ᶜ : Set V) := by
    intro x hx hzero
    have unit : ‖x‖ = 1 := by simpa only [S, mem_sphere, dist_zero_right] using hx
    have equal : x = 0 := hzero
    simp [equal] at unit
  have compact : IsCompact (m '' S) := (isCompact_sphere (0:V) 1).image_of_continuousOn (hs.continuousOn.mono avoids_zero)
  obtain ⟨M, _, bounded⟩ := compact.isBounded.exists_pos_norm_le
  refine ⟨max ‖m 0‖ M, (norm_nonneg _).trans (le_max_left _ _), ?_⟩
  intro x
  by_cases hx : x=0
  · rw [hx]
    exact le_max_left _ _
  · have rescaled : ‖x‖⁻¹ • x ∈ S := by
      simpa only [S, mem_sphere, dist_zero_right] using norm_unit_rescale x hx
    have positive : 0<‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx)
    rw [← hh _ positive x]
    exact (bounded _ (mem_image_of_mem m rescaled)).trans (le_max_right _ _)

end AnalysisFormalization.Microlocal.AngularCommutator
