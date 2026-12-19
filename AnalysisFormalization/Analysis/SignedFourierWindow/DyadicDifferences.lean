module

public import AnalysisFormalization.Analysis.ShiftedFourierWindow.RadialKernel

@[expose] public section

/-! # Summation of dyadic scale ratios -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open Finset
open scoped BigOperators

private theorem geometric_image (I : Finset ℕ) (u : ℕ → ℕ) (hu : Set.InjOn u (↑I : Set ℕ)) :
    ∑ k ∈ I, (1/2:ℝ)^(u k) ≤ 2 := by
  classical
  calc
    _ = ∑ n ∈ I.image u, (1/2:ℝ)^n := (sum_image (f := fun n : ℕ => (1/2:ℝ)^n) hu).symm
    _ ≤ ∑' n : ℕ, (1/2:ℝ)^n := summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)
    _ = 2 := tsum_geometric_two

private theorem relative_scale (t : ℝ) {k l : ℕ} (h : k ≤ l) :
    (1/2:ℝ)^(l-k) * ((2:ℝ)^l*t) = (2:ℝ)^k*t := by
  have power : (2:ℝ)^l = (2:ℝ)^(l-k) * (2:ℝ)^k := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [one_div_pow, power]
  field_simp

/-- Both sides of the distance scale are controlled by geometric sums. -/
theorem dyadic_difference_sum (I : Finset ℕ) (t d : ℝ) (ht : 0<t) (hd : 0<d) :
    ∑ k ∈ I, min (((2:ℝ)^k*t)/d) (d/((2:ℝ)^k*t)) ≤ 4 := by
  classical
  let r (k : ℕ) := (2:ℝ)^k*t
  let w (k : ℕ) := min (r k/d) (d/r k)
  let small := I.filter fun k => r k ≤ d
  let large := I.filter fun k => ¬ r k ≤ d
  have positive (k : ℕ) : 0 < r k := mul_pos (by positivity) ht
  have below : ∑ k ∈ small, w k ≤ 2 := by
    by_cases nonempty : small.Nonempty
    · let anchor := small.max' nonempty
      have r_anchor : r anchor ≤ d := (mem_filter.mp (show anchor ∈ small from max'_mem _ _)).2
      have index_le (k) (hk : k ∈ small) : k ≤ anchor := le_max' _ _ hk
      have injective_offset : Set.InjOn (fun k => anchor-k) (↑small : Set ℕ) := by
        intro i hi j hj equality
        have h₁ := index_le i hi
        have h₂ := index_le j hj
        dsimp at equality
        omega
      apply (sum_le_sum (g := fun k => (1/2:ℝ)^(anchor-k)) ?_).trans (geometric_image small _ injective_offset)
      intro k hk
      apply (min_le_left _ _).trans
      apply (div_le_iff₀ hd).mpr
      change (2:ℝ)^k*t ≤ (1/2:ℝ)^(anchor-k)*d
      rw [← relative_scale t (index_le k hk)]
      exact mul_le_mul_of_nonneg_left r_anchor (by positivity)
    · simp [not_nonempty_iff_eq_empty.mp nonempty]
  have above : ∑ k ∈ large, w k ≤ 2 := by
    by_cases nonempty : large.Nonempty
    · let anchor := large.min' nonempty
      have r_anchor : d ≤ r anchor := le_of_not_ge (mem_filter.mp (show anchor ∈ large from min'_mem _ _)).2
      have index_ge (k) (hk : k ∈ large) : anchor ≤ k := min'_le _ _ hk
      have injective_offset : Set.InjOn (fun k => k-anchor) (↑large : Set ℕ) := by
        intro i hi j hj equality
        have h₁ := index_ge i hi
        have h₂ := index_ge j hj
        dsimp at equality
        omega
      apply (sum_le_sum (g := fun k => (1/2:ℝ)^(k-anchor)) ?_).trans (geometric_image large _ injective_offset)
      intro k hk
      apply (min_le_right _ _).trans
      apply (div_le_iff₀ (positive k)).mpr
      change d ≤ (1/2:ℝ)^(k-anchor)*((2:ℝ)^k*t)
      rw [relative_scale t (index_ge k hk)]
      exact r_anchor
    · simp [not_nonempty_iff_eq_empty.mp nonempty]
  change (∑ k ∈ I, w k) ≤ 4
  calc
    _ = (∑ k ∈ small, w k) + (∑ k ∈ large, w k) :=
      (sum_filter_add_sum_filter_not I (fun k => r k ≤ d) w).symm
    _ ≤ 2 + 2 := add_le_add below above
    _ = 4 := by norm_num

end AnalysisFormalization.Analysis.SignedFourierWindow
