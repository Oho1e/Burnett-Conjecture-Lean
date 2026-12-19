module

public import AnalysisFormalization.Analysis.AngularCaps.SmoothCapSupport

@[expose] public section

/-! # Uniform smooth partitions of a thin cone -/

set_option autoImplicit false
set_option maxHeartbeats 10000000

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Set Function
open scoped ContDiff BigOperators

/-- The smooth base and enlarged multipliers over a single set of null cap centers. -/
structure SmoothThinConeCaps (m : Form) (δ η inner outer enlarged D : ℝ) where
  centers : Finset Vec
  centers_null : (↑centers : Set Vec) ⊆ unitNull m
  count_bound : (centers.card : ℝ) ≤ D / δ ^ 2
  centers_separated : (↑centers : Set Vec).Pairwise (fun x y => δ / 4 < projectiveDist x y)
  smoothness : ∀ w ∈ centers,
    ContDiffOn ℝ ∞ (capMultiplier centers m δ η inner outer w) puncturedFrequency ∧
    ContDiffOn ℝ ∞ (enlargedCapMultiplier m δ η outer enlarged w) puncturedFrequency
  degree_zero : ∀ w ∈ centers,
    DegreeZero (capMultiplier centers m δ η inner outer w) ∧
    DegreeZero (enlargedCapMultiplier m δ η outer enlarged w)
  base_range : ∀ w ∈ centers, ∀ ξ,
    0 ≤ capMultiplier centers m δ η inner outer w ξ ∧ capMultiplier centers m δ η inner outer w ξ ≤ 1
  enlarged_range : ∀ w ∈ centers, ∀ ξ,
    0 ≤ enlargedCapMultiplier m δ η outer enlarged w ξ ∧ enlargedCapMultiplier m δ η outer enlarged w ξ ≤ 1
  partition_inner : ∀ ξ, ξ ≠ 0 → |quadratic m ξ| ≤ inner * η * ‖ξ‖ ^ 2 →
    ∑ w ∈ centers, capMultiplier centers m δ η inner outer w ξ = 1
  base_support : ∀ w ∈ centers, ∀ ξ, ξ ≠ 0 → ξ ∈ tsupport (capMultiplier centers m δ η inner outer w) →
    projectiveWedgeSq ξ w ≤ δ ^ 2 ∧ |quadratic m ξ| ≤ outer * η * ‖ξ‖ ^ 2
  enlarged_support : ∀ w ∈ centers, ∀ ξ, ξ ≠ 0 → ξ ∈ tsupport (enlargedCapMultiplier m δ η outer enlarged w) →
    projectiveWedgeSq ξ w ≤ (5 * δ) ^ 2 ∧ |quadratic m ξ| ≤ enlarged * η * ‖ξ‖ ^ 2
  support_overlap : ∀ ξ, ξ ≠ 0 →
    ((capSupportCenters centers (capMultiplier centers m δ η inner outer) ξ).card : ℝ) ≤ 17 ^ 4 ∧
    ((capSupportCenters centers (enlargedCapMultiplier m δ η outer enlarged) ξ).card : ℝ) ≤ 81 ^ 4
  enlarged_plateau : ∀ w ∈ centers, ∀ ξ, ξ ≠ 0 →
    projectiveWedgeSq ξ w ≤ (4 * δ) ^ 2 → |quadratic m ξ| ≤ outer * η * ‖ξ‖ ^ 2 →
    enlargedCapMultiplier m δ η outer enlarged w ξ = 1
  enlarged_on_three_nearSlots : ∀ w ∈ centers, ∀ p q r : Vec, p ≠ 0 → q ≠ 0 → r ≠ 0 →
    p ∈ tsupport (capMultiplier centers m δ η inner outer w) →
    projectiveWedgeSq p q ≤ δ ^ 2 → projectiveWedgeSq p r ≤ δ ^ 2 →
    |quadratic m q| ≤ outer * η * ‖q‖ ^ 2 → |quadratic m r| ≤ outer * η * ‖r‖ ^ 2 →
    enlargedCapMultiplier m δ η outer enlarged w p = 1 ∧
      enlargedCapMultiplier m δ η outer enlarged w q = 1 ∧
      enlargedCapMultiplier m δ η outer enlarged w r = 1

/-- Uniform smooth partitions on the inner thin cone, with bounds on both
families of supports and a common enlargement for nearby frequency slots. -/
theorem exists_smooth_thinCone_capMultipliers {K : Set Form} (hK : IsCompact K)
    (hSym : ∀ m ∈ K, Symmetric m) (hND : ∀ m ∈ K, Nondegenerate m)
    {inner outer enlarged : ℝ} (hIn : 0 ≤ inner) (hIO : inner < outer) (hOE : outer < enlarged) :
    ∃ D c₀ : ℝ, 0 < D ∧ 0 < c₀ ∧ ∀ m ∈ K, ∀ κ : ℝ, 0 < κ → κ < 1 / 16 →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ c : ℝ, 0 < c → c ≤ c₀ →
        Nonempty (SmoothThinConeCaps m δ (c * κ * δ ^ 2) inner outer enlarged D) := by
  have hOut := hIn.trans hIO.le
  obtain ⟨D, c₀, hD, hc₀, covering⟩ :=
    exists_uniform_thinCone_wedge_caps hK hSym hND enlarged (hOut.trans hOE.le)
  refine ⟨D, c₀, hD, hc₀, ?_⟩
  intro m hm κ hκ hκsmall δ hδ hδone c hc hc₀'
  let η := c * κ * δ ^ 2
  have hη : 0 < η := mul_pos (mul_pos hc hκ) (pow_pos hδ 2)
  obtain ⟨t, null_centers, card_centers, separated, cover, overlap⟩ :=
    covering m hm κ hκ hκsmall δ hδ hδone c hc hc₀'
  have center_ne : ∀ w ∈ t, w ≠ 0 := by
    intro w hw zero_center
    have norm_center : ‖w‖ = 1 := (null_centers hw).1
    simp [zero_center] at norm_center
  have base_support (w : Vec) (hw : w ∈ t) (ξ : Vec) (hξ : ξ ≠ 0)
      (supp : ξ ∈ tsupport (capMultiplier t m δ η inner outer w)) :
      projectiveWedgeSq ξ w ≤ δ ^ 2 ∧ |quadratic m ξ| ≤ outer * η * ‖ξ‖ ^ 2 :=
    capMultiplier_tsupport_bounds hδ hη hIn hIO (center_ne w hw) hξ supp
  have enlarged_support (w : Vec) (hw : w ∈ t) (ξ : Vec) (hξ : ξ ≠ 0)
      (supp : ξ ∈ tsupport (enlargedCapMultiplier m δ η outer enlarged w)) :
      projectiveWedgeSq ξ w ≤ (5 * δ) ^ 2 ∧ |quadratic m ξ| ≤ enlarged * η * ‖ξ‖ ^ 2 :=
    enlargedCapMultiplier_tsupport_bounds hδ hη hOut hOE (center_ne w hw) hξ supp
  refine ⟨{
    centers := t
    centers_null := null_centers
    count_bound := card_centers
    centers_separated := separated
    smoothness := fun w hw =>
      ⟨capMultiplier_contDiffOn center_ne m δ hη inner outer (center_ne w hw),
        enlargedCapMultiplier_contDiffOn m δ hη outer enlarged (center_ne w hw)⟩
    degree_zero := fun w _ =>
      ⟨capMultiplier_degreeZero t m δ η inner outer w,
        enlargedCapMultiplier_degreeZero m δ η outer enlarged w⟩
    base_range := fun _ hw ξ => capMultiplier_range m δ η inner outer hw ξ
    enlarged_range := fun w _ ξ => enlargedCapMultiplier_range m δ η outer enlarged w ξ
    partition_inner := ?_
    base_support := base_support
    enlarged_support := enlarged_support
    support_overlap := ?_
    enlarged_plateau := fun _ _ _ hξ angle cone =>
      enlargedCapMultiplier_eq_one m hδ hη hOut hOE hξ angle cone
    enlarged_on_three_nearSlots := fun w hw _ _ _ hp hq hr supp pq pr cone_q cone_r =>
      enlargedCapMultiplier_eq_one_on_three_nearSlots hδ hη hIn hIO hOE
        (center_ne w hw) hp hq hr supp pq pr cone_q cone_r
  }⟩
  · intro ξ hξ cone
    refine capMultiplier_partition_eq_one t m hδ hη hIn hIO hξ cone ?_
    obtain ⟨w, hw, _, angle⟩ := cover (inner * η) (mul_nonneg hIn hη.le)
      (mul_le_mul_of_nonneg_right (hIO.trans hOE).le hη.le) ξ hξ cone
    exact ⟨w, hw, by simpa only [show 3 * δ / 4 = (3 / 4) * δ by ring] using angle.le⟩
  · intro ξ hξ
    have base_count := capSupportCenters_card_le_wedge (radius := δ)
      (fun w hw hs => (base_support w hw ξ hξ hs).1)
    have enlarged_count := capSupportCenters_card_le_wedge (radius := 5 * δ)
      (fun w hw hs => (enlarged_support w hw ξ hξ hs).1)
    refine ⟨base_count.trans ?_, enlarged_count.trans ?_⟩
    · simpa only [one_mul, show (16 : ℝ) * 1 + 1 = 17 by norm_num] using overlap 1 zero_le_one ξ hξ
    · simpa only [show (16 : ℝ) * 5 + 1 = 81 by norm_num] using overlap 5 (by norm_num) ξ hξ

end AnalysisFormalization.Analysis.ProjectiveNullCaps
