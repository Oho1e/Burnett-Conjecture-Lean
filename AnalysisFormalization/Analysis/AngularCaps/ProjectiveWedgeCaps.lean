module

public import AnalysisFormalization.Analysis.AngularCaps.UniformProjectiveNullCaps
public import AnalysisFormalization.Analysis.AngularCaps.ProjectiveWedgeGeometry

@[expose] public section

/-! # Null caps measured by the squared projective wedge -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Finset Set

theorem projectiveWedgeSq_compare_unitRep_dist {x y : Vec} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveDist (unitRep x) (unitRep y)^2 / 2 ≤ projectiveWedgeSq x y ∧
      projectiveWedgeSq x y ≤ projectiveDist (unitRep x) (unitRep y)^2 := by
  rw [projectiveWedgeSq_eq_unitRep hx hy]
  exact coordinateWedgeSq_compare_projectiveDist (norm_unitRep x hx) (norm_unitRep y hy)

private theorem unitRep_of_norm_one {x : Vec} (hx : ‖x‖ = 1) : unitRep x = x := by
  simp [unitRep, hx]

private theorem nonzero_of_norm_one {x : Vec} (hx : ‖x‖ = 1) : x ≠ 0 := by
  rintro rfl
  simp at hx

theorem projectiveDist_unitRep_le_of_wedgeSq_le {x y : Vec} (hx : x ≠ 0) (hy : y ≠ 0)
    {a : ℝ} (ha : 0 ≤ a) (hAngle : projectiveWedgeSq x y ≤ a^2) :
    projectiveDist (unitRep x) (unitRep y) ≤ 2 * a := by
  apply (sq_le_sq₀ (projectiveDist_nonneg _ _) (mul_nonneg zero_le_two ha)).mp
  have comparison := (projectiveWedgeSq_compare_unitRep_dist hx hy).1
  nlinarith only [comparison, hAngle, sq_nonneg a]

def wedgeCentersMeeting (t : Finset Vec) (ξ : Vec) (δ : ℝ) : Finset Vec := by
  classical
  exact t.filter fun w => projectiveWedgeSq ξ w ≤ δ^2

theorem exists_uniform_projective_wedge_null_caps {K : Set Form} (hK : IsCompact K)
    (hs : ∀ m ∈ K, Symmetric m) (hND : ∀ m ∈ K, Nondegenerate m) :
    ∃ C : ℝ, 0 < C ∧ ∀ m ∈ K, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ t : Finset Vec, (↑t : Set Vec) ⊆ unitNull m ∧ (t.card : ℝ) ≤ C / δ^2 ∧
        (∀ ξ : Vec, ξ ≠ 0 → quadratic m ξ = 0 →
          ∃ w ∈ t, projectiveWedgeSq ξ w < δ^2) ∧
        (↑t : Set Vec).Pairwise (fun x y => δ / 2 < projectiveDist x y) ∧
        ∀ R : ℝ, 0 ≤ R → ∀ ξ : Vec, ξ ≠ 0 →
          ((wedgeCentersMeeting t ξ (R * δ)).card : ℝ) ≤ (8 * R + 1)^4 := by
  obtain ⟨C, positive, caps⟩ := exists_uniform_projective_null_caps hK hs hND
  refine ⟨C, positive, fun m hm δ positive_δ small_δ => ?_⟩
  obtain ⟨t, centers_null, count, cover, separated, overlap⟩ := caps m hm δ positive_δ small_δ
  refine ⟨t, centers_null, count, ?_, separated, ?_⟩
  · intro ξ nonzero null
    obtain ⟨w, hw, close⟩ := cover (unitRep ξ)
      (unitRep_mem_unitNull (norm_pos_iff.mpr nonzero) null)
    have norm_one : ‖w‖ = 1 := (centers_null hw).1
    have comparison := (projectiveWedgeSq_compare_unitRep_dist nonzero (nonzero_of_norm_one norm_one)).2
    rw [unitRep_of_norm_one norm_one] at comparison
    exact ⟨w, hw, comparison.trans_lt
      ((sq_lt_sq₀ (projectiveDist_nonneg _ _) positive_δ.le).mpr close)⟩
  · intro R nonnegative ξ nonzero
    have included : wedgeCentersMeeting t ξ (R * δ) ⊆ centersMeeting t (unitRep ξ) ((2 * R) * δ) := by
      classical
      intro w hw
      simp only [wedgeCentersMeeting, Finset.mem_filter] at hw
      simp only [centersMeeting, Finset.mem_filter]
      have norm_one : ‖w‖ = 1 := (centers_null hw.1).1
      have distance := projectiveDist_unitRep_le_of_wedgeSq_le nonzero (nonzero_of_norm_one norm_one)
        (mul_nonneg nonnegative positive_δ.le) hw.2
      rw [unitRep_of_norm_one norm_one, ← mul_assoc] at distance
      exact ⟨hw.1, distance⟩
    have count_le : ((wedgeCentersMeeting t ξ (R * δ)).card : ℝ) ≤
        ((centersMeeting t (unitRep ξ) ((2 * R) * δ)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card included)
    refine (count_le.trans (overlap (2 * R) (mul_nonneg zero_le_two nonnegative) (unitRep ξ))).trans_eq ?_
    congr 1
    ring

def angularNearWeight (ϑ : ℝ → ℝ) (δ : ℝ) (p q r : Vec) : ℝ :=
  ϑ (projectiveWedgeSq p q / δ^2) * ϑ (projectiveWedgeSq p r / δ^2)

theorem angularNearWeight_nonzero_edges {ϑ : ℝ → ℝ}
    (hCut : ∀ s : ℝ, 1 ≤ s → ϑ s = 0) {δ : ℝ} (hδ : 0 < δ) {p q r : Vec}
    (hNear : angularNearWeight ϑ δ p q r ≠ 0) :
    projectiveWedgeSq p q < δ^2 ∧ projectiveWedgeSq p r < δ^2 := by
  have edge (z : Vec) (nonzero : ϑ (projectiveWedgeSq p z / δ^2) ≠ 0) :
      projectiveWedgeSq p z < δ^2 := by
    have inside : projectiveWedgeSq p z / δ^2 < 1 := lt_of_not_ge fun h => nonzero (hCut _ h)
    simpa only [one_mul] using (div_lt_iff₀ (pow_pos hδ 2)).mp inside
  obtain ⟨left, right⟩ := mul_ne_zero_iff.mp hNear
  exact ⟨edge q left, edge r right⟩

theorem near_wedge_slots_same_wedge_enlargement {δ : ℝ} (hδ : 0 < δ)
    {p q r w : Vec} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hw : w ≠ 0)
    (hCap : projectiveWedgeSq p w ≤ δ^2)
    (hPQ : projectiveWedgeSq p q ≤ δ^2) (hPR : projectiveWedgeSq p r ≤ δ^2) :
    projectiveWedgeSq q w ≤ (4 * δ)^2 ∧ projectiveWedgeSq r w ≤ (4 * δ)^2 := by
  have center_distance := projectiveDist_unitRep_le_of_wedgeSq_le hp hw hδ.le hCap
  have in_enlargement (z : Vec) (hz : z ≠ 0) (hEdge : projectiveWedgeSq p z ≤ δ^2) :
      projectiveWedgeSq z w ≤ (4 * δ)^2 := by
    have low_distance := projectiveDist_unitRep_le_of_wedgeSq_le hp hz hδ.le hEdge
    rw [projectiveDist_comm] at low_distance
    have distance : projectiveDist (unitRep z) (unitRep w) ≤ 4 * δ := by
      have triangle := projectiveDist_triangle (unitRep z) (unitRep p) (unitRep w)
      linarith only [low_distance, center_distance, triangle]
    exact (projectiveWedgeSq_compare_unitRep_dist hz hw).2.trans
      ((sq_le_sq₀ (projectiveDist_nonneg _ _) (by positivity)).mpr distance)
  exact ⟨in_enlargement q hq hPQ, in_enlargement r hr hPR⟩

theorem angularNearWeight_slots_same_wedge_enlargement {ϑ : ℝ → ℝ}
    (hCut : ∀ s : ℝ, 1 ≤ s → ϑ s = 0) {δ : ℝ} (hδ : 0 < δ)
    {p q r w : Vec} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hw : w ≠ 0)
    (hCap : projectiveWedgeSq p w ≤ δ^2) (hNear : angularNearWeight ϑ δ p q r ≠ 0) :
    projectiveWedgeSq q w ≤ (4 * δ)^2 ∧ projectiveWedgeSq r w ≤ (4 * δ)^2 := by
  obtain ⟨pq, pr⟩ := angularNearWeight_nonzero_edges hCut hδ hNear
  exact near_wedge_slots_same_wedge_enlargement hδ hp hq hr hw hCap pq.le pr.le

end AnalysisFormalization.Analysis.ProjectiveNullCaps
