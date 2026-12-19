module

public import AnalysisFormalization.Analysis.AngularCaps.ProjectiveNullGeometry

@[expose] public section

/-! # Finite separated covers for the projective chordal distance -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Metric Set

theorem exists_projectiveSeparated_subcover (s : Finset Vec) {r : ℝ} (hr : 0 ≤ r) :
    ∃ t : Finset Vec, t ⊆ s ∧ (↑t : Set Vec).Pairwise (fun x y => r < projectiveDist x y) ∧
      ∀ x ∈ s, ∃ y ∈ t, projectiveDist x y ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert z s _ ih =>
    obtain ⟨t, subset, separated, covers⟩ := ih
    by_cases near : ∃ y ∈ t, projectiveDist z y ≤ r
    · refine ⟨t, fun x member => Finset.mem_insert_of_mem (subset member), separated, fun x member => ?_⟩
      rcases Finset.mem_insert.mp member with rfl | prior
      · exact near
      · exact covers x prior
    · have far (y : Vec) (hy : y ∈ t) : r < projectiveDist z y :=
        lt_of_not_ge fun distance => near ⟨y, hy, distance⟩
      refine ⟨insert z t, Finset.insert_subset_insert _ subset, ?_, fun x member => ?_⟩
      · rw [Finset.coe_insert]
        apply separated.insert
        intro y hy _
        exact ⟨far y hy, (projectiveDist_comm z y) ▸ far y hy⟩
      · rcases Finset.mem_insert.mp member with at_z | prior
        · subst x
          exact ⟨z, Finset.mem_insert_self _ _, by simpa only [projectiveDist_self] using hr⟩
        · obtain ⟨y, hy, estimate⟩ := covers x prior
          exact ⟨y, Finset.mem_insert_of_mem hy, estimate⟩

theorem projective_openCap_eq_signed_balls (w : Vec) (r : ℝ) :
    {v : Vec | projectiveDist v w < r} = ball w r ∪ ball (-w) r := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_union, projectiveDist, Metric.mem_ball, dist_eq_norm,
    sub_neg_eq_add, min_lt_iff]

theorem unitNull_closed_under_sign {m : Form} {v : Vec} (hv : v ∈ unitNull m) : -v ∈ unitNull m := by
  refine ⟨by simpa only [norm_neg] using hv.1, ?_⟩
  rw [← neg_one_smul ℝ v, quadratic_smul, hv.2, mul_zero]

end AnalysisFormalization.Analysis.ProjectiveNullCaps
