module

public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonBalls

@[expose] public section

/-! # Measurable regions between the selected balls and their enlargements -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Metric Set Function
open scoped ENNReal

private def region {ι : Type*} [Encodable ι] (inner outer : ι → Set Space) (i : ι) : Set Space :=
  inner i ∪ ((outer i \ ⋃ j, inner j) \ ⋃ j, ⋃ (_ : Encodable.encode j < Encodable.encode i), outer j)

private theorem region_measurable {ι : Type*} [Encodable ι] (inner outer : ι → Set Space)
    (inner_measurable : ∀ i, MeasurableSet (inner i)) (outer_measurable : ∀ i, MeasurableSet (outer i)) (i : ι) :
    MeasurableSet (region inner outer i) := by
  have earlier : MeasurableSet (⋃ j, ⋃ (_ : Encodable.encode j < Encodable.encode i), outer j) :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => outer_measurable j
  exact (inner_measurable i).union (((outer_measurable i).diff (MeasurableSet.iUnion inner_measurable)).diff earlier)

private theorem region_partition {ι : Type*} [Encodable ι] (inner outer : ι → Set Space)
    (disjoint : Pairwise (Disjoint on inner)) (nesting : ∀ i, inner i ⊆ outer i) :
    Pairwise (Disjoint on region inner outer) ∧
    (∀ i, inner i ⊆ region inner outer i ∧ region inner outer i ⊆ outer i) ∧
    (⋃ i, region inner outer i) = ⋃ i, outer i := by
  classical
  have contains (i : ι) : inner i ⊆ region inner outer i := fun _ hx => Or.inl hx
  have contained (i : ι) : region inner outer i ⊆ outer i := fun _ hx =>
    hx.elim (fun h => nesting i h) (fun h => h.1.1)
  refine ⟨?_, fun i => ⟨contains i, contained i⟩, Subset.antisymm (iUnion_mono contained) ?_⟩
  · intro i j different
    refine disjoint_left.mpr fun x hi hj => ?_
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · exact disjoint_left.mp (disjoint different) hi hj
    · exact hj.1.2 (mem_iUnion.mpr ⟨i, hi⟩)
    · exact hi.1.2 (mem_iUnion.mpr ⟨j, hj⟩)
    · rcases lt_or_gt_of_ne (Encodable.encode_injective.ne different) with earlier|earlier
      · exact hj.2 (mem_iUnion₂.mpr ⟨i, earlier, hi.1.1⟩)
      · exact hi.2 (mem_iUnion₂.mpr ⟨j, earlier, hj.1.1⟩)
  · intro x hx
    by_cases reserved : x ∈ ⋃ i, inner i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp reserved
      exact mem_iUnion.mpr ⟨i, contains i hi⟩
    have hit : ∃ n : ℕ, ∃ i : ι, Encodable.encode i = n ∧ x ∈ outer i := by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨_, i, rfl, hi⟩
    obtain ⟨i, first, hi⟩ := Nat.find_spec hit
    refine mem_iUnion.mpr ⟨i, Or.inr ⟨⟨hi, reserved⟩, ?_⟩⟩
    intro earlier
    obtain ⟨j, small, hj⟩ := mem_iUnion₂.mp earlier
    exact Nat.find_min hit (small.trans_le first.le) ⟨j, rfl, hj⟩

theorem calderon_regions (g : Space → ℝ≥0∞) (hg : (∫⁻ y,g y) < ⊤) (a : ℝ≥0∞) (ha : 0<a) :
    ∃ (u : Set Space) (r : Space → ℝ) (Q : u → Set Space), u.Countable ∧ Pairwise (Disjoint on Q) ∧
      (∀ i : u, MeasurableSet (Q i) ∧ 0<r i ∧ closedBall (i:Space) (r i) ⊆ Q i ∧ Q i ⊆ closedBall (i:Space) (4*r i)) ∧
      {x | a < centeredMax g x} ⊆ ⋃ i : u, Q i ∧
      (∀ i : u, a * volume (closedBall (i:Space) (r i)) < ∫⁻ y in closedBall (i:Space) (r i), g y) ∧
      (∀ i : u, (∫⁻ y in Q i, g y) ≤ a * (256*volume (Q i))) := by
  classical
  obtain ⟨u, r, countable, ball_disjoint, ball_cover, inner_average, outer_average⟩ := calderon_ball_selection g hg a ha
  let _ : Encodable u := countable.toEncodable
  let B (i : u) := closedBall (i:Space) (r i)
  let U (i : u) := closedBall (i:Space) (4*r i)
  have disjoint : Pairwise (Disjoint on B) := fun i j hij => ball_disjoint i.2 j.2 (Subtype.coe_injective.ne hij)
  have rpos (i : u) : 0 < r i := (inner_average i i.2).1
  have nesting (i : u) : B i ⊆ U i := closedBall_subset_closedBall (by linarith [rpos i])
  obtain ⟨region_disjoint, containment, union_eq⟩ := region_partition B U disjoint nesting
  let Q := region B U
  have measurable (i : u) : MeasurableSet (Q i) := region_measurable B U
    (fun _ => measurableSet_closedBall) (fun _ => measurableSet_closedBall) i
  have cover (x : Space) (hx : a < centeredMax g x) : x ∈ ⋃ i : u, Q i := by
    change x ∈ ⋃ i : u, region B U i
    rw [union_eq]
    obtain ⟨y, hy, inside⟩ := mem_iUnion₂.mp (ball_cover hx)
    exact mem_iUnion.mpr ⟨⟨y,hy⟩, inside⟩
  refine ⟨u, r, Q, countable, region_disjoint, fun i => ⟨measurable i, rpos i, containment i⟩,
    fun x hx => cover x hx, fun i => (inner_average i i.2).2, ?_⟩
  intro i
  have dilation : volume (U i) = 256 * volume (B i) := by
    dsimp only [U, B]
    rw [Measure.addHaar_closedBall_mul volume (i:Space) (by norm_num : (0:ℝ) ≤ 4) (rpos i).le,
      Measure.addHaar_closedBall_center volume (i:Space)]
    norm_num [show Module.finrank ℝ Space = 4 from finrank_euclideanSpace_fin]
  have volume_le : volume (U i) ≤ 256 * volume (Q i) := by
    rw [dilation]
    exact mul_le_mul_right (measure_mono (containment i).1) 256
  exact (lintegral_mono_set (containment i).2).trans
    ((outer_average i i.2).trans (mul_le_mul_right volume_le a))

end AnalysisFormalization.Analysis.SignedFourierWindow
