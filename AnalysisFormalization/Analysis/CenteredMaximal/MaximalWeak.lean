module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! # The weak bound for the centered maximal operator -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.CenteredMaximal

abbrev Space := EuclideanSpace ℝ (Fin 4)

open MeasureTheory Set Metric
open scoped ENNReal BigOperators

/-- Points with a positive witness radius bounded by `R`. -/
def ballLevel (g : Space → ℝ≥0∞) (level : ℝ≥0∞) (R : ℝ) : Set Space :=
  {x | ∃ r : ℝ, 0<r ∧ r ≤ R ∧ level*volume (closedBall x r) < ∫⁻ y in closedBall x r, g y}

private theorem volume_four_ball (x : Space) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x (4*r)) = 256 * volume (closedBall x r) := by
  rw [Measure.addHaar_closedBall_mul volume x (by norm_num : (0 : ℝ) ≤ 4) hr,
    Measure.addHaar_closedBall_center volume x]
  norm_num [show Module.finrank ℝ Space = 4 from finrank_euclideanSpace_fin]

theorem ballLevel_weak_one (g : Space → ℝ≥0∞) (level : ℝ≥0∞) (R : ℝ) :
    level * volume (ballLevel g level R) ≤ 256 * ∫⁻ x, g x := by
  classical
  let T := ballLevel g level R
  choose! radius witness using (show ∀ x ∈ T, ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      level * volume (closedBall x r) < ∫⁻ y in closedBall x r, g y from fun _ hx => hx)
  obtain ⟨U, selected, disjoint, enlarged⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      T id radius R (fun x hx => (witness x hx).2.1) 4 (by norm_num)
  change U.PairwiseDisjoint (fun x => closedBall x (radius x)) at disjoint
  have disjoint_open : U.PairwiseDisjoint (fun x => ball x (radius x)) := by
    intro a ha b hb hne
    exact (disjoint ha hb hne).mono ball_subset_closedBall ball_subset_closedBall
  have countable : U.Countable := disjoint_open.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun x hx => ⟨x, mem_ball_self (witness x (selected hx)).1⟩)
  have covers : T ⊆ ⋃ y ∈ U, closedBall y (4 * radius y) := by
    intro x hx
    obtain ⟨y, hy, contains⟩ := enlarged x hx
    exact mem_iUnion₂.mpr ⟨y, hy, contains (mem_closedBall_self (witness x hx).1.le)⟩
  have measure_bound : volume T ≤ ∑' y : U, volume (closedBall (y : Space) (4 * radius y)) :=
    (measure_mono covers).trans (measure_biUnion_le volume countable _)
  have restricted_sum : (∑' y : U, ∫⁻ x in closedBall (y : Space) (radius y), g x) ≤ ∫⁻ x, g x := by
    rw [← lintegral_biUnion (μ := volume) countable (fun _ _ => measurableSet_closedBall) disjoint g]
    exact setLIntegral_le_lintegral _ _
  calc
    _ ≤ level * ∑' y : U, volume (closedBall (y : Space) (4 * radius y)) :=
      mul_le_mul_right measure_bound level
    _ = 256 * ∑' y : U, level * volume (closedBall (y : Space) (radius y)) := by
      have volume_scale (y : U) : volume (closedBall (y : Space) (4*radius y)) =
          256 * volume (closedBall (y : Space) (radius y)) :=
        volume_four_ball y (witness y (selected y.2)).1.le
      simp_rw [volume_scale, ENNReal.tsum_mul_left]
      ac_rfl
    _ ≤ 256 * ∑' y : U, ∫⁻ x in closedBall (y : Space) (radius y), g x :=
      mul_le_mul_right (tsum_le_tsum fun y : U => (witness (y : Space) (selected y.2)).2.2.le) 256
    _ ≤ _ := mul_le_mul_right restricted_sum 256

/-- The four-dimensional weak estimate over all positive real radii. -/
theorem centered_maximal_weak_one (g : Space → ℝ≥0∞) (level : ℝ≥0∞) :
    level * volume {x | ∃ r : ℝ, 0<r ∧ level*volume (closedBall x r) < ∫⁻ y in closedBall x r, g y} ≤
      256 * ∫⁻ y, g y := by
  let levels (n : ℕ) := ballLevel g level n
  have monotone : Monotone levels := by
    intro n k hn x hx
    obtain ⟨r, positive, upper, large⟩ := hx
    exact ⟨r, positive, upper.trans (by exact_mod_cast hn), large⟩
  have exhaustion : {x | ∃ r : ℝ, 0<r ∧ level*volume (closedBall x r) <
      ∫⁻ y in closedBall x r, g y} = ⋃ n, levels n := by
    ext x
    constructor
    · rintro ⟨r, positive, large⟩
      obtain ⟨n, upper⟩ := exists_nat_ge r
      exact mem_iUnion.mpr ⟨n, r, positive, upper, large⟩
    · intro hx
      obtain ⟨n, r, positive, _, large⟩ := mem_iUnion.mp hx
      exact ⟨r, positive, large⟩
  rw [exhaustion, monotone.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le (fun n => ballLevel_weak_one g level n)

end AnalysisFormalization.Analysis.CenteredMaximal
