module

public import AnalysisFormalization.Analysis.AngularCaps.ProjectiveSeparated
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! # Packing by disjoint ambient balls -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Finset Set Metric MeasureTheory
open scoped BigOperators ENNReal

private abbrev unitVolume : ℝ := (volume : Measure Vec).real (ball (0 : Vec) 1)

private theorem unitVolume_pos : 0 < unitVolume :=
  ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

private theorem ball_volume_real (v : Vec) (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure Vec).real (ball v r) = r ^ 4 * unitVolume := by
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume v r,
    Measure.addHaar_real_closedBall volume v hr, finrank_euclideanSpace_fin]

theorem card_ambientBall_packing_le {ι : Type*} (s : Finset ι) (c : ι → Vec) (v : Vec) {r R : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) (hNear : ∀ i ∈ s, dist (c i) v ≤ R)
    (hSep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * r ≤ dist (c i) (c j)) :
    (s.card : ℝ) ≤ ((R + r) / r) ^ 4 := by
  let balls (i : ι) := ball (c i) r
  have disjoint_balls : PairwiseDisjoint (↑s : Set ι) balls := by
    intro i hi j hj different
    refine Set.disjoint_left.mpr fun z in_i in_j => ?_
    have triangle := (hSep i hi j hj different).trans (dist_triangle (c i) z (c j))
    rw [dist_comm (c i) z] at triangle
    linarith only [triangle, Metric.mem_ball.mp in_i, Metric.mem_ball.mp in_j]
  have contained : (⋃ i ∈ s, balls i) ⊆ ball v (R + r) := by
    intro z hz
    obtain ⟨i, hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hi, in_ball⟩ := Set.mem_iUnion.mp hz
    apply Metric.mem_ball.mpr ((dist_triangle z (c i) v).trans_lt ?_)
    linarith only [Metric.mem_ball.mp in_ball, hNear i hi]
  have volume_bound : (∑ i ∈ s, (volume : Measure Vec) (balls i)) ≤ volume (ball v (R + r)) := by
    rw [← measure_biUnion_finset disjoint_balls (fun i _ => measurableSet_ball (x := c i) (ε := r))]
    exact measure_mono contained
  have real_bound := ENNReal.toReal_mono (measure_ball_lt_top.ne) volume_bound
  rw [ENNReal.toReal_sum (fun i _ => measure_ball_lt_top.ne)] at real_bound
  change (∑ i ∈ s, (volume : Measure Vec).real (ball (c i) r)) ≤ (volume : Measure Vec).real (ball v (R + r)) at real_bound
  simp only [ball_volume_real _ r hr.le, ball_volume_real v (R + r) (add_nonneg hR hr.le)] at real_bound
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at real_bound
  have count_bound : (s.card : ℝ) * r ^ 4 ≤ (R + r) ^ 4 := (mul_le_mul_iff_left₀ unitVolume_pos).mp real_bound
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos hr _)).mpr count_bound

end AnalysisFormalization.Analysis.ProjectiveNullCaps
