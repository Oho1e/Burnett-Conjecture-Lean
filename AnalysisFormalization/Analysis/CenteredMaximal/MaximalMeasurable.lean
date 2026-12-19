module

public import AnalysisFormalization.Analysis.CenteredMaximal.MaximalTail

@[expose] public section

/-! # Measurability of the centered maximal function for real radii -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.CenteredMaximal

open MeasureTheory Filter Metric Set
open scoped ENNReal Topology

/-- A strict witness survives a small displacement of the center after enlarging its ball. -/
theorem centeredMax_open (g : Space → ℝ≥0∞) (level : ℝ≥0∞) : IsOpen {x | level < centeredMax g x} := by
  apply Metric.isOpen_iff.mpr
  intro x hx
  obtain ⟨r, positive, witness⟩ := (centeredMax_level g level x).mp hx
  have volume_ne_zero := (measure_closedBall_pos volume x positive).ne'
  have finite : level ≠ ⊤ := by
    intro infinite
    simp [infinite, ENNReal.top_mul volume_ne_zero] at witness
  let unitVolume := volume (ball (0 : Space) 1)
  let cost (a : ℝ) := level * (ENNReal.ofReal (a^4) * unitVolume)
  have continuous_cost : Continuous cost :=
    (ENNReal.continuous_const_mul finite).comp
      ((ENNReal.continuous_mul_const (measure_ball_lt_top.ne : unitVolume ≠ ⊤)).comp
        (ENNReal.continuous_ofReal.comp (continuous_id.pow 4)))
  have cost_eq (y : Space) (a : ℝ) (ha : 0 ≤ a) : level * volume (closedBall y a) = cost a := by
    rw [Measure.addHaar_closedBall volume y ha,
      show Module.finrank ℝ Space = 4 from finrank_euclideanSpace_fin]
  let mass := ∫⁻ y in closedBall x r, g y
  have cost_lt : cost r < mass := by
    simpa only [cost_eq x r positive.le] using witness
  have eventually_lt : {a | cost a < mass} ∈ 𝓝 r :=
    continuous_cost.continuousAt (isOpen_Iio.mem_nhds cost_lt)
  obtain ⟨δ, δpos, all_near⟩ := Metric.mem_nhds_iff.mp eventually_lt
  let R := r + δ/2
  have grew : r < R := by dsimp [R]; linarith
  have radius_near : R ∈ ball r δ := by
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr grew.le)]
    dsimp [R]
    linarith
  have cost_at_R : cost R < mass := all_near radius_near
  refine ⟨R-r, sub_pos.mpr grew, ?_⟩
  intro y hy
  have contains : closedBall x r ⊆ closedBall y R := by
    apply closedBall_subset_closedBall'
    rw [dist_comm]
    have near := mem_ball.mp hy
    linarith
  apply (centeredMax_level g level y).mpr
  refine ⟨R, positive.trans grew, ?_⟩
  rw [cost_eq y R (positive.trans grew).le]
  exact cost_at_R.trans_le (lintegral_mono_set contains)

theorem centeredMax_measurable (g : Space → ℝ≥0∞) : Measurable (centeredMax g) :=
  measurable_of_Ioi fun level => (centeredMax_open g level).measurableSet

end AnalysisFormalization.Analysis.CenteredMaximal
