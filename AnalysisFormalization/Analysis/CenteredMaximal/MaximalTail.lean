module

public import AnalysisFormalization.Analysis.CenteredMaximal.MaximalWeak

@[expose] public section

/-! # Distribution estimates for the centered maximal function -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.CenteredMaximal

open MeasureTheory Metric Set
open scoped ENNReal

def centeredMax (g : Space → ℝ≥0∞) (x : Space) : ℝ≥0∞ :=
  ⨆ r : {t : ℝ // 0<t}, (∫⁻ y in closedBall x r, g y) / volume (closedBall x r)

theorem centeredMax_level (g : Space → ℝ≥0∞) (level : ℝ≥0∞) (x : Space) :
    level < centeredMax g x ↔ ∃ r : ℝ, 0<r ∧
      level*volume (closedBall x r) < ∫⁻ y in closedBall x r, g y := by
  have threshold (r : ℝ) (hr : 0 < r) :
      level < (∫⁻ y in closedBall x r, g y) / volume (closedBall x r) ↔
        level * volume (closedBall x r) < ∫⁻ y in closedBall x r, g y :=
    ENNReal.lt_div_iff_mul_lt (.inl (measure_closedBall_pos volume x hr).ne')
      (.inl measure_closedBall_lt_top.ne)
  rw [centeredMax, lt_iSup_iff]
  constructor
  · rintro ⟨⟨r, hr⟩, h⟩
    exact ⟨r, hr, (threshold r hr).mp h⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨⟨r, hr⟩, (threshold r hr).mpr h⟩

theorem centeredMax_weak_type (g : Space → ℝ≥0∞) (level : ℝ≥0∞) :
    level*volume {x | level < centeredMax g x} ≤ 256 * ∫⁻ y, g y := by
  simp_rw [centeredMax_level]
  exact centered_maximal_weak_one g level

def upperTail (g : Space → ℝ≥0∞) (a : ℝ≥0∞) (y : Space) : ℝ≥0∞ := if a < g y then g y else 0

/-- The portion of the input above `a` controls the maximal distribution at `2 * a`. -/
theorem centeredMax_tail (g : Space → ℝ≥0∞) (a : ℝ≥0∞) :
    a * volume {x | 2*a < centeredMax g x} ≤ 256 * ∫⁻ y, upperTail g a y := by
  have dominated (y : Space) : g y ≤ a + upperTail g a y := by
    by_cases hy : a < g y
    · simp only [upperTail, ite_eq_left hy]
      calc
        g y = 0 + g y := (zero_add _).symm
        _ ≤ a + g y := add_le_add zero_le le_rfl
    · simpa only [upperTail, ite_eq_right hy, add_zero] using le_of_not_gt hy
  have inclusion : {x | 2*a < centeredMax g x} ⊆ {x | a < centeredMax (upperTail g a) x} := by
    intro x hx
    obtain ⟨r, hr, witness⟩ := (centeredMax_level g (2*a) x).mp hx
    apply (centeredMax_level (upperTail g a) a x).mpr
    refine ⟨r, hr, lt_of_not_ge ?_⟩
    intro small
    have integrals : (∫⁻ y in closedBall x r, g y) ≤
        a * volume (closedBall x r) + ∫⁻ y in closedBall x r, upperTail g a y := by
      calc
        _ ≤ ∫⁻ y in closedBall x r, a + upperTail g a y := lintegral_mono dominated
        _ = _ := by rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ]
    rw [two_mul, add_mul] at witness
    exact (not_lt_of_ge (integrals.trans (add_le_add le_rfl small))) witness
  calc
    _ ≤ a * volume {x | a < centeredMax (upperTail g a) x} := mul_le_mul_right (measure_mono inclusion) a
    _ ≤ _ := centeredMax_weak_type (upperTail g a) a

end AnalysisFormalization.Analysis.CenteredMaximal
