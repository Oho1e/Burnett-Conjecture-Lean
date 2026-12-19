module

public import AnalysisFormalization.Analysis.CenteredMaximal.MaximalLp

@[expose] public section

/-! # Bounding a positive kernel by a family of balls -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.ShiftedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Metric Set
open scoped ENNReal

theorem ball_mass_le_centeredMax (g : Space → ℝ≥0∞) (x : Space) {r : ℝ} (hr : 0 < r) :
    (∫⁻ y in closedBall x r, g y) ≤ volume (closedBall x r) * centeredMax g x := by
  have average : (∫⁻ y in closedBall x r, g y) / volume (closedBall x r) ≤ centeredMax g x :=
    le_iSup (fun t : {t : ℝ // 0 < t} => (∫⁻ y in closedBall x t, g y) / volume (closedBall x t)) ⟨r,hr⟩
  exact (ENNReal.div_le_iff' (measure_closedBall_pos volume x hr).ne'
    measure_closedBall_lt_top.ne).mp average

theorem kernel_le_centeredMax (g K : Space → ℝ≥0∞) (hg : Measurable g) (x : Space)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (a : ℕ → ℝ≥0∞)
    (hK : ∀ y, K y ≤ ∑' n, (closedBall x (r n)).indicator (fun _ => a n) y) :
    (∫⁻ y, K y * g y) ≤ (∑' n, a n * volume (closedBall x (r n))) * centeredMax g x := by
  let term (n : ℕ) := (closedBall x (r n)).indicator (fun y => a n * g y)
  have measurable_term (n : ℕ) : Measurable (term n) :=
    (measurable_const.mul hg).indicator measurableSet_closedBall
  have dominates (y : Space) : K y * g y ≤ ∑' n, term n y := by
    calc
      _ ≤ (∑' n, (closedBall x (r n)).indicator (fun _ => a n) y) * g y := mul_le_mul_left (hK y) _
      _ = _ := by simp only [term, Set.indicator_mul_left, ENNReal.tsum_mul_right]
  have mass_bound (n : ℕ) : (∫⁻ y, term n y) ≤
      (a n * volume (closedBall x (r n))) * centeredMax g x := by
    calc
      _ = a n * ∫⁻ y in closedBall x (r n), g y := by
        simp only [term, lintegral_indicator measurableSet_closedBall, lintegral_const_mul _ hg]
      _ ≤ a n * (volume (closedBall x (r n)) * centeredMax g x) :=
        mul_le_mul_right (ball_mass_le_centeredMax g x (hr n)) _
      _ = _ := (mul_assoc _ _ _).symm
  calc
    _ ≤ ∫⁻ y, ∑' n, term n y := lintegral_mono dominates
    _ = ∑' n, ∫⁻ y, term n y := lintegral_tsum (fun n => (measurable_term n).aemeasurable)
    _ ≤ ∑' n, (a n * volume (closedBall x (r n))) * centeredMax g x := tsum_le_tsum mass_bound
    _ = _ := ENNReal.tsum_mul_right

end AnalysisFormalization.Analysis.ShiftedFourierWindow
