module

public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonPartition

@[expose] public section

/-! # Volume of the enlarged exceptional region -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Metric Set Function
open scoped ENNReal

theorem eightfold_exceptional_volume {u : Set Space} (hu : u.Countable) (r : Space → ℝ) (hr : ∀ i : u, 0<r i)
    (Q : u → Set Space) (disj : Pairwise (Disjoint on Q)) (sub : ∀ i : u, closedBall (i:Space) (r i) ⊆ Q i)
    (g : Space → ℝ≥0∞) (a : ℝ≥0∞)
    (lower : ∀ i : u, a * volume (closedBall (i:Space) (r i)) < ∫⁻ y in closedBall (i:Space) (r i), g y) :
    a*volume (⋃ i : u, closedBall (i:Space) (8*r i)) ≤ 4096*∫⁻ y,g y := by
  let _ : Countable u := hu.to_subtype
  let inner (i : u) := closedBall (i:Space) (r i)
  let outer (i : u) := closedBall (i:Space) (8*r i)
  have disjoint_inner : Pairwise (Disjoint on inner) := fun i j h => (disj h).mono (sub i) (sub j)
  have volume_scale (i : u) : volume (outer i) = 4096 * volume (inner i) := by
    dsimp only [outer, inner]
    rw [Measure.addHaar_closedBall_mul volume (i:Space) (by norm_num : (0:ℝ) ≤ 8) (hr i).le,
      Measure.addHaar_closedBall_center volume (i:Space)]
    norm_num [show Module.finrank ℝ Space = 4 from finrank_euclideanSpace_fin]
  have inner_mass : (∑' i : u, ∫⁻ y in inner i,g y) ≤ ∫⁻ y,g y := by
    rw [← lintegral_iUnion (fun _ => measurableSet_closedBall) disjoint_inner g]
    exact setLIntegral_le_lintegral _ _
  change a * volume (⋃ i, outer i) ≤ _
  calc
    _ ≤ a * ∑' i : u, volume (outer i) := mul_le_mul_right (measure_iUnion_le outer) a
    _ = 4096 * ∑' i : u, a * volume (inner i) := by
      simp_rw [volume_scale, ENNReal.tsum_mul_left]
      ac_rfl
    _ ≤ 4096 * ∑' i : u, ∫⁻ y in inner i,g y :=
      mul_le_mul_right (tsum_le_tsum (fun i => (lower i).le)) 4096
    _ ≤ _ := mul_le_mul_right inner_mass 4096

end AnalysisFormalization.Analysis.SignedFourierWindow
