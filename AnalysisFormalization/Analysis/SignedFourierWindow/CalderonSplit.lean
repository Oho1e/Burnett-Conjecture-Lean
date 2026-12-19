module

public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonMass

@[expose] public section

/-! # Calderón–Zygmund decomposition for an integrable Borel representative -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Metric Set Function
open scoped ENNReal

theorem calderon_decomposition (f : Space → ℂ) (hmf : Measurable f) (hf : Integrable f)
    (a : ℝ≥0∞) (ha : 0 < a) :
    ∃ (u : Set Space) (r : Space → ℝ) (Q : u → Set Space), u.Countable ∧ Pairwise (Disjoint on Q) ∧
      (∀ i : u, MeasurableSet (Q i) ∧ 0 < r i ∧ Q i ⊆ closedBall (i:Space) (4*r i)) ∧
      Measurable (goodPart f Q) ∧ (∀ x, goodPart f Q x + ∑' i, badBlock f (Q i) x = f x) ∧
      (∀ᵐ x ∂volume, ‖goodPart f Q x‖ₑ ≤ a*256) ∧
      (∀ i, Integrable (badBlock f (Q i)) ∧ (∫ x, badBlock f (Q i) x) = 0) ∧
      (∑' i, ∫⁻ x, ‖badBlock f (Q i) x‖ₑ) ≤ 2*∫⁻ x, ‖f x‖ₑ ∧
      a * volume (⋃ i : u, closedBall (i:Space) (8*r i)) ≤ 4096*∫⁻ x, ‖f x‖ₑ := by
  let magnitude (x : Space) := ‖f x‖ₑ
  have finite_mass : (∫⁻ x, magnitude x) < ⊤ := hasFiniteIntegral_iff_eNorm.mp hf.hasFiniteIntegral
  obtain ⟨u, r, Q, countable, disjoint, geometry, cover, inner_average, average_bound⟩ :=
    calderon_regions magnitude finite_mass a ha
  let _ : Countable u := countable.to_subtype
  have measurable_region (i : u) : MeasurableSet (Q i) := (geometry i).1
  have radius_pos (i : u) : 0<r i := (geometry i).2.1
  have inner (i : u) : closedBall (i:Space) (r i) ⊆ Q i := (geometry i).2.2.1
  have outer (i : u) : Q i ⊆ closedBall (i:Space) (4*r i) := (geometry i).2.2.2
  have finite_region (i : u) : volume (Q i) < ⊤ := (measure_mono (outer i)).trans_lt measure_closedBall_lt_top
  have positive_region (i : u) : 0 < volume (Q i) :=
    (measure_closedBall_pos volume (i:Space) (radius_pos i)).trans_le (measure_mono (inner i))
  have mean (i : u) : ‖⨍ y in Q i, f y‖ₑ ≤ a*256 :=
    bounded_region_average f (Q i) (positive_region i) (finite_region i) a (average_bound i)
  have cancellation (i : u) : Integrable (badBlock f (Q i)) ∧ (∫ x, badBlock f (Q i) x) = 0 := by
    obtain ⟨integrable_block, integral_zero, _⟩ := bad_block_integral f hf (Q i) (measurable_region i) (finite_region i)
    exact ⟨integrable_block, integral_zero⟩
  have total : (∑' i, ∫⁻ x, ‖badBlock f (Q i) x‖ₑ) ≤ 2*∫⁻ x, magnitude x :=
    (bad_blocks_total f hf Q measurable_region disjoint finite_region).trans
      (mul_le_mul_right (setLIntegral_le_lintegral (⋃ i, Q i) magnitude) 2)
  exact ⟨u, r, Q, countable, disjoint, fun i => ⟨measurable_region i, radius_pos i, outer i⟩,
    goodPart_measurable f hmf Q measurable_region disjoint, good_add_bad f Q disjoint,
    good_ae_bound f hf Q disjoint a cover mean, cancellation, total,
    eightfold_exceptional_volume countable r radius_pos Q disjoint inner magnitude a inner_average⟩

end AnalysisFormalization.Analysis.SignedFourierWindow
