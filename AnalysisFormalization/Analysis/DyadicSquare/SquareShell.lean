module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import AnalysisFormalization.Analysis.Fourier.Projection

@[expose] public section

/-! # Overlap of dyadic dilates of a frequency annulus -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.DyadicSquare

abbrev Space := EuclideanSpace ℝ (Fin 4)

open MeasureTheory Finset AnalysisFormalization.Fourier
open scoped BigOperators

/-- Pull back a bounded frequency symbol by a positive dilation. -/
def rescaleSymbol (m : BoundedSymbol Space) (s : ℝ) (hs : 0 < s) : BoundedSymbol Space where
  toFun := fun ξ => m (s • ξ)
  bound := m.bound
  bound_nonneg := m.bound_nonneg
  norm_le ξ := m.norm_le _
  measurable := by
    apply m.measurable.comp_quasiMeasurePreserving
    have continuous : Continuous (fun ξ : Space => s • ξ) := continuous_const_smul s
    refine ⟨continuous.measurable.aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul (volume : Measure Space) hs.ne']
    exact Measure.smul_absolutelyContinuous

private theorem annular_index_le_succ (t : ℝ) (ht : 0 < t) (ξ : Space) (j k : ℕ)
    (hj : 1/2 < ‖(((2 : ℝ)^j * t) • ξ)‖) (hk : ‖(((2 : ℝ)^k * t) • ξ)‖ < 2) :
    k ≤ j + 1 := by
  by_contra! h
  have separated : j + 2 ≤ k := by omega
  have e (i : ℕ) : ‖(((2 : ℝ)^i * t) • ξ)‖ = (2 : ℝ)^i * t * ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity) ht.le)]
  have power : (2 : ℝ)^(j + 2) ≤ (2 : ℝ)^k := pow_le_pow_right₀ (by norm_num) separated
  have compare : 4 * ((2 : ℝ)^j * t * ‖ξ‖) ≤ (2 : ℝ)^k * t * ‖ξ‖ := by
    calc
      _ = (2 : ℝ)^(j + 2) * t * ‖ξ‖ := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right power ht.le) (norm_nonneg _)
  rw [e] at hj hk
  linarith

/-- At any frequency the dyadic annular indicators can meet at most two scales. -/
theorem two_annular_scales (m : BoundedSymbol Space)
    (hcut : ∀ ξ, m ξ ≠ 0 → 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 2) (t : ℝ) (ht : 0 < t) (ξ : Space) (I : Finset ℕ) :
    ∑ k ∈ I, ‖m (((2:ℝ)^k*t) • ξ)‖^2 ≤ 2 * m.bound^2 := by
  classical
  let value (k : ℕ) := m (((2 : ℝ)^k * t) • ξ)
  let active := I.filter (fun k => value k ≠ 0)
  have count : active.card ≤ 2 := by
    by_cases he : active.Nonempty
    · let j := active.min' he
      have hj := (hcut _ (mem_filter.mp (min'_mem active he)).2).1
      have within : active ⊆ {j, j + 1} := by
        intro k hk
        have lower : j ≤ k := min'_le active k hk
        have upper := annular_index_le_succ t ht ξ j k hj (hcut _ (mem_filter.mp hk).2).2
        simp only [mem_insert, mem_singleton]
        omega
      exact (card_le_card within).trans card_le_two
    · simp [not_nonempty_iff_eq_empty.mp he]
  have supported : (∑ k ∈ active, ‖value k‖^2) = ∑ k ∈ I, ‖value k‖^2 := by
    apply sum_subset (filter_subset _ _)
    intro k hk inactive
    have zero : value k = 0 := by
      simpa only [active, mem_filter, hk, true_and, not_not] using inactive
    simp [zero]
  calc
    (∑ k ∈ I, ‖value k‖^2) = ∑ k ∈ active, ‖value k‖^2 := supported.symm
    _ ≤ ∑ _k ∈ active, m.bound^2 := by
      apply sum_le_sum
      intro k _
      exact (sq_le_sq₀ (norm_nonneg _) m.bound_nonneg).mpr (m.norm_le _)
    _ = (active.card : ℝ) * m.bound^2 := by simp
    _ ≤ 2 * m.bound^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (sq_nonneg _)

end AnalysisFormalization.Analysis.DyadicSquare
