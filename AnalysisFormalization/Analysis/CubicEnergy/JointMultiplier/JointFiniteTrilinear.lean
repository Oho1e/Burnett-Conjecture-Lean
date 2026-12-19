module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.JointWeightedSummation

@[expose] public section

/-! # The finite dyadic trilinear bound from the three window placements -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open AnalysisFormalization.Analysis.ShiftedFourierWindow
open AnalysisFormalization.Analysis.SignedFourierWindow
open MeasureTheory Finset
open scoped ENNReal ContDiff

private theorem two_offset_weights (C : ℝ≥0∞) (finite : C < ⊤) (u v : ℕ → ℕ → ℝ) (j k : ℕ) :
    (∑ i ∈ range 7, ∑ l ∈ range 7, C * ratioCost (u i l) j * ratioCost (v i l) k) < ⊤ :=
  ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.sum_lt_top.mpr fun _ _ =>
    ENNReal.mul_lt_top (ENNReal.mul_lt_top finite ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top

theorem joint_finite_trilinear (p s z : ℝ) (hp : 1 < p) (hs : 1 < s) (hz : 1 < z)
    (hb : triBalance p s z) :
    ∃ B₁ B₂ B₃ : ℝ≥0∞, B₁ < ⊤ ∧ B₂ < ⊤ ∧ B₃ < ⊤ ∧
      ∀ (m : Joint → ℝ), ContDiffOn ℝ ∞ m {y | y ≠ 0} →
        ∀ (t : ℝ), 0 < t → ∀ (n : ℕ) (f g h : SchwartzMap E ℂ),
        ‖∑ i : Fin n, testedBlock (symbolBlock m) (dyadicScale t i) f g h‖ₑ ≤
          (B₁ * kernelMoment (symbolBlock m) 1 1 + B₂ * kernelMoment (symbolBlock m) 5 1 +
            B₃ * kernelMoment (symbolBlock m) 1 5) * triLpMass f g h p s z := by
  obtain ⟨a, d, compact_a, annular_a, expansion⟩ := testedBlock_slot_expansion
  obtain ⟨C₁, C₂, C₃, finite₁, finite₂, finite₃, placements⟩ :=
    dyadic_three_placements a d compact_a annular_a p s z hp hs hz hb
  let F := range 7
  let c₁ (i j : ℕ) := C₁ * ratioCost (highOffset i) 1 * ratioCost (highOffset j) 1
  let c₂ (i _ : ℕ) := C₂ * ratioCost 32 5 * ratioCost (highOffset i) 1
  let c₃ (i _ : ℕ) := C₃ * ratioCost (highOffset i) 1 * ratioCost 32 5
  refine ⟨∑ i ∈ F, ∑ j ∈ F, c₁ i j, ∑ i ∈ F, ∑ j ∈ F, c₂ i j, ∑ i ∈ F, ∑ j ∈ F, c₃ i j,
    two_offset_weights C₁ finite₁ (fun i _ => highOffset i) (fun _ j => highOffset j) 1 1,
    two_offset_weights C₂ finite₂ (fun _ _ => 32) (fun i _ => highOffset i) 5 1,
    two_offset_weights C₃ finite₃ (fun i _ => highOffset i) (fun _ _ => 32) 1 5, ?_⟩
  intro m hm t ht n f g h
  let A := symbolBlock m
  obtain ⟨compact, smooth⟩ := symbolBlock_regular m hm
  let X (k : Fin n) (i j : ℕ) :=
    windowBlock A (dyadicScale t k) f g h a a d (highOffset i) (highOffset j) (1 / 4)
  let Y (k : Fin n) (i j : ℕ) := windowBlock A (dyadicScale t k) f g h d a a 32 (highOffset i) (highOffset j)
  let Z (k : Fin n) (i j : ℕ) := windowBlock A (dyadicScale t k) f g h a d a (highOffset i) 32 (highOffset j)
  let G := triLpMass f g h p s z
  let K₁ := kernelMoment A 1 1
  let K₂ := kernelMoment A 5 1
  let K₃ := kernelMoment A 1 5
  have positive (i : ℕ) : 0 < highOffset i := by unfold highOffset; positivity
  have bound_X (i j : ℕ) : ‖∑ k, X k i j‖ₑ ≤ c₁ i j * K₁ * G :=
    tested_window_sum_bound A compact smooth f g h a a d (highOffset i) (highOffset j) (1 / 4) t n
      1 1 C₁ G (fun y => (placements _ _ _ t (positive i) (positive j) (by norm_num) ht n f g h y).1)
  have bound_Y (i j : ℕ) : ‖∑ k, Y k i j‖ₑ ≤ c₂ i j * K₂ * G :=
    tested_window_sum_bound A compact smooth f g h d a a 32 (highOffset i) (highOffset j) t n
      5 1 C₂ G (fun y => (placements _ _ _ t (by norm_num) (positive i) (positive j) ht n f g h y).2.1)
  have bound_Z (i j : ℕ) : ‖∑ k, Z k i j‖ₑ ≤ c₃ i j * K₃ * G :=
    tested_window_sum_bound A compact smooth f g h a d a (highOffset i) 32 (highOffset j) t n
      1 5 C₃ G (fun y => (placements _ _ _ t (positive i) (by norm_num) (positive j) ht n f g h y).2.2)
  have rearrange : (∑ k : Fin n, testedBlock A (dyadicScale t k) f g h) =
      ∑ i ∈ F, ∑ j ∈ F, ((∑ k, X k i j) + (∑ k, Y k i j) + (∑ k, Z k i j)) := by
    change (∑ k : Fin n, testedBlock (symbolBlock m) (dyadicScale t k) f g h) = _
    simp_rw [expansion m hm]
    change (∑ k : Fin n, ∑ i ∈ F, ∑ j ∈ F, (X k i j + Y k i j + Z k i j)) = _
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib]
  have pointwise (i j : ℕ) :
      ‖(∑ k, X k i j) + (∑ k, Y k i j) + ∑ k, Z k i j‖ₑ ≤
        c₁ i j * K₁ * G + c₂ i j * K₂ * G + c₃ i j * K₃ * G :=
    (eNorm_add_le _ _).trans (add_le_add
      ((eNorm_add_le _ _).trans (add_le_add (bound_X i j) (bound_Y i j))) (bound_Z i j))
  rw [rearrange]
  calc
    _ ≤ ∑ i ∈ F, ∑ j ∈ F, (c₁ i j * K₁ * G + c₂ i j * K₂ * G + c₃ i j * K₃ * G) :=
      (eNorm_sum_le _ _).trans (sum_le_sum fun i _ =>
        (eNorm_sum_le _ _).trans (sum_le_sum fun j _ => pointwise i j))
    _ = ((∑ i ∈ F, ∑ j ∈ F, c₁ i j) * K₁ + (∑ i ∈ F, ∑ j ∈ F, c₂ i j) * K₂ +
        (∑ i ∈ F, ∑ j ∈ F, c₃ i j) * K₃) * G := by
      simp only [Finset.sum_add_distrib, Finset.sum_mul, add_mul]

end AnalysisFormalization.A02.FrequencySplit
