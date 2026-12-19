module

public import AnalysisFormalization.Analysis.AngularCaps.UniformNullCharts

@[expose] public section

/-! # Quantitative graphs in affine null charts -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Finset Set
open scoped BigOperators

def freeAxes (i j : Index) : Finset Index := (Finset.univ.erase i).erase j

theorem freeAxes_card {i j : Index} (hji : j ≠ i) : (freeAxes i j).card = 2 := by
  have second_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  rw [freeAxes, Finset.card_erase_of_mem second_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

def transverseSide (a : ℝ) (s : Bool) (t : ℝ) : Prop := if s then a ≤ -t else a ≤ t

def nullSector (m : Form) (i j : Index) (s : Bool) (a : ℝ) : Set Vec :=
  {x | x ∈ chartBox i ∧ quadratic m x = 0 ∧ transverseSide a s (rowValue m x j)}

theorem exists_transverseSide {a t : ℝ} (h : a ≤ |t|) : ∃ s : Bool, transverseSide a s t := by
  by_cases sign : 0 ≤ t
  · exact ⟨false, by simpa [transverseSide, abs_of_nonneg sign] using h⟩
  · exact ⟨true, by simpa [transverseSide, abs_of_nonpos (le_of_not_ge sign)] using h⟩

theorem sum_abs_lower_of_transverseSide {a u v : ℝ} (ha : 0 < a) {s : Bool}
    (hu : transverseSide a s u) (hv : transverseSide a s v) : 2 * a ≤ |u + v| := by
  cases s with
  | false =>
    change a ≤ u at hu
    change a ≤ v at hv
    rw [abs_of_nonneg (add_nonneg (ha.le.trans hu) (ha.le.trans hv))]
    linarith only [hu, hv]
  | true =>
    change a ≤ -u at hu
    change a ≤ -v at hv
    have nonpositive : u + v ≤ 0 := by linarith only [ha, hu, hv]
    rw [abs_of_nonpos nonpositive]
    linarith only [hu, hv]

theorem nullSector_unitRep_dist_le {m : Form} (hm : Symmetric m)
    {i j : Index} (hji : j ≠ i) {s : Bool} {a B ε : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hε : 0 ≤ ε) {x y : Vec}
    (hx : x ∈ nullSector m i j s a) (hy : y ∈ nullSector m i j s a)
    (hBX : ∀ k, |rowValue m x k| ≤ B) (hBY : ∀ k, |rowValue m y k| ≤ B)
    (hclose : ∀ k ∈ freeAxes i j, |x k - y k| ≤ ε) :
    dist (unitRep x) (unitRep y) ≤ (4 * (1 + 2 * B / a)) * ε := by
  let term (k : Index) := (rowValue m x k + rowValue m y k) * (x k - y k)
  have sum_zero : (∑ k, term k) = 0 := by
    rw [← quadratic_sub_eq_rowSum hm x y, hx.2.1, hy.2.1, sub_self]
  have fixed_zero : term i = 0 := by simp only [term, hx.1.1, hy.1.1, sub_self, mul_zero]
  have second_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  have split : (∑ k ∈ freeAxes i j, term k) + term j = 0 := by
    rw [freeAxes, Finset.sum_erase_add _ _ second_mem]
    rw [← Finset.sum_erase_add Finset.univ term (Finset.mem_univ i), fixed_zero, add_zero] at sum_zero
    exact sum_zero
  have transverse_bound : |term j| ≤ ∑ k ∈ freeAxes i j, |term k| := by
    rw [show term j = -(∑ k ∈ freeAxes i j, term k) by linarith only [split], abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have upper : (∑ k ∈ freeAxes i j, |term k|) ≤ 4 * B * ε := calc
    _ ≤ ∑ _k ∈ freeAxes i j, (2 * B) * ε := by
      apply Finset.sum_le_sum
      intro k hk
      have row_bound : |rowValue m x k + rowValue m y k| ≤ 2 * B :=
        (abs_add_le _ _).trans ((add_le_add (hBX k) (hBY k)).trans_eq (two_mul B).symm)
      change |(rowValue m x k + rowValue m y k) * (x k - y k)| ≤ (2 * B) * ε
      rw [abs_mul]
      exact mul_le_mul row_bound (hclose k hk) (abs_nonneg _) (mul_nonneg zero_le_two hB)
    _ = _ := by simp only [Finset.sum_const, freeAxes_card hji, nsmul_eq_mul, Nat.cast_ofNat]; ring
  have lower : 2 * a * |x j - y j| ≤ |term j| := by
    change 2 * a * |x j - y j| ≤ |(rowValue m x j + rowValue m y j) * (x j - y j)|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (sum_abs_lower_of_transverseSide ha hx.2.2 hy.2.2) (abs_nonneg _)
  have transverse_coord : |x j - y j| ≤ (2 * B / a) * ε := by
    have scale_positive : 0 < 2 * a := by positivity
    have comparison : |x j - y j| ≤ 4 * B * ε / (2 * a) :=
      (le_div_iff₀ scale_positive).mpr (by simpa only [mul_comm |x j - y j|] using lower.trans (transverse_bound.trans upper))
    exact comparison.trans_eq (by field_simp [ha.ne']; ring)
  have factor_nonnegative : 0 ≤ 2 * B / a := by positivity
  have coordinates (k : Index) : |(x - y) k| ≤ (1 + 2 * B / a) * ε := by
    change |x k - y k| ≤ _
    by_cases fixed : k = i
    · rw [fixed, hx.1.1, hy.1.1, sub_self, abs_zero]
      positivity
    by_cases transverse : k = j
    · rw [transverse]
      exact transverse_coord.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hε)
    have free : k ∈ freeAxes i j := Finset.mem_erase.mpr ⟨transverse, Finset.mem_erase.mpr ⟨fixed, Finset.mem_univ _⟩⟩
    have enlarged : 1 * ε ≤ (1 + 2 * B / a) * ε :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right factor_nonnegative) hε
    exact (hclose k free).trans (by simpa only [one_mul] using enlarged)
  have chart_dist : dist x y ≤ 2 * ((1 + 2 * B / a) * ε) := by
    rw [dist_eq_norm]
    exact norm_le_twice_of_coordinates (x - y) _ (by positivity) coordinates
  calc
    _ ≤ 2 * dist x y := unitRep_dist_le (norm_at_least_one_of_chartBox hx.1) (norm_at_least_one_of_chartBox hy.1)
    _ ≤ 2 * (2 * ((1 + 2 * B / a) * ε)) := mul_le_mul_of_nonneg_left chart_dist zero_le_two
    _ = _ := by ring

end AnalysisFormalization.Analysis.ProjectiveNullCaps
