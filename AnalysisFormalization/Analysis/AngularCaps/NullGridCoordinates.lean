module

public import AnalysisFormalization.Analysis.AngularCaps.NullChartGraph
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! # Finite grid labels for projective null sectors -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Finset Set
open scoped BigOperators

def gridCoordinate (N : ℕ) (t : ℝ) (ht : |t| ≤ 1) : Fin (2 * N + 1) :=
  ⟨Nat.floor ((N : ℝ) * (t + 1)), by
    have upper : t + 1 ≤ 2 := by linarith only [(abs_le.mp ht).2]
    apply Nat.lt_succ_of_le (Nat.floor_le_of_le ?_)
    push_cast
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg N)⟩

theorem gridCoordinate_abs_sub_le {N : ℕ} (hN : 0 < N) {t u : ℝ}
    (ht : |t| ≤ 1) (hu : |u| ≤ 1) (hEq : gridCoordinate N t ht = gridCoordinate N u hu) :
    |t - u| ≤ (N : ℝ)⁻¹ := by
  have positive : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have sameBin : Nat.floor ((N : ℝ) * (t + 1)) = Nat.floor ((N : ℝ) * (u + 1)) :=
    congrArg Fin.val hEq
  have tNonneg : 0 ≤ t + 1 := by linarith only [(abs_le.mp ht).1]
  have uNonneg : 0 ≤ u + 1 := by linarith only [(abs_le.mp hu).1]
  have tLower := Nat.floor_le (mul_nonneg positive.le tNonneg)
  have uLower := Nat.floor_le (mul_nonneg positive.le uNonneg)
  have tUpper := Nat.lt_floor_add_one ((N : ℝ) * (t + 1))
  have uUpper := Nat.lt_floor_add_one ((N : ℝ) * (u + 1))
  rw [sameBin] at tLower tUpper
  have width : |(N : ℝ) * (t - u)| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith only [tLower, uUpper], by linarith only [uLower, tUpper]⟩
  rw [abs_mul, abs_of_pos positive, mul_comm] at width
  rw [← one_div]
  exact (le_div_iff₀ positive).mpr width

abbrev AxisChoice := {p : Index × Index // p.2 ≠ p.1}

abbrev GridLabel (N : ℕ) :=
  Σ p : AxisChoice, Bool × (↥(freeAxes p.1.1 p.1.2) → Fin (2 * N + 1))

theorem gridLabel_card_le (N : ℕ) : Fintype.card (GridLabel N) ≤ 32 * (2 * N + 1)^2 := by
  classical
  have axisCount : Fintype.card AxisChoice ≤ 16 := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_subtype_le (fun p : Index × Index => p.2 ≠ p.1)
  have blockCount (p : AxisChoice) :
      Fintype.card (Bool × (↥(freeAxes p.1.1 p.1.2) → Fin (2 * N + 1))) = 2 * (2 * N + 1)^2 := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_coe, freeAxes_card p.2,
      Fintype.card_fin]
  rw [Fintype.card_sigma]
  simp only [blockCount, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (Nat.mul_le_mul_right (2 * (2 * N + 1)^2) axisCount).trans_eq (by ring)

def inNullGridCell (m : Form) (a : ℝ) {N : ℕ} (l : GridLabel N) (x : Vec) : Prop :=
  ∃ hx : x ∈ nullSector m l.1.1.1 l.1.1.2 l.2.1 a,
    ∀ k : ↥(freeAxes l.1.1.1 l.1.1.2), gridCoordinate N (x k.val) (hx.1.2 k.val) = l.2.2 k

theorem exists_gridLabel_of_sector {m : Form} {a : ℝ} (N : ℕ)
    {p : AxisChoice} {s : Bool} {x : Vec} (hx : x ∈ nullSector m p.1.1 p.1.2 s a) :
    ∃ l : GridLabel N, inNullGridCell m a l x := by
  let label : GridLabel N := ⟨p, s, fun k => gridCoordinate N (x k.val) (hx.1.2 k.val)⟩
  exact ⟨label, hx, fun _ => rfl⟩

theorem inNullGridCell_rep_dist_le {m : Form} (hm : Symmetric m)
    {N : ℕ} (hN : 0 < N) {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hUpper : ∀ x : Vec, ‖x‖ ≤ 2 → ∀ k, |rowValue m x k| ≤ B)
    {l : GridLabel N} {x y : Vec} (hx : inNullGridCell m a l x) (hy : inNullGridCell m a l y) :
    dist (unitRep x) (unitRep y) ≤ (4 * (1 + 2 * B / a)) * (N : ℝ)⁻¹ := by
  obtain ⟨xSector, xBin⟩ := hx
  obtain ⟨ySector, yBin⟩ := hy
  have normBound (z : Vec) (hz : ∀ k, |z k| ≤ 1) : ‖z‖ ≤ 2 := by
    simpa only [mul_one] using norm_le_twice_of_coordinates z 1 zero_le_one hz
  refine nullSector_unitRep_dist_le hm l.1.2 ha hB (inv_nonneg.mpr (Nat.cast_nonneg _)) xSector ySector
    (hUpper x (normBound x xSector.1.2)) (hUpper y (normBound y ySector.1.2)) ?_
  intro k hk
  exact gridCoordinate_abs_sub_le hN (xSector.1.2 k) (ySector.1.2 k)
    ((xBin ⟨k, hk⟩).trans (yBin ⟨k, hk⟩).symm)

end AnalysisFormalization.Analysis.ProjectiveNullCaps
