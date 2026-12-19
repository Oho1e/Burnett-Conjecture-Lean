module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Coordinate charts and chordal distance for projective null directions -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Finset Set
open scoped BigOperators

abbrev Index := Fin 4
abbrev Vec := EuclideanSpace ℝ Index
abbrev Form := Index → Index → ℝ

def rowValue (m : Form) (x : Vec) (j : Index) : ℝ := ∑ i, m i j * x i

def pairing (m : Form) (x y : Vec) : ℝ := ∑ j, rowValue m x j * y j

def quadratic (m : Form) (x : Vec) : ℝ := pairing m x x

def Symmetric (m : Form) : Prop := ∀ i j, m i j = m j i

def Nondegenerate (m : Form) : Prop := ∀ x : Vec, (∀ j, rowValue m x j = 0) → x = 0

def unitNull (m : Form) : Set Vec := {x | ‖x‖ = 1 ∧ quadratic m x = 0}

def chartBox (i : Index) : Set Vec := {x | x i = 1 ∧ ∀ j, |x j| ≤ 1}

@[simp] theorem rowValue_smul (m : Form) (t : ℝ) (x : Vec) (j : Index) :
    rowValue m (t • x) j = t * rowValue m x j := by
  simp only [rowValue, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

@[simp] theorem quadratic_smul (m : Form) (t : ℝ) (x : Vec) : quadratic m (t • x) = t ^ 2 * quadratic m x := by
  simp only [quadratic, pairing, rowValue_smul, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pairing_symm {m : Form} (hm : Symmetric m) (x y : Vec) : pairing m x y = pairing m y x := by
  simp only [pairing, rowValue, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hm j i]
  ring

theorem quadratic_sub_eq_rowSum {m : Form} (hm : Symmetric m) (x y : Vec) :
    quadratic m x - quadratic m y = ∑ j, (rowValue m x j + rowValue m y j) * (x j - y j) := by
  have cross := pairing_symm hm x y
  calc
    _ = (pairing m x x - pairing m x y) + (pairing m y x - pairing m y y) := by
      unfold quadratic
      linarith only [cross]
    _ = _ := by
      simp only [pairing, add_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring

theorem norm_le_twice_of_coordinates (x : Vec) (a : ℝ) (ha : 0 ≤ a) (hx : ∀ j, |x j| ≤ a) : ‖x‖ ≤ 2 * a := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two ha)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _ : Index, a ^ 2 := Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hx j) 2
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring

theorem norm_at_least_one_of_chartBox {i : Index} {x : Vec} (hx : x ∈ chartBox i) : 1 ≤ ‖x‖ := by
  simpa only [hx.1, norm_one] using PiLp.norm_apply_le x i

def unitRep (x : Vec) : Vec := ‖x‖⁻¹ • x

theorem unitRep_mem_unitNull {m : Form} {x : Vec} (hx : 0 < ‖x‖) (hQ : quadratic m x = 0) : unitRep x ∈ unitNull m := by
  constructor
  · rw [unitRep, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le), inv_mul_cancel₀ hx.ne']
  · simp only [unitRep, quadratic_smul, hQ, mul_zero]

def projectiveDist (x y : Vec) : ℝ := min ‖x - y‖ ‖x + y‖

theorem projectiveDist_comm (x y : Vec) : projectiveDist x y = projectiveDist y x := by
  rw [projectiveDist, projectiveDist, norm_sub_rev, add_comm]

@[simp] theorem projectiveDist_self (x : Vec) : projectiveDist x x = 0 := by simp [projectiveDist]

theorem projectiveDist_le_dist (x y : Vec) : projectiveDist x y ≤ dist x y := by
  rw [projectiveDist, dist_eq_norm]
  exact min_le_left _ _

private theorem projectiveDist_signed (x y y' : Vec) (sign : y' = y ∨ y' = -y) :
    projectiveDist x y' = projectiveDist x y := by
  rcases sign with rfl | rfl
  · rfl
  · simp only [projectiveDist, sub_neg_eq_add, ← sub_eq_add_neg, min_comm]

private theorem exists_signed_representative (x y : Vec) :
    ∃ y' : Vec, (y' = y ∨ y' = -y) ∧ projectiveDist x y = dist x y' := by
  rcases le_total ‖x - y‖ ‖x + y‖ with direct | reflected
  · exact ⟨y, Or.inl rfl, by rw [projectiveDist, min_eq_left direct, dist_eq_norm]⟩
  · exact ⟨-y, Or.inr rfl, by rw [projectiveDist, min_eq_right reflected, dist_eq_norm, sub_neg_eq_add]⟩

theorem projectiveDist_triangle (x y z : Vec) : projectiveDist x z ≤ projectiveDist x y + projectiveDist y z := by
  obtain ⟨y', sign_y, xy⟩ := exists_signed_representative x y
  obtain ⟨z', sign_z, yz⟩ := exists_signed_representative y' z
  have same_y : projectiveDist y' z = projectiveDist y z := by
    rw [projectiveDist_comm y' z, projectiveDist_signed z y y' sign_y, projectiveDist_comm z y]
  calc
    _ = projectiveDist x z' := (projectiveDist_signed x z z' sign_z).symm
    _ ≤ dist x z' := projectiveDist_le_dist _ _
    _ ≤ dist x y' + dist y' z' := dist_triangle _ _ _
    _ = _ := by rw [← xy, ← yz, same_y]

theorem unitRep_dist_le {x y : Vec} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) : dist (unitRep x) (unitRep y) ≤ 2 * dist x y := by
  have positive_x : 0 < ‖x‖ := zero_lt_one.trans_le hx
  have positive_y : 0 < ‖y‖ := zero_lt_one.trans_le hy
  have reciprocal : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ = ‖x‖⁻¹ * |‖x‖ - ‖y‖| := by
    have factor : (‖x‖⁻¹ - ‖y‖⁻¹) * ‖y‖ = ‖x‖⁻¹ * (‖y‖ - ‖x‖) := by
      rw [sub_mul, mul_sub, inv_mul_cancel₀ positive_y.ne', inv_mul_cancel₀ positive_x.ne']
    calc
      _ = |(‖x‖⁻¹ - ‖y‖⁻¹) * ‖y‖| := by rw [abs_mul, abs_of_nonneg positive_y.le]
      _ = _ := by rw [factor, abs_mul, abs_of_nonneg (inv_nonneg.mpr positive_x.le), abs_sub_comm ‖y‖ ‖x‖]
  rw [dist_eq_norm, dist_eq_norm, unitRep, unitRep,
    show ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y by module]
  calc
    _ ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ := norm_add_le _ _
    _ = ‖x‖⁻¹ * (‖x - y‖ + |‖x‖ - ‖y‖|) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr positive_x.le), Real.norm_eq_abs, reciprocal, mul_add]
    _ ≤ ‖x - y‖ + |‖x‖ - ‖y‖| :=
      mul_le_of_le_one_left (add_nonneg (norm_nonneg _) (abs_nonneg _)) (inv_le_one_of_one_le₀ hx)
    _ ≤ 2 * ‖x - y‖ := by linarith only [abs_norm_sub_norm_le x y]

theorem exists_projective_chart {m : Form} {v : Vec} (hv : v ∈ unitNull m) :
    ∃ i : Index, ∃ x : Vec, x ∈ chartBox i ∧ quadratic m x = 0 ∧ projectiveDist v (unitRep x) = 0 := by
  classical
  obtain ⟨i, _, maximum⟩ := Finset.exists_max_image Finset.univ (fun j : Index => |v j|) Finset.univ_nonempty
  have nonzero : v i ≠ 0 := by
    intro zero
    have all_zero : v = 0 := by
      ext j
      have bound := maximum j (Finset.mem_univ j)
      rw [zero, abs_zero] at bound
      exact abs_nonpos_iff.mp bound
    have unit := hv.1
    rw [all_zero, norm_zero] at unit
    norm_num at unit
  let x := (v i)⁻¹ • v
  have in_chart : x ∈ chartBox i := by
    refine ⟨inv_mul_cancel₀ nonzero, fun j => ?_⟩
    change |(v i)⁻¹ * v j| ≤ 1
    rw [abs_mul, abs_inv]
    exact (mul_le_mul_of_nonneg_left (maximum j (Finset.mem_univ j)) (inv_nonneg.mpr (abs_nonneg _))).trans_eq
      (inv_mul_cancel₀ (abs_ne_zero.mpr nonzero))
  refine ⟨i, x, in_chart, by simp only [x, quadratic_smul, hv.2, mul_zero], ?_⟩
  have norm_x : ‖x‖ = |v i|⁻¹ := by
    dsimp only [x]
    rw [norm_smul, hv.1, mul_one, Real.norm_eq_abs, abs_inv]
  have representative : unitRep x = (|v i| * (v i)⁻¹) • v := by
    rw [unitRep, norm_x, inv_inv]
    exact smul_smul _ _ _
  have sign : unitRep x = v ∨ unitRep x = -v := by
    rcases lt_or_gt_of_ne nonzero with negative | positive
    · right
      rwa [abs_of_neg negative, neg_mul, mul_inv_cancel₀ nonzero, neg_one_smul] at representative
    · left
      rwa [abs_of_pos positive, mul_inv_cancel₀ nonzero, one_smul] at representative
  exact (projectiveDist_signed v v (unitRep x) sign).trans (projectiveDist_self v)

end AnalysisFormalization.Analysis.ProjectiveNullCaps
