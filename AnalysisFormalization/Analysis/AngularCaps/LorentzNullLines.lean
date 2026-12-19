module

public import AnalysisFormalization.Analysis.AngularCaps.ProjectiveWedgeGeometry
public import AnalysisFormalization.Algebra.TensorFrame
public import AnalysisFormalization.Algebra.MinkowskiNull

@[expose] public section

/-! # Uniqueness of orthogonal null directions in a Lorentz frame -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open AnalysisFormalization.RicciSymbol
open scoped BigOperators

private theorem row_add (m : Form) (x y : Vec) (j : Fin 4) :
    rowValue m (x + y) j = rowValue m x j + rowValue m y j := by
  simp only [rowValue, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

private theorem row_sub (m : Form) (x y : Vec) (j : Fin 4) :
    rowValue m (x - y) j = rowValue m x j - rowValue m y j := by
  simp only [rowValue, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem pairing_add_left (m : Form) (x y z : Vec) : pairing m (x + y) z = pairing m x z + pairing m y z := by
  simp only [pairing, row_add, add_mul, Finset.sum_add_distrib]

theorem pairing_add_right (m : Form) (x y z : Vec) : pairing m x (y + z) = pairing m x y + pairing m x z := by
  simp only [pairing, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

theorem pairing_sub_left (m : Form) (x y z : Vec) : pairing m (x - y) z = pairing m x z - pairing m y z := by
  simp only [pairing, row_sub, sub_mul, Finset.sum_sub_distrib]

theorem pairing_sub_right (m : Form) (x y z : Vec) : pairing m x (y - z) = pairing m x y - pairing m x z := by
  simp only [pairing, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem pairing_smul_left (m : Form) (t : ℝ) (x y : Vec) : pairing m (t • x) y = t * pairing m x y := by
  simp only [pairing, rowValue_smul, Finset.mul_sum, mul_assoc]

theorem pairing_smul_right (m : Form) (t : ℝ) (x y : Vec) : pairing m x (t • y) = t * pairing m x y := by
  simp only [pairing, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pairing_neg_right (m : Form) (x y : Vec) : pairing m x (-y) = -pairing m x y := by
  simpa only [neg_one_smul, neg_one_mul] using pairing_smul_right m (-1) x y

theorem quadratic_neg (m : Form) (x : Vec) : quadratic m (-x) = quadratic m x := by
  simpa using quadratic_smul m (-1) x

theorem quadratic_add {m : Form} (hm : Symmetric m) (x y : Vec) :
    quadratic m (x + y) = quadratic m x + quadratic m y + 2 * pairing m x y := by
  simp only [quadratic, pairing_add_left, pairing_add_right, pairing_symm hm y x]
  ring

theorem quadratic_sub {m : Form} (hm : Symmetric m) (x y : Vec) :
    quadratic m (x - y) = quadratic m x + quadratic m y - 2 * pairing m x y := by
  simp only [quadratic, pairing_sub_left, pairing_sub_right, pairing_symm hm y x]
  ring

theorem pairing_sum_difference {m : Form} (hm : Symmetric m) (x y : Vec) :
    pairing m (x + y) (x - y) = quadratic m x - quadratic m y := by
  simp only [quadratic, pairing_add_left, pairing_sub_right, pairing_symm hm y x]
  ring

def NullLinesUnique (m : Form) : Prop :=
  ∀ x y : Vec, x ≠ 0 → quadratic m x = 0 → quadratic m y = 0 → pairing m x y = 0 → ∃ a : ℝ, y = a • x

theorem lorentzFrame_symm {m : Form} (f : TensorFrame.LorentzFrame m) : Symmetric m := by
  intro i j
  rw [← f.inverseMetric_eq]
  unfold TensorFrame.inverseMetric
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem quadratic_symbol (m : Form) (x : Vec) : quadratic m x = symbolNorm m (fun i => x i) := by
  simp only [quadratic, pairing, rowValue, symbolNorm, Finset.sum_mul]
  exact Finset.sum_comm

private def frameVector {m : Form} (f : TensorFrame.LorentzFrame m) (x : Vec) : Covector :=
  TensorFrame.covector f.components (fun i => x i)

private theorem frameVector_nonzero {m : Form} (f : TensorFrame.LorentzFrame m) {x : Vec} (hx : x ≠ 0) :
    frameVector f x ≠ 0 := by
  apply TensorFrame.covector_ne_zero _ f.isBasis.1
  intro components_zero
  apply hx
  ext i
  exact congrFun components_zero i

private theorem quadratic_in_frame {m : Form} (f : TensorFrame.LorentzFrame m) (x : Vec) :
    quadratic m x = symbolNorm NullScreen.minkowskiInverse (frameVector f x) := by
  conv_lhs => rw [quadratic_symbol, ← f.inverseMetric_eq, TensorFrame.symbolNorm_transform]
  rfl

private theorem subtract_in_frame {m : Form} (f : TensorFrame.LorentzFrame m) (y x : Vec) (a : ℝ) (j : Fin 4) :
    frameVector f (y - a • x) j = frameVector f y j - a * frameVector f x j := by
  simp only [frameVector, TensorFrame.covector, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem lorentzFrame_nullLinesUnique {m : Form} (f : TensorFrame.LorentzFrame m) : NullLinesUnique m := by
  intro x y nonzero null_x null_y orthogonal
  have time_x := MinkowskiNull.temporal_component_ne_zero (frameVector f x)
    (frameVector_nonzero f nonzero) ((quadratic_in_frame f x).symm.trans null_x)
  let a := frameVector f y 0 / frameVector f x 0
  let z := y - a • x
  have null_z : quadratic m z = 0 := by
    simp only [z, quadratic_sub (lorentzFrame_symm f), quadratic_smul, pairing_smul_right,
      pairing_symm (lorentzFrame_symm f) y x, null_x, null_y, orthogonal, mul_zero, zero_add, sub_zero]
  have time_z : frameVector f z 0 = 0 := by
    change frameVector f (y - a • x) 0 = 0
    rw [subtract_in_frame]
    dsimp only [a]
    rw [div_mul_cancel₀ _ time_x, sub_self]
  refine ⟨a, sub_eq_zero.mp ?_⟩
  change z = 0
  by_contra nonzero_z
  exact (MinkowskiNull.temporal_component_ne_zero (frameVector f z)
    (frameVector_nonzero f nonzero_z) ((quadratic_in_frame f z).symm.trans null_z)) time_z

end AnalysisFormalization.Analysis.ProjectiveNullCaps
