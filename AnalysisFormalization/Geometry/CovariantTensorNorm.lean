module

public import AnalysisFormalization.Geometry.GramCoordinateBound
public import AnalysisFormalization.Geometry.ConnectionDifference
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec

@[expose] public section

/-! # Gram norms and coordinate control for covariant tensors -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Geometry.CovariantTensorNorm

open Matrix
open scoped BigOperators Kronecker
open AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry.ConnectionDifference
open AnalysisFormalization.Geometry.GramCoordinateBound

theorem isUnit_kronecker_real {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix n n ℝ)
    (hA : IsUnit A) (hB : IsUnit B) : IsUnit (A ⊗ₖ B) := by
  refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
  rw [Matrix.det_kronecker]
  exact (((Matrix.isUnit_iff_isUnit_det _).mp hA).pow _).mul
    (((Matrix.isUnit_iff_isUnit_det _).mp hB).pow _)

theorem posDef_kronecker {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix n n ℝ)
    (hA : A.PosDef) (hB : B.PosDef) : (A ⊗ₖ B).PosDef :=
  hA.kronecker hB

def flatten2 (T : Tensor2) : Index × Index → ℝ := fun ij => T ij.1 ij.2

def flatten3 (T : FirstJet) : (Index × Index) × Index → ℝ :=
  fun ijk => T ijk.1.1 ijk.1.2 ijk.2

theorem flatten2_eq_vec_transpose (T : Tensor2) : flatten2 T = Matrix.vec Tᵀ := rfl

theorem flatten3_eq_vec_transpose (T : FirstJet) :
    flatten3 T = Matrix.vec (fun ij k => T ij.1 ij.2 k)ᵀ := rfl

def gram2 (R : Matrix Index Index ℝ) : Matrix (Index × Index) (Index × Index) ℝ :=
  (@Inv.inv (Matrix Index Index ℝ) Matrix.inv R) ⊗ₖ
    (@Inv.inv (Matrix Index Index ℝ) Matrix.inv R)

def gram3 (R : Matrix Index Index ℝ) :
    Matrix ((Index × Index) × Index) ((Index × Index) × Index) ℝ :=
  gram2 R ⊗ₖ (@Inv.inv (Matrix Index Index ℝ) Matrix.inv R)

theorem gram2_posDef (R : Matrix Index Index ℝ) (hR : R.PosDef) : (gram2 R).PosDef :=
  posDef_kronecker _ _ hR.inv hR.inv

theorem gram3_posDef (R : Matrix Index Index ℝ) (hR : R.PosDef) : (gram3 R).PosDef :=
  posDef_kronecker _ _ (gram2_posDef R hR) hR.inv

theorem gram2_inverse (R : Matrix Index Index ℝ) (hR : R.PosDef) :
    (gram2 R)⁻¹ = R ⊗ₖ R := by
  have invertible := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  rw [gram2, Matrix.inv_kronecker, Matrix.nonsing_inv_nonsing_inv R invertible]

theorem gram3_inverse (R : Matrix Index Index ℝ) (hR : R.PosDef) :
    (gram3 R)⁻¹ = (R ⊗ₖ R) ⊗ₖ R := by
  have invertible := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  rw [gram3, Matrix.inv_kronecker, gram2_inverse R hR, Matrix.nonsing_inv_nonsing_inv R invertible]

def energy2 (R : Matrix Index Index ℝ) (T : Tensor2) : ℝ :=
  let S := @Inv.inv (Matrix Index Index ℝ) Matrix.inv R
  ∑ i, ∑ j, ∑ a, ∑ b, S i a * S j b * T i j * T a b

def energy3 (R : Matrix Index Index ℝ) (T : FirstJet) : ℝ :=
  let S := @Inv.inv (Matrix Index Index ℝ) Matrix.inv R
  ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c,
    S i a * S j b * S k c * T i j k * T a b c

def norm2 (R : Matrix Index Index ℝ) (T : Tensor2) : ℝ := Real.sqrt (energy2 R T)

def norm3 (R : Matrix Index Index ℝ) (T : FirstJet) : ℝ := Real.sqrt (energy3 R T)

theorem energy2_eq_gramEnergy (R : Matrix Index Index ℝ) (T : Tensor2) :
    energy2 R T = gramEnergy (gram2 R) (flatten2 T) := by
  simp only [energy2, gramEnergy, flatten2, gram2, Matrix.mulVec, dotProduct,
    Matrix.kronecker_apply, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem energy3_eq_gramEnergy (R : Matrix Index Index ℝ) (T : FirstJet) :
    energy3 R T = gramEnergy (gram3 R) (flatten3 T) := by
  simp only [energy3, gramEnergy, flatten3, gram3, gram2, Matrix.mulVec, dotProduct,
    Matrix.kronecker_apply, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

theorem energy2_nonneg (R : Matrix Index Index ℝ) (hR : R.PosDef) (T : Tensor2) :
    0 ≤ energy2 R T := by
  rw [energy2_eq_gramEnergy]
  exact gramEnergy_nonneg _ (gram2_posDef R hR).posSemidef _

theorem energy3_nonneg (R : Matrix Index Index ℝ) (hR : R.PosDef) (T : FirstJet) :
    0 ≤ energy3 R T := by
  rw [energy3_eq_gramEnergy]
  exact gramEnergy_nonneg _ (gram3_posDef R hR).posSemidef _

theorem norm2_eq_gramNorm (R : Matrix Index Index ℝ) (T : Tensor2) :
    norm2 R T = gramNorm (gram2 R) (flatten2 T) :=
  congrArg Real.sqrt (energy2_eq_gramEnergy R T)

theorem norm3_eq_gramNorm (R : Matrix Index Index ℝ) (T : FirstJet) :
    norm3 R T = gramNorm (gram3 R) (flatten3 T) :=
  congrArg Real.sqrt (energy3_eq_gramEnergy R T)

theorem norm2_eq_ofMatrix_norm (R : Matrix Index Index ℝ) (hR : R.PosDef) (T : Tensor2) :
    norm2 R T = @Norm.norm ((Index × Index) → ℝ)
      ((gram2 R).toNormedAddCommGroup (gram2_posDef R hR)).toNorm (flatten2 T) :=
  (norm2_eq_gramNorm R T).trans (gramNorm_eq_ofMatrix_norm _ (gram2_posDef R hR) _)

theorem norm3_eq_ofMatrix_norm (R : Matrix Index Index ℝ) (hR : R.PosDef) (T : FirstJet) :
    norm3 R T = @Norm.norm (((Index × Index) × Index) → ℝ)
      ((gram3 R).toNormedAddCommGroup (gram3_posDef R hR)).toNorm (flatten3 T) :=
  (norm3_eq_gramNorm R T).trans (gramNorm_eq_ofMatrix_norm _ (gram3_posDef R hR) _)

theorem abs_entry_le_norm2 (R : Matrix Index Index ℝ) (hR : R.PosDef)
    (T : Tensor2) (i j : Index) : |T i j| ≤ Real.sqrt (R i i * R j j) * norm2 R T := by
  rw [norm2_eq_gramNorm]
  have bound := abs_apply_le_sqrt_inverse_diagonal_mul_gramNorm
    (gram2 R) (gram2_posDef R hR) (flatten2 T) (i,j)
  simpa only [gram2_inverse R hR, Matrix.kronecker_apply, flatten2] using bound

theorem abs_entry_le_norm3 (R : Matrix Index Index ℝ) (hR : R.PosDef)
    (T : FirstJet) (i j k : Index) :
    |T i j k| ≤ Real.sqrt (R i i * R j j * R k k) * norm3 R T := by
  rw [norm3_eq_gramNorm]
  have bound := abs_apply_le_sqrt_inverse_diagonal_mul_gramNorm
    (gram3 R) (gram3_posDef R hR) (flatten3 T) ((i,j),k)
  simpa only [gram3_inverse R hR, Matrix.kronecker_apply, flatten3] using bound

theorem diagonal_nonneg (R : Matrix Index Index ℝ) (hR : R.PosDef) (i : Index) : 0 ≤ R i i := by
  simpa only [star_trivial, Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]
    using hR.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1)

theorem coordinate_sup_le_norm2 (R : Matrix Index Index ℝ) (hR : R.PosDef)
    (T : Tensor2) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i, R i i ≤ M) :
    ‖T‖ ≤ Real.sqrt (M ^ 2) * norm2 R T := by
  have nonnegative : 0 ≤ Real.sqrt (M ^ 2) * norm2 R T :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine (pi_norm_le_iff_of_nonneg nonnegative).mpr fun i =>
    (pi_norm_le_iff_of_nonneg nonnegative).mpr fun j => ?_
  have product : R i i * R j j ≤ M ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (hd i) (hd j) (diagonal_nonneg R hR j) hM
  rw [Real.norm_eq_abs]
  exact (abs_entry_le_norm2 R hR T i j).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt product) (Real.sqrt_nonneg _))

theorem coordinate_sup_le_norm3 (R : Matrix Index Index ℝ) (hR : R.PosDef)
    (T : FirstJet) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i, R i i ≤ M) :
    ‖T‖ ≤ Real.sqrt (M ^ 3) * norm3 R T := by
  have nonnegative : 0 ≤ Real.sqrt (M ^ 3) * norm3 R T :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine (pi_norm_le_iff_of_nonneg nonnegative).mpr fun i =>
    (pi_norm_le_iff_of_nonneg nonnegative).mpr fun j =>
    (pi_norm_le_iff_of_nonneg nonnegative).mpr fun k => ?_
  have pairBound := mul_le_mul (hd i) (hd j) (diagonal_nonneg R hR j) hM
  have product : R i i * R j j * R k k ≤ M ^ 3 := by
    rw [pow_succ, pow_two]
    exact mul_le_mul pairBound (hd k) (diagonal_nonneg R hR k) (mul_nonneg hM hM)
  rw [Real.norm_eq_abs]
  exact (abs_entry_le_norm3 R hR T i j k).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt product) (Real.sqrt_nonneg _))

private theorem exists_pos_diagonal_bound {X : Type*} [TopologicalSpace X]
    (R : X → Matrix Index Index ℝ) (K : Set X) (hK : IsCompact K)
    (hc : ∀ i, ContinuousOn (fun x => R x i i) K) :
    ∃ M > 0, ∀ x ∈ K, ∀ i, R x i i ≤ M := by
  have continuousDiagonal : ContinuousOn (fun x i => R x i i) K := continuousOn_pi.mpr hc
  obtain ⟨M, positive, bound⟩ := (hK.image_of_continuousOn continuousDiagonal).isBounded.exists_pos_norm_le
  refine ⟨M, positive, fun x hx i => ?_⟩
  calc
    R x i i ≤ |R x i i| := le_abs_self _
    _ = ‖R x i i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fun i => R x i i‖ := norm_le_pi_norm (fun j => R x j j) i
    _ ≤ M := bound _ (Set.mem_image_of_mem _ hx)

theorem exists_uniform_norm3_control {X : Type*} [TopologicalSpace X]
    (R : X → Matrix Index Index ℝ) (K : Set X) (hK : IsCompact K)
    (hc : ∀ i, ContinuousOn (fun x => R x i i) K)
    (hR : ∀ x ∈ K, (R x).PosDef) :
    ∃ C > 0, ∀ x ∈ K, ∀ T : FirstJet, ‖T‖ ≤ C * norm3 (R x) T := by
  obtain ⟨M, positive, bound⟩ := exists_pos_diagonal_bound R K hK hc
  exact ⟨Real.sqrt (M ^ 3), Real.sqrt_pos.mpr (pow_pos positive _),
    fun x hx T => coordinate_sup_le_norm3 (R x) (hR x hx) T positive.le (bound x hx)⟩

theorem exists_uniform_norm2_control {X : Type*} [TopologicalSpace X]
    (R : X → Matrix Index Index ℝ) (K : Set X) (hK : IsCompact K)
    (hc : ∀ i, ContinuousOn (fun x => R x i i) K)
    (hR : ∀ x ∈ K, (R x).PosDef) :
    ∃ C > 0, ∀ x ∈ K, ∀ T : Tensor2, ‖T‖ ≤ C * norm2 (R x) T := by
  obtain ⟨M, positive, bound⟩ := exists_pos_diagonal_bound R K hK hc
  exact ⟨Real.sqrt (M ^ 2), Real.sqrt_pos.mpr (pow_pos positive _),
    fun x hx T => coordinate_sup_le_norm2 (R x) (hR x hx) T positive.le (bound x hx)⟩

end AnalysisFormalization.Geometry.CovariantTensorNorm
