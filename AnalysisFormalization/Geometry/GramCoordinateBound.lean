module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

/-! # Coordinate bounds for a norm induced by a Gram matrix -/

set_option autoImplicit false

noncomputable section

open Matrix

namespace AnalysisFormalization.Geometry.GramCoordinateBound

variable {n : Type*} [Fintype n]

def gramEnergy (G : Matrix n n ℝ) (x : n → ℝ) : ℝ := x ⬝ᵥ (G *ᵥ x)

def gramNorm (G : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  Real.sqrt (gramEnergy G x)

theorem gramEnergy_nonneg (G : Matrix n n ℝ) (hG : G.PosSemidef) (x : n → ℝ) :
    0 ≤ gramEnergy G x := by
  simpa only [gramEnergy, star_trivial] using hG.dotProduct_mulVec_nonneg x

theorem gramNorm_nonneg (G : Matrix n n ℝ) (x : n → ℝ) : 0 ≤ gramNorm G x :=
  Real.sqrt_nonneg _

theorem gramNorm_sq (G : Matrix n n ℝ) (hG : G.PosSemidef) (x : n → ℝ) :
    gramNorm G x ^ 2 = gramEnergy G x :=
  Real.sq_sqrt (gramEnergy_nonneg G hG x)

theorem gramNorm_eq_ofMatrix_norm (G : Matrix n n ℝ) (hG : G.PosDef) (x : n → ℝ) :
    gramNorm G x = @Norm.norm (n → ℝ) (G.toNormedAddCommGroup hG).toNorm x := by
  change Real.sqrt (x ⬝ᵥ (G *ᵥ x)) = Real.sqrt ((G *ᵥ x) ⬝ᵥ star x)
  simp only [star_trivial, dotProduct_comm]

variable [DecidableEq n]

theorem inverse_diagonal_nonneg (G : Matrix n n ℝ) (hG : G.PosDef) (i : n) :
    0 ≤ G⁻¹ i i := by
  have energy := hG.inv.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1)
  simpa only [star_trivial, Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]
    using energy

theorem coordinate_sq_le_inverse_diagonal
    (G : Matrix n n ℝ) (hG : G.PosDef) (x : n → ℝ) (i : n) :
    (x i)^2 ≤ G⁻¹ i i * gramEnergy G x := by
  let y : n → ℝ := G⁻¹ *ᵥ Pi.single i 1
  have isUnitDet : IsUnit G.det := isUnit_iff_ne_zero.mpr (ne_of_gt hG.det_pos)
  have representer : G *ᵥ y = Pi.single i 1 := by
    change G *ᵥ (G⁻¹ *ᵥ Pi.single i 1) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G isUnitDet, Matrix.one_mulVec]
  have diagonal : y i = G⁻¹ i i := by
    simp only [y, Matrix.mulVec_single_one, Matrix.col_apply]
  have bound := @real_inner_mul_inner_self_le (n → ℝ)
    (G.toSeminormedAddCommGroup hG.posSemidef) (G.toInnerProductSpace hG.posSemidef) x y
  change ((G *ᵥ y) ⬝ᵥ star x) * ((G *ᵥ y) ⬝ᵥ star x) ≤
    ((G *ᵥ x) ⬝ᵥ star x) * ((G *ᵥ y) ⬝ᵥ star y) at bound
  simp only [representer, star_trivial, single_dotProduct, one_mul, diagonal] at bound
  simpa only [gramEnergy, pow_two, dotProduct_comm, mul_comm] using bound

theorem abs_apply_le_sqrt_inverse_diagonal_mul_gramNorm
    (G : Matrix n n ℝ) (hG : G.PosDef) (x : n → ℝ) (i : n) :
    |x i| ≤ Real.sqrt (G⁻¹ i i) * gramNorm G x :=
  calc
    |x i| = Real.sqrt ((x i)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (G⁻¹ i i * gramEnergy G x) :=
      Real.sqrt_le_sqrt (coordinate_sq_le_inverse_diagonal G hG x i)
    _ = Real.sqrt (G⁻¹ i i) * gramNorm G x :=
      Real.sqrt_mul (inverse_diagonal_nonneg G hG i) _

theorem norm_apply_le_sqrt_inverse_diagonal_mul_gramNorm
    (G : Matrix n n ℝ) (hG : G.PosDef) (x : n → ℝ) (i : n) :
    ‖x i‖ ≤ Real.sqrt (G⁻¹ i i) * gramNorm G x := by
  rw [Real.norm_eq_abs]
  exact abs_apply_le_sqrt_inverse_diagonal_mul_gramNorm G hG x i

end AnalysisFormalization.Geometry.GramCoordinateBound
