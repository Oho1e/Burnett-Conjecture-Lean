module

public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-!
# Positive matrix densities and a system kernel

A positive semidefinite matrix with zero compression by a system has image
in the system kernel.
-/

noncomputable section

namespace AnalysisFormalization.Microlocal.PositiveKernel

open Matrix
open scoped ComplexOrder

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n]

/-- If the compression of a positive density by a system vanishes, the
density annihilates the adjoint system. No invertibility is required. -/
theorem mul_conjTranspose_eq_zero_of_compression_eq_zero
    {M : Matrix n n 𝕜} (hM : M.PosSemidef) (A : Matrix m n 𝕜)
    (h : A * M * Aᴴ = 0) : M * Aᴴ = 0 := by
  have hv (i : m) : M *ᵥ star (A i) = 0 := by
    apply (hM.dotProduct_mulVec_zero_iff (x := star (A i))).mp
    rw [star_star, Matrix.dotProduct_mulVec]
    have hDiag : (A * M * Aᴴ) i i = 0 := congrArg (fun B : Matrix m m 𝕜 => B i i) h
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Pi.star_apply] using hDiag
  ext j i
  exact congrFun (hv i) j

/-- A positive density with zero system compression has its image in the
system kernel, expressed as the exact matrix equation `A * M = 0`. -/
theorem mul_eq_zero_of_compression_eq_zero
    {M : Matrix n n 𝕜} (hM : M.PosSemidef) (A : Matrix m n 𝕜)
    (h : A * M * Aᴴ = 0) : A * M = 0 := by
  have h' := congrArg Matrix.conjTranspose
    (mul_conjTranspose_eq_zero_of_compression_eq_zero hM A h)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hM.isHermitian.eq, Matrix.conjTranspose_zero] using h'

/-- Vector form of the system-kernel inclusion. -/
theorem mulVec_eq_zero_of_compression_eq_zero
    {M : Matrix n n 𝕜} (hM : M.PosSemidef) (A : Matrix m n 𝕜)
    (h : A * M * Aᴴ = 0) (x : n → 𝕜) : A *ᵥ (M *ᵥ x) = 0 := by
  rw [Matrix.mulVec_mulVec, mul_eq_zero_of_compression_eq_zero hM A h,
    Matrix.zero_mulVec]

/-- The actual range of the density's linear map lies in the actual kernel
of the system's linear map. -/
theorem range_le_ker_of_compression_eq_zero
    {M : Matrix n n 𝕜} (hM : M.PosSemidef) (A : Matrix m n 𝕜)
    (h : A * M * Aᴴ = 0) :
    LinearMap.range M.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  rintro y ⟨x, rfl⟩
  change A *ᵥ (M *ᵥ x) = 0
  exact mulVec_eq_zero_of_compression_eq_zero hM A h x

end AnalysisFormalization.Microlocal.PositiveKernel
