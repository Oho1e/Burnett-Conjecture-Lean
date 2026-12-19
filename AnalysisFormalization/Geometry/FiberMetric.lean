module

public import AnalysisFormalization.Algebra.TensorFrame
public import Mathlib.LinearAlgebra.BilinearForm.Properties

@[expose] public section

/-! # Coordinates and index raising for a bilinear form

The inverse of the lowering equivalence sends coordinate covectors to the
metric-dual basis. Its linearity gives the coordinate formula for raising a
covector and identifies the quadratic symbol with evaluation after raising.
-/

noncomputable section

namespace AnalysisFormalization.Geometry.FiberMetric

open scoped BigOperators
open Module
open AnalysisFormalization.RicciSymbol

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The matrix entries of the form in the chosen basis. -/
def covariant (g : LinearMap.BilinForm ℝ V) (b : Basis Index ℝ V) : Tensor2 :=
  fun i j => g (b i) (b j)

/-- Evaluation of a covector on the basis vectors. -/
def covector (b : Basis Index ℝ V) (ξ : Module.Dual ℝ V) : Covector :=
  fun i => ξ (b i)

/-- Coordinates of a vector in the chosen basis. -/
def vector (b : Basis Index ℝ V) (v : V) : Index → ℝ :=
  b.equivFun v

/-- The form evaluated on the metric-dual basis. -/
def contravariant (g : LinearMap.BilinForm ℝ V) (hg : g.Nondegenerate)
    (b : Basis Index ℝ V) : Tensor2 :=
  fun i j => g (g.dualBasis hg b i) (g.dualBasis hg b j)

/-- The inverse of lowering by a nondegenerate form. -/
def sharp (g : LinearMap.BilinForm ℝ V) (hg : g.Nondegenerate)
    (b : Basis Index ℝ V) : Module.Dual ℝ V ≃ₗ[ℝ] V :=
  letI := b.finiteDimensional_of_finite
  (g.toDual hg).symm

@[simp] theorem sharp_lower (g : LinearMap.BilinForm ℝ V) (hg : g.Nondegenerate)
    (b : Basis Index ℝ V) (ξ : Module.Dual ℝ V) (v : V) :
    g (sharp g hg b ξ) v = ξ v := by
  let _ := b.finiteDimensional_of_finite
  change g.toDual hg ((g.toDual hg).symm ξ) v = ξ v
  rw [LinearEquiv.apply_symm_apply]

private theorem sharp_on_dualBasis (g : LinearMap.BilinForm ℝ V) (hg : g.Nondegenerate)
    (b : Basis Index ℝ V) (i : Index) :
    sharp g hg b (b.dualBasis i) = g.dualBasis hg b i := by
  let _ := b.finiteDimensional_of_finite
  change (g.toDual hg).symm (b.dualBasis i) = (b.dualBasis.map (g.toDual hg).symm) i
  rw [Basis.map_apply]

theorem covector_eval (b : Basis Index ℝ V) (ξ : Module.Dual ℝ V) (v : V) :
    ξ v = ∑ i, vector b v i * covector b ξ i := by
  calc
    ξ v = ξ (∑ i, b.repr v i • b i) := congrArg ξ (b.sum_repr v).symm
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul, vector, covector, Basis.equivFun_apply]

theorem dualBasis_pairing (g : LinearMap.BilinForm ℝ V) (hg : g.Nondegenerate)
    (b : Basis Index ℝ V) (i : Index) (v : V) :
    g (g.dualBasis hg b i) v = vector b v i := by
  rw [← sharp_on_dualBasis g hg b i, sharp_lower]
  simp only [Basis.dualBasis_apply, vector, Basis.equivFun_apply]

theorem contravariant_eq_coordinate (g : LinearMap.BilinForm ℝ V)
    (hg : g.Nondegenerate) (b : Basis Index ℝ V) (i j : Index) :
    contravariant g hg b i j = vector b (g.dualBasis hg b j) i := by
  exact dualBasis_pairing g hg b i (g.dualBasis hg b j)

theorem covariant_symmetric (g : LinearMap.BilinForm ℝ V)
    (hs : g.IsSymm) (b : Basis Index ℝ V) : IsSymmetricTensor (covariant g b) := by
  intro i j
  exact hs.eq (b i) (b j)

theorem contravariant_symmetric (g : LinearMap.BilinForm ℝ V)
    (hg : g.Nondegenerate) (hs : g.IsSymm) (b : Basis Index ℝ V) :
    IsSymmetricTensor (contravariant g hg b) := by
  intro i j
  exact hs.eq (g.dualBasis hg b i) (g.dualBasis hg b j)

theorem covariant_mul_contravariant (g : LinearMap.BilinForm ℝ V)
    (hg : g.Nondegenerate) (hs : g.IsSymm) (b : Basis Index ℝ V) (i k : Index) :
    (∑ j, covariant g b i j * contravariant g hg b j k) =
      if i = k then 1 else 0 := by
  calc
    (∑ j, covariant g b i j * contravariant g hg b j k) =
        g (b i) (g.dualBasis hg b k) := by
      rw [covector_eval b (g (b i)) (g.dualBasis hg b k)]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [contravariant_eq_coordinate]
      exact mul_comm _ _
    _ = vector b (b i) k :=
      (hs.eq (b i) (g.dualBasis hg b k)).trans (dualBasis_pairing g hg b k (b i))
    _ = _ := by
      simp [vector]

theorem contravariant_mul_covariant (g : LinearMap.BilinForm ℝ V)
    (hg : g.Nondegenerate) (hs : g.IsSymm) (b : Basis Index ℝ V) (i k : Index) :
    (∑ j, contravariant g hg b i j * covariant g b j k) =
      if i = k then 1 else 0 := by
  calc
    _ = ∑ j, covariant g b k j * contravariant g hg b j i := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [covariant_symmetric g hs b j k, contravariant_symmetric g hg hs b i j, mul_comm]
    _ = _ := by
      simpa only [eq_comm] using covariant_mul_contravariant g hg hs b k i

theorem raiseCovector_eq_sharp (g : LinearMap.BilinForm ℝ V)
    (hg : g.Nondegenerate) (b : Basis Index ℝ V) (ξ : Module.Dual ℝ V) :
    raiseCovector (contravariant g hg b) (covector b ξ) = vector b (sharp g hg b ξ) := by
  funext i
  let coordinateAfterRaising : Module.Dual ℝ V →ₗ[ℝ] ℝ :=
    (b.coord i).comp (sharp g hg b).toLinearMap
  have expand :
      coordinateAfterRaising ξ =
        ∑ j, covector b ξ j * coordinateAfterRaising (b.dualBasis j) := by
    calc
      coordinateAfterRaising ξ =
          coordinateAfterRaising (∑ j, b.dualBasis.repr ξ j • b.dualBasis j) :=
        congrArg coordinateAfterRaising (b.dualBasis.sum_repr ξ).symm
      _ = _ := by
        simp only [map_sum, map_smul, smul_eq_mul, Basis.dualBasis_repr, covector]
  have entry (j : Index) :
      coordinateAfterRaising (b.dualBasis j) = contravariant g hg b i j := by
    change b.coord i (sharp g hg b (b.dualBasis j)) = contravariant g hg b i j
    rw [sharp_on_dualBasis, contravariant_eq_coordinate]
    simp only [Basis.coord_apply, vector, Basis.equivFun_apply]
  calc
    _ = ∑ j, covector b ξ j * coordinateAfterRaising (b.dualBasis j) := by
      simp only [raiseCovector, entry, mul_comm]
    _ = coordinateAfterRaising ξ := expand.symm
    _ = _ := by
      change b.coord i (sharp g hg b ξ) = vector b (sharp g hg b ξ) i
      simp only [Basis.coord_apply, vector, Basis.equivFun_apply]

theorem symbolNorm_eq_eval_sharp (g : LinearMap.BilinForm ℝ V)
    (hg : g.Nondegenerate) (b : Basis Index ℝ V) (ξ : Module.Dual ℝ V) :
    symbolNorm (contravariant g hg b) (covector b ξ) = ξ (sharp g hg b ξ) := by
  calc
    _ = ∑ i, raiseCovector (contravariant g hg b) (covector b ξ) i * covector b ξ i := by
      simp only [symbolNorm, raiseCovector, Finset.sum_mul, mul_right_comm]
    _ = _ := by
      rw [raiseCovector_eq_sharp]
      exact (covector_eval b ξ (sharp g hg b ξ)).symm

end AnalysisFormalization.Geometry.FiberMetric
