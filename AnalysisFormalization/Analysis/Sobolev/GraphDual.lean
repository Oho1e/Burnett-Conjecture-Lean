module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

/-! # Linear functionals on the closure of a linear map's range -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.X02.GraphDual

variable {D A : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]

abbrev Graph (J : D →ₗ[ℝ] A) := ↥(LinearMap.range J).topologicalClosure

def testMap (J : D →ₗ[ℝ] A) : D →ₗ[ℝ] Graph J :=
  J.codRestrict (LinearMap.range J).topologicalClosure
    (fun x => (LinearMap.range J).le_topologicalClosure ⟨x,rfl⟩)

theorem denseRange_testMap (J : D →ₗ[ℝ] A) : DenseRange (testMap J) := by
  have image : Subtype.val '' Set.range (testMap J) = (LinearMap.range J : Set A) := by
    rw [← Set.range_comp]
    rfl
  intro x
  apply closure_subtype.mpr
  rw [image]
  exact x.property

def testRestriction (J : D →ₗ[ℝ] A) : (Graph J →L[ℝ] ℝ) →ₗ[ℝ] (D →ₗ[ℝ] ℝ) where
  toFun F := F.toLinearMap.comp (testMap J)
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

theorem testRestriction_injective (J : D →ₗ[ℝ] A) : Function.Injective (testRestriction J) := by
  intro F G equal_restrictions
  apply DFunLike.coe_injective
  apply Continuous.ext_on (denseRange_testMap J) F.continuous G.continuous
  rintro _ ⟨φ,rfl⟩
  exact DFunLike.congr_fun equal_restrictions φ

def coefficientFunctional (J : D →ₗ[ℝ] A) (c : A) : Graph J →L[ℝ] ℝ :=
  (innerSL ℝ c).comp (LinearMap.range J).topologicalClosure.subtypeL

theorem coefficientFunctional_apply (J : D →ₗ[ℝ] A) (c : A) (φ : D) :
    coefficientFunctional J c (testMap J φ) = inner ℝ c (J φ) := rfl

theorem norm_coefficientFunctional_le (J : D →ₗ[ℝ] A) (c : A) : ‖coefficientFunctional J c‖ ≤ ‖c‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) (fun x => norm_inner_le_norm c (x : A))

def coefficientMap (J : D →ₗ[ℝ] A) : A →L[ℝ] (Graph J →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := coefficientFunctional J
      map_add' c d := by ext x; simp [coefficientFunctional]
      map_smul' a c := by ext x; simp [coefficientFunctional] }
    1 (fun c => by
      change ‖coefficientFunctional J c‖ ≤ 1 * ‖c‖
      rw [one_mul]
      exact norm_coefficientFunctional_le J c)

theorem coefficientFunctional_tendsto_zero {ι : Type*} (J : D →ₗ[ℝ] A)
    {l : Filter ι} {c : ι → A} (hc : Filter.Tendsto c l (nhds 0)) :
    Filter.Tendsto (fun i => coefficientFunctional J (c i)) l (nhds 0) := by
  change Filter.Tendsto (coefficientMap J ∘ c) l (nhds 0)
  have limit := (coefficientMap J).continuous.tendsto (0 : A)
  rw [map_zero] at limit
  exact limit.comp hc

end AnalysisFormalization.X02.GraphDual
