module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.PrincipalCoefficientContraction
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit
open MeasureTheory AnalysisFormalization.RicciSymbol
open scoped BigOperators ENNReal

theorem energyProduct_eLpNorm_le (p : ℝ≥0∞) (a u : SchwartzMap E ℂ) :
    eLpNorm (energyProduct a u : E → ℂ) p volume ≤
      eLpNorm (a : E → ℂ) ⊤ volume * eLpNorm (u : E → ℂ) p volume := by
  change eLpNorm ((a : E → ℂ) • (u : E → ℂ)) p volume ≤ _
  exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (φ := (a : E → ℂ)) (f := (u : E → ℂ))
    p a.continuous.aestronglyMeasurable

/-- The coefficient product rule in the actual derivative and Lebesgue norms. -/
theorem coefficientProduct_partial_L3 (a : Index) (C z : SchwartzMap E ℂ) :
    eLpNorm (energyPartial a (energyProduct C z) : E → ℂ) 3 volume ≤
      eLpNorm (C : E → ℂ) ⊤ volume * eLpNorm (energyPartial a z : E → ℂ) 3 volume +
      eLpNorm (energyPartial a C : E → ℂ) ⊤ volume * eLpNorm (z : E → ℂ) 3 volume := by
  let A := energyProduct C (energyPartial a z)
  let B := energyProduct (energyPartial a C) z
  have eq : (energyPartial a (energyProduct C z) : E → ℂ) = (A : E → ℂ) + B := by
    funext x
    simp only [A, B, energyPartial_product, Pi.add_apply, energyProduct_apply]
    exact add_comm _ _
  rw [eq]
  exact (eLpNorm_add_le (f := (A : E → ℂ)) (g := (B : E → ℂ)) (p := 3)
      (by norm_num)).trans (add_le_add (energyProduct_eLpNorm_le 3 C (energyPartial a z))
      (energyProduct_eLpNorm_le 3 (energyPartial a C) z))

/-- The full finite coefficient contraction uses the same field in its value
and derivative terms. The sum is over its original undifferentiated index. -/
theorem principalCoefficientContraction_partial_L3 {J : Type} [Fintype J]
    (C : Index → Index → J → J → J → SchwartzMap E ℂ) (z : J → SchwartzMap E ℂ)
    (p : (Index × J) × (Index × J)) (a : Index) :
    let c (i : J) := C p.1.1 p.2.1 i p.1.2 p.2.2
    eLpNorm (energyPartial a (principalCoefficientContraction C z p) : E → ℂ) 3 volume ≤
      ∑ i, (eLpNorm (c i : E → ℂ) ⊤ volume * eLpNorm (energyPartial a (z i) : E → ℂ) 3 volume +
        eLpNorm (energyPartial a (c i) : E → ℂ) ⊤ volume * eLpNorm (z i : E → ℂ) 3 volume) := by
  intro c
  let W (i : J) := energyPartial a (energyProduct (c i) (z i))
  let eval : SchwartzMap E ℂ →+ (E → ℂ) :=
    {toFun := fun f => f, map_zero' := rfl, map_add' := fun _ _ => rfl}
  have eqS : energyPartial a (principalCoefficientContraction C z p) = ∑ i, W i := by
    let D := LineDeriv.lineDerivOpCLM ℂ (SchwartzMap E ℂ) (EuclideanSpace.single a (1 : ℝ))
    change D (∑ i, energyProduct (c i) (z i)) = ∑ i, D (energyProduct (c i) (z i))
    exact map_sum D _ _
  have eq : (energyPartial a (principalCoefficientContraction C z p) : E → ℂ) =
      ∑ i, (W i : E → ℂ) := by
    rw [eqS]
    exact map_sum eval _ _
  rw [eq]
  refine (eLpNorm_sum_le (f := fun i => (W i : E → ℂ)) (p := 3) (by norm_num)).trans ?_
  exact Finset.sum_le_sum (fun i _ => coefficientProduct_partial_L3 a (c i) (z i))

end AnalysisFormalization.A02.FrequencySplit
