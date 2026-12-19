module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.GeneralLowerCubicAction

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A03

open MeasureTheory AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open scoped BigOperators ENNReal

open LowerCubicEstimates (lowerValueTest lowerDerivativeTest lower_value_test_bound lower_derivative_test_bound coeffLInf)

/-- A finite sum of order-zero and order-one coefficient seminorms. Only the
direction of the differentiated slot is needed on the one-derivative terms. -/
def lowerCubicCoefficientSeminorm {J : Type} [Fintype J]
    (C₀ : J × J × J → SchwartzMap E ℂ) (C₁ : Index × J × J × J → SchwartzMap E ℂ) : ℝ≥0∞ :=
  3 * (∑ i, eLpNorm (C₀ i : E → ℂ) ⊤ volume) +
    5 * ((∑ i, eLpNorm (C₁ i : E → ℂ) ⊤ volume) +
      ∑ i, eLpNorm (energyPartial i.1 (C₁ i) : E → ℂ) ⊤ volume)

theorem lowerCubicCoefficientSeminorm_lt_top {J : Type} [Fintype J]
    (C₀ : J × J × J → SchwartzMap E ℂ) (C₁ : Index × J × J × J → SchwartzMap E ℂ) :
    lowerCubicCoefficientSeminorm C₀ C₁ < ⊤ := by
  have finite (c : SchwartzMap E ℂ) : eLpNorm (c : E → ℂ) ⊤ volume < ⊤ := (c.memLp ⊤ volume).eLpNorm_lt_top
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num)
    (ENNReal.sum_lt_top.mpr fun i _ => finite (C₀ i)), ENNReal.mul_lt_top (by norm_num)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr (fun i _ => finite (C₁ i)),
      ENNReal.sum_lt_top.mpr (fun i _ => finite (energyPartial i.1 (C₁ i)))⟩)⟩

/-- Hölder and integration by parts at a prescribed coefficient budget. -/
theorem general_lower_cubic_variation_bound_of_budget {J : Type} [Fintype J]
    (D : ℝ≥0∞) (C₀ : J × J × J → SchwartzMap E ℂ) (C₁ : Index × J × J × J → SchwartzMap E ℂ)
    (budget : lowerCubicCoefficientSeminorm C₀ C₁ ≤ D) :
    ∀ (z w : J → SchwartzMap E ℂ) (X Y Z : ℝ≥0∞),
      (∀ i, eLpNorm (z i : E → ℂ) (ENNReal.ofReal 3) volume ≤ Y) →
      (∀ a i, eLpNorm (energyPartial a (z i) : E → ℂ) (ENNReal.ofReal 3) volume ≤ X) →
      (∀ i, eLpNorm (w i : E → ℂ) (ENNReal.ofReal 3) volume ≤ Z) →
      ‖realLowerCubicVariation C₀ C₁ z w‖ₑ ≤ D * (Y ^ 2 + Y * X) * Z := by
  classical
  let I := J × J × J
  let K := Index × J × J × J
  let U := ∑ i : I, coeffLInf (C₀ i)
  let V := ∑ i : K, coeffLInf (C₁ i)
  let W := ∑ i : K, coeffLInf (energyPartial i.1 (C₁ i))
  intro z w X Y Z hVal hDer hTest
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left budget _) Z)
  change _ ≤ (3 * U + 5 * (V + W)) * (Y ^ 2 + Y * X) * Z
  let f (i : I) := lowerValueTest (C₀ i) (z i.1) (z i.2.1) (z i.2.2) (w i.1) (w i.2.1) (w i.2.2)
  let g (i : K) := lowerDerivativeTest i.1 (C₁ i) (z i.2.1) (z i.2.2.1) (z i.2.2.2)
    (w i.2.1) (w i.2.2.1) (w i.2.2.2)
  have fBound (i : I) : ‖f i‖ₑ ≤ coeffLInf (C₀ i) * (3 * Y ^ 2 * Z) := by
    exact (lower_value_test_bound _ _ _ _ _ _ _ le_rfl (hVal _) (hVal _) (hVal _) (hTest _) (hTest _) (hTest _)).trans_eq (by ring)
  have gBound (i : K) : ‖g i‖ₑ ≤ (coeffLInf (C₁ i) + coeffLInf (energyPartial i.1 (C₁ i))) *
      ((4 * Y * X + Y ^ 2) * Z) := by
    exact (lower_derivative_test_bound _ _ _ _ _ _ _ _ (le_self_add) (le_add_self)
      (hVal _) (hVal _) (hDer _ _) (hDer _ _) (hDer _ _) (hTest _) (hTest _) (hTest _)).trans_eq (by ring)
  have fSum : ‖∑ i, f i‖ₑ ≤ U * (3 * Y ^ 2 * Z) := by
    refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => fBound i).trans_eq ?_)
    rw [← Finset.sum_mul]
  have gSum : ‖∑ i, g i‖ₑ ≤ (V + W) * ((4 * Y * X + Y ^ 2) * Z) := by
    refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => gBound i).trans_eq ?_)
    rw [← Finset.sum_mul, Finset.sum_add_distrib]
  have re : ‖((∑ i, f i) + ∑ i, g i).re‖ₑ ≤ ‖(∑ i, f i) + ∑ i, g i‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)
  change ‖((∑ i, f i) + ∑ i, g i).re‖ₑ ≤ _
  refine (re.trans ((eNorm_add_le _ _).trans (add_le_add fSum gSum))).trans ?_
  have hf : 3 * Y ^ 2 * Z ≤ 3 * (Y ^ 2 + Y * X) * Z := by gcongr; exact le_self_add
  have hg : (4 * Y * X + Y ^ 2) * Z ≤ 5 * (Y ^ 2 + Y * X) * Z := by
    have ha : 4 * Y * X ≤ 4 * (Y ^ 2 + Y * X) := by rw [mul_assoc]; gcongr; exact le_add_self
    have hb : Y ^ 2 ≤ Y ^ 2 + Y * X := le_self_add
    exact mul_le_mul_left ((add_le_add ha hb).trans_eq (by ring)) Z
  exact (add_le_add (mul_le_mul_right hf U) (mul_le_mul_right hg (V + W))).trans_eq (by ring)

end AnalysisFormalization.A03
