module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.GeneralCubicFreezing
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.LowerCubicCoefficientBudget

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000

noncomputable section

namespace AnalysisFormalization.A03

open MeasureTheory Metric Set AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview (fieldValueArray)
open scoped ContDiff ENNReal

open CompleteCubicEstimates (norm_div_three_le)

/-- At a fixed scale, the secondary constant is chosen from the principal
remainder, scalar value bound, and lower coefficient seminorm, before fixing
any coefficients or tests. -/
theorem exists_complete_cubic_freezing_bound_at_scale {J : Type} [Fintype J]
    (R ℓ : ℝ) (hR : 0 < R) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (A E₀ K D : ℝ≥0∞) (hA : A < ⊤) (hE₀ : E₀ < ⊤) (hK : K < ⊤) (hD : D < ⊤) :
    ∃ Dℓ : ℝ, 0 ≤ Dℓ ∧
      ∀ (C : Index → Index → J → J → J → E → ℝ)
        (C₀ : J × J × J → SchwartzMap E ℂ) (C₁ : Index × J × J × J → SchwartzMap E ℂ),
        lowerCubicCoefficientSeminorm C₀ C₁ ≤ D →
      ∀ (B : SchwartzMap E ℂ → SchwartzMap E ℂ) (B₀ : E → SchwartzMap E ℂ → SchwartzMap E ℂ),
        (∀ (c : E) (z : RealEnergyField J), tsupport (fieldValueArray z.val) ⊆ ball c (R * ℓ) →
          let X := euclideanFieldGradientNorm z.val
          let Y := eLpNorm (fieldValueArray z.val) (ENNReal.ofReal 3) volume
          let w (i : J) (x : E) := (-Complex.I) * B (z.val i) x
          let w₀ (i : J) (x : E) := (-Complex.I) * B₀ c (z.val i) x
          ‖realPrincipalVariation C z.val w - realPrincipalVariation (fun a d i j k _ => C a d i j k c) z.val w₀‖ₑ ≤
            A * ENNReal.ofReal ℓ * X ^ 3 + E₀ * Y * X ^ 2) →
        (∀ u : SchwartzMap E ℂ,
          eLpNorm (B u : E → ℂ) (ENNReal.ofReal 3) volume ≤
            K * (energyGradientNorm u + eLpNorm (u : E → ℂ) (ENNReal.ofReal 3) volume)) →
      ∀ (c : E) (z : RealEnergyField J), tsupport (fieldValueArray z.val) ⊆ ball c (R * ℓ) →
        let w (i : J) := (-Complex.I) • B (z.val i)
        let w₀ (i : J) := (-Complex.I) • B₀ c (z.val i)
        |realCompleteCubicTest C C₀ C₁ z.val w - realFrozenCubicTest C c z.val w₀| ≤
          A.toReal * ℓ * euclideanFieldGradientL3 z.val ^ 3 +
          Dℓ * euclideanFieldValueL3 z.val * euclideanFieldGradientL3 z.val ^ 2 := by
  let P := ENNReal.ofReal (3 * R)
  let K₀ := D * (P + 1) * (K * (4 + P))
  have hP : P < ⊤ := ENNReal.ofReal_lt_top
  have hK₀ : K₀ < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top hD (ENNReal.add_lt_top.mpr ⟨hP,by norm_num⟩))
    (ENNReal.mul_lt_top hK (ENNReal.add_lt_top.mpr ⟨by norm_num,hP⟩))
  have hSum : E₀ + K₀ < ⊤ := ENNReal.add_lt_top.mpr ⟨hE₀,hK₀⟩
  refine ⟨(E₀ + K₀).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro C C₀ C₁ budget B B₀ patch valueBound c z hz w w₀
  have lower := general_lower_cubic_variation_bound_of_budget D C₀ C₁ budget
  let p := ENNReal.ofReal 3
  let X := euclideanFieldGradientNorm z.val
  let Y := eLpNorm (fieldValueArray z.val) p volume
  have hX : X < ⊤ := euclideanFieldGradientNorm_lt_top z.val
  have Poincare : Y ≤ P * X := by
    refine (euclidean_field_local_poincare_eLpNorm z.val c (R * ℓ) (mul_pos hR hℓ) hz).trans ?_
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by nlinarith)) (zero_le : 0 ≤ X)
  have hY : Y < ⊤ := lt_of_le_of_lt Poincare (ENNReal.mul_lt_top hP hX)
  obtain ⟨hZ, hDZ, hGradZ⟩ := separated_field_component_L3_bounds z.val
  let Z := K * (4 + P) * X
  have hW (i : J) : eLpNorm (w i : E → ℂ) p volume ≤ Z := by
    have hI : ‖(-Complex.I : ℂ)‖ₑ = 1 := by rw [← ofReal_norm, norm_neg, Complex.norm_I, ENNReal.ofReal_one]
    change eLpNorm ((-Complex.I) • (B (z.val i) : E → ℂ)) p volume ≤ Z
    rw [eLpNorm_const_smul, hI, one_mul]
    refine (valueBound (z.val i)).trans ?_
    have gradient : energyGradientNorm (z.val i) ≤ 4 * X := by simpa [Index, X] using hGradZ i
    refine (mul_le_mul_of_nonneg_left (add_le_add gradient ((hZ i).trans Poincare)) (zero_le : 0 ≤ K)).trans_eq ?_
    dsimp only [Z]
    ring
  have lowerBound : ‖realLowerCubicVariation C₀ C₁ z.val w‖ₑ ≤ K₀ * Y * X ^ 2 := by
    refine (lower z.val w X Y Z hZ (fun a i => hDZ (a,i)) hW).trans ?_
    have squared : Y ^ 2 ≤ (P * X) * Y := by rw [sq]; exact mul_le_mul_of_nonneg_right Poincare (zero_le : 0 ≤ Y)
    have hFactor : Y ^ 2 + Y * X ≤ (P + 1) * Y * X :=
      (add_le_add squared le_rfl).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFactor (zero_le : 0 ≤ D)) (zero_le : 0 ≤ Z)).trans_eq (by dsimp only [K₀, Z]; ring)
  have principalBound : ‖realPrincipalVariation C z.val (fun i => w i) -
      realPrincipalVariation (fun a d i j k _ => C a d i j k c) z.val (fun i => w₀ i)‖ₑ ≤
      A * ENNReal.ofReal ℓ * X ^ 3 + E₀ * Y * X ^ 2 := by
    have hw : (fun i => (w i : E → ℂ)) = fun i x => (-Complex.I) * B (z.val i) x := by
      funext i x
      simp only [w, smul_apply, smul_eq_mul]
    have hw₀ : (fun i => (w₀ i : E → ℂ)) = fun i x => (-Complex.I) * B₀ c (z.val i) x := by
      funext i x
      simp only [w₀, smul_apply, smul_eq_mul]
    rw [hw, hw₀]
    exact patch c z hz
  let U := realPrincipalVariation C z.val (fun i => w i)
  let V := realPrincipalVariation (fun a d i j k _ => C a d i j k c) z.val (fun i => w₀ i)
  let W := realLowerCubicVariation C₀ C₁ z.val w
  let E := realCompleteCubicTest C C₀ C₁ z.val w - realFrozenCubicTest C c z.val w₀
  have same : E = ((U - V) + W) / 3 := by
    change (U + W) / 3 - V / 3 = _
    ring
  have estimate : ‖E‖ₑ ≤ A * ENNReal.ofReal ℓ * X ^ 3 + (E₀ + K₀) * Y * X ^ 2 := by
    rw [same]
    exact (((norm_div_three_le _).trans (eNorm_add_le _ _)).trans
      (add_le_add principalBound lowerBound)).trans_eq (by ring)
  have finite₁ : A * ENNReal.ofReal ℓ * X ^ 3 < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hA ENNReal.ofReal_lt_top) (ENNReal.pow_lt_top hX)
  have finite₂ : (E₀ + K₀) * Y * X ^ 2 < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hSum hY) (ENNReal.pow_lt_top hX)
  have realBound := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨finite₁,finite₂⟩).ne estimate
  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_eq_abs,
    ENNReal.toReal_add finite₁.ne finite₂.ne] at realBound
  simpa only [E, X, Y, p, euclideanFieldValueL3, euclideanFieldGradientL3, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hℓ.le] using realBound

end AnalysisFormalization.A03
