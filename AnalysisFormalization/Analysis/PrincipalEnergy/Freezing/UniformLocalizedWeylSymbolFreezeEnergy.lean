module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.LocalizedWeylSymbolFreezeEnergy
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformFourierPatchEnergy
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformLocalPrincipalSymbolData

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 6500000

noncomputable section

namespace AnalysisFormalization.V03

open Filter Function MeasureTheory Metric Set AnalysisFormalization.A03 AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.RicciSymbol
open AnalysisFormalization.A02.FieldAndCoefficientReview (fieldValueArray)
open scoped ComplexConjugate ContDiff ENNReal Topology

/-- The leading coefficient for localized test freezing uses the coefficient
value budget and the mixed symbol budget. The derivative budget enters the
secondary coefficient. -/
theorem exists_localizedWeyl_frozen_symbol_energy_bound_uniform {J : Type} [Fintype J]
    (C₀ : ℝ≥0∞) (hCfin : C₀ < ⊤)
    (Ma : ℝ) (hMa : 0 ≤ Ma)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (S P R : ℝ)
    (hS : 0 ≤ S) (hP : 0 < P) (hSP : S < P) (hR : 0 < R)
    (hφS : tsupport φ ⊆ closedBall (0 : E) S) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ (C₁ : ℝ≥0∞), C₁ < ⊤ →
      ∀ (C : Index → Index → J → J → J → SchwartzMap E ℂ),
        (∀ a b i j k, C a b i j k = C b a i k j) →
        (∀ a b i j k, eLpNorm (C a b i j k : E → ℂ) ⊤ volume ≤ C₀) →
        (∀ a b i j k, eLpNorm (fderiv ℝ (C a b i j k : E → ℂ)) ⊤ volume ≤ C₁) →
      ∀ (a β : E → E → ℝ) (K : Set E), IsCompact K →
        ContDiff ℝ ∞ (uncurry β) → (∀ x ∉ K, ∀ ξ, β x ξ = 0) →
        (∀ x ξ, 1 < ‖ξ‖ → β x ξ = a x ξ) →
        (∀ x ξ, a x (-ξ) = -a x ξ) →
        (∀ x (t : ℝ), 0 < t → ∀ ξ, a x (t • ξ) = t * a x ξ) →
        PrincipalSymbolJetBudget a Ma →
      ∀ (η : E → ℝ → SchwartzMap E ℂ),
        (∀ c ℓ x, 0 < ℓ → η c ℓ x = (φ (ℓ⁻¹ • (x - c)) : ℂ)) →
      ∀ (B : SchwartzMap E ℂ → E → ℂ) (B₀ : E → SchwartzMap E ℂ → E → ℂ),
        (∀ ℓ : ℝ, 0 < ℓ → ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ c : E,
          SchwartzOrderZeroJetBound
            (fun u => (-Complex.I) •
              (sandwichedScalarTest (η c ℓ) (fun v => B v - B₀ c v) u -
                radianLeftQuantization (localizedFrozenPrincipalSymbol a c (η c ℓ)) u)) D D) →
      ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 →
      ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ (c : E) (z : J → SchwartzMap E ℂ),
        (∀ i x, conj (z i x) = z i x) →
        tsupport (fieldValueArray z) ⊆ ball c (R * ℓ) →
        ∀ w : J → SchwartzMap E ℂ,
        (∀ i x, w i x = (-Complex.I) * sandwichedScalarTest (η c ℓ) (fun v => B v - B₀ c v) (z i) x) →
        ‖principalPatchTestEnergy C z (fun i => w i)‖ₑ ≤
          ENNReal.ofReal (A * ℓ * euclideanFieldGradientL3 z ^ 3) +
          D * eLpNorm (fieldValueArray z) (ENNReal.ofReal 3) volume * euclideanFieldGradientNorm z ^ 2 := by
  obtain ⟨A, hA, chooseSecondary⟩ :=
    exists_localized_left_principal_freezing_bound_uniform (J := J) φ hφ S P R hS hP hSP hR
      hφS 8 (by decide) C₀ hCfin
  refine ⟨A * Ma, mul_nonneg hA hMa, ?_⟩
  intro C₁ hC₁fin
  obtain ⟨L, _, estimate⟩ := chooseSecondary C₁ hC₁fin
  intro C hSymm hC hC₁ a β K hK hβ hOff hHigh hOdd hHom hMaBudget η hη B B₀ hRem
  obtain ⟨U, hU, hSphere, hSubset, hFreq, hBase, hMixed, hBudget⟩ :=
    local_principal_symbol_annulus_data a β K hK hβ hOff hHigh hHom
  have hAngular (H : ℕ) :
      ∃ D : ℝ, 0 ≤ D ∧ SpatialAngularJetBound a univ U S 8 H D := by
    obtain ⟨D, hD, h⟩ := hBudget H 8
    refine ⟨D, hD, ?_⟩
    intro c _ ξ hξ r hr j _ hj x _
    exact h r hr j (by simpa only [max_eq_right (by decide : (1 : ℕ) ≤ 8)] using hj) x ξ hξ
  intro ℓ hℓ hℓ₁
  obtain ⟨G,hG,comm⟩ := hRem ℓ hℓ
  let P₀ : ℝ≥0∞ := (Fintype.card ((Index × J) × (Index × J)) : ℝ≥0∞) * Fintype.card J * C₀
  let E₀ : ℝ≥0∞ := ENNReal.ofReal (L * Ma)
  let E₁ : ℝ≥0∞ := G + 2 * (G + G * ENNReal.ofReal (3 * (R * ℓ)))
  have hP₀ : P₀ < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _)) hCfin
  have hTwo : (2 : ℝ≥0∞) < ⊤ := by simp
  have hE₁ : E₁ < ⊤ := ENNReal.add_lt_top.mpr ⟨hG, ENNReal.mul_lt_top hTwo
    (ENNReal.add_lt_top.mpr ⟨hG, ENNReal.mul_lt_top hG ENNReal.ofReal_lt_top⟩)⟩
  refine ⟨E₀ + P₀ * E₁, ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top hP₀ hE₁⟩, ?_⟩
  intro c z hz hSupport w hw
  obtain ⟨V, hV, hWeak, hEnergy⟩ := estimate C hSymm hC hC₁ a univ U hU hSphere hFreq hBase hMixed
    hAngular hOdd hHom Ma hMa (hMaBudget.spatialAngularJetBound S hSubset) c (mem_univ c) ℓ hℓ hℓ₁ z hz hSupport
  let M := ENNReal.ofReal (A * Ma * ℓ * euclideanFieldGradientL3 z ^ 3)
  let Y := eLpNorm (fieldValueArray z) (ENNReal.ofReal 3) volume
  let X := euclideanFieldGradientNorm z
  have hEnergy' : ‖principalCubicLpFunctional C z V‖ₑ ≤ M + E₀ * Y * X ^ 2 := hEnergy
  have hTest := localized_weyl_principal_freezing_of_left_bound C z B (B₀ c) a c (η c ℓ)
    (fun x => φ (ℓ⁻¹ • (x - c))) (fun x => hη c ℓ x hℓ) R ℓ hR hℓ hSupport
    C₀ hC G (M + E₀ * Y * X ^ 2) (comm c) V hV hWeak hEnergy' w hw
  change ‖principalPatchTestEnergy C z (fun i => w i)‖ₑ ≤ M + (E₀ + P₀ * E₁) * Y * X ^ 2
  calc
    _ ≤ M + E₀ * Y * X ^ 2 + P₀ * E₁ * Y * X ^ 2 := hTest
    _ = _ := by ring

end AnalysisFormalization.V03
