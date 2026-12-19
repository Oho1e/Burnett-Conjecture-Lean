module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.QuantitativeSingleSymbolFreezing
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.CompleteCubicFreezingAtScale
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.GeneralPrincipalFreezingAtScale
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformAffineTestComparison

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000

noncomputable section

namespace AnalysisFormalization.A03

open Filter Function MeasureTheory Metric Set AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview (fieldValueArray)
open scoped ContDiff ComplexConjugate ENNReal Topology

/-- Uniform local freezing from a prescribed physical left-gap bound. The
amplitude comparison supplies this intermediate bound in the P2 theorem. -/
theorem exists_symmetric_action_freezing_at_gap_budget
    {J : Type} [Fintype J]
    (R L M Ma : ℝ) (hR : 0 < R) (hL : 0 ≤ L) (hMa : 0 ≤ Ma)
    (cut : SchwartzMap E ℂ) (hCut : ∀ ξ, ((cut ξ).re : ℂ) = cut ξ)
    (hEven : ∀ ξ, fixedRadianProfile cut (-ξ) = fixedRadianProfile cut ξ)
    (hLow : ∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1)
    (hHigh : ∀ ξ, 1 < ‖ξ‖ → fixedRadianProfile cut ξ = 0)
    (U : Set E) (hU : IsOpen U) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ (P Rb : ℝ) (hP : 0 < P) (hRP : Rb < P)
        (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρSupport : tsupport ρ ⊆ ball (0 : E) P)
        (hρOne : ∀ x ∈ closedBall (0 : E) Rb, ρ x = 1),
      ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 →
      ∀ gapBudget : ℝ≥0∞, gapBudget < ⊤ → ∀ lowerSize : ℝ≥0∞, lowerSize < ⊤ →
      ∃ Dℓ : ℝ, 0 ≤ Dℓ ∧
      ∀ (C : Index → Index → J → J → J → E → ℝ)
        (hSmooth : ∀ a d i j k, ContDiff ℝ ∞ (C a d i j k))
        (hCompact : ∀ a d i j k, HasCompactSupport (C a d i j k))
        (hSymm : ∀ a d i j k, C a d i j k = C d a i k j)
        (hGrad : ∀ a d i j k x, ‖fderiv ℝ (C a d i j k) x‖ ≤ L)
        (hValue : ∀ a d i j k x, ‖C a d i j k x‖ ≤ M)
        (C₀ : J × J × J → SchwartzMap E ℂ) (C₁ : Index × J × J × J → SchwartzMap E ℂ)
        (lowerBudget : lowerCubicCoefficientSeminorm C₀ C₁ ≤ lowerSize)
        (T : SymmetricTrilinearAction (RealEnergyField J))
        (T₀ : E → SymmetricTrilinearAction (RealEnergyField J))
        (hDiag : ∀ v, T.action v v v = realPrincipalCubicPolynomial C v.val + lowerCubicPolynomial C₀ C₁ v.val)
        (hFrozenDiag : ∀ c v, (T₀ c).action v v v =
          realPrincipalCubicPolynomial (fun a d i j k _ => C a d i j k c) v.val)
        (a : E → E → ℝ) (haSmooth : ContDiffOn ℝ ∞ (uncurry a) {p : E × E | p.2 ≠ 0})
        (haSupport : ∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0)
        (hOdd : ∀ x ξ, a x (-ξ) = -a x ξ)
        (hHom : ∀ t : ℝ, 0 < t → ∀ x ξ, a x (t • ξ) = t * a x ξ)
        (hMaBudget : PrincipalSymbolJetBudget a Ma)
        (B BRep : SchwartzMap E ℂ → SchwartzMap E ℂ)
        (gap : SchwartzOrderZeroJetBound (fun u =>
          (BRep u : E → ℂ) - radianLeftQuantization (fun x ξ => (a x ξ : ℂ)) u) gapBudget gapBudget)
        (hLocal : ∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ U →
          EqOn (fun x => B u x) (fun x => BRep u x) U)
        (hReal : ∀ u : SchwartzMap E ℂ, (∀ x, conj (u x) = u x) →
          ∀ x, conj ((-Complex.I) * B u x) = (-Complex.I) * B u x),
        ∃ (B₀ : E → SchwartzMap E ℂ → SchwartzMap E ℂ)
          (hB₀ : ∀ c u, (B₀ c u : E → ℂ) = radianAction (fixedInfraredSymbol cut 0 (a c)) u),
          let hFrozenReal : ∀ c (u : SchwartzMap E ℂ), (∀ x, conj (u x) = u x) →
            ∀ x, conj ((-Complex.I) * B₀ c u x) = (-Complex.I) * B₀ c u x := fun c u hu x => by
              rw [congrFun (hB₀ c u) x]
              exact radianSkewAction_fixedInfrared_preserves_real cut hEven (a c) (hOdd c) u hu x
            ∀ (c : E) (z : RealEnergyField J), ball c (R * ℓ) ⊆ U →
              tsupport (fieldValueArray z.val) ⊆ ball c (R * ℓ) →
              |T.action z z (realSkewCubicTest B hReal z) -
                (T₀ c).action z z (realSkewCubicTest (B₀ c) (hFrozenReal c) z)| ≤
                A * ℓ * euclideanFieldGradientL3 z.val ^ 3 +
                Dℓ * euclideanFieldValueL3 z.val * euclideanFieldGradientL3 z.val ^ 2 := by
  obtain ⟨A, hA, Θ, choosePrincipal⟩ :=
    exists_general_principal_freezing_bound_at_scale (J := J) R L M hR hL cut hCut Ma hMa
  refine ⟨A.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro P Rb hP hRP ρ hρ hρSupport hρOne ℓ hℓ hℓle gapBudget hGapFin lowerSize hLowerFin
  have zeroReal (ξ : E) : (((0 : SchwartzMap E ℂ) ξ).re : ℂ) = (0 : SchwartzMap E ℂ) ξ := by simp
  obtain ⟨G, hG, comparison⟩ := exists_affine_original_test_comparison_W13_uniform
    P Rb hP hRP ρ hρ hρSupport hρOne Ma hMa gapBudget gapBudget hGapFin hGapFin cut 0 hCut zeroReal Θ ℓ hℓ
  obtain ⟨E₀, hE₀, principalBound⟩ := choosePrincipal ℓ hℓ hℓle G hG
  obtain ⟨K, hK, valueBound⟩ := CompactScalarWeylTest.exists_action_value_L3_bound_of_left_gap_uniform
    P Rb hP hRP ρ hρ hρSupport hρOne Ma hMa gapBudget hGapFin
  obtain ⟨Dℓ, hDℓ, complete⟩ := exists_complete_cubic_freezing_bound_at_scale (J := J)
    R ℓ hR hℓ hℓle A E₀ K lowerSize hA hE₀ hK hLowerFin
  refine ⟨Dℓ, hDℓ, ?_⟩
  intro C hSmooth hCompact hSymm hGrad hValue C₀ C₁ lowerBudget T T₀ hDiag hFrozenDiag
    a haSmooth haSupport hOdd hHom hMaBudget B BRep gap hLocal hReal
  let β := fun x => fixedInfraredSymbol cut 0 (a x)
  obtain ⟨hβ, ha, budget, sphere⟩ :=
    compact_local_principal_symbol_data_of_budget a Rb haSmooth haSupport hHom cut hLow hHigh Ma hMaBudget
  have hMatch (x ξ : E) (hξ : 1 < ‖ξ‖) : β x ξ = a x ξ :=
    fixedInfraredSymbol_outside cut 0 (a x) ξ (hHigh ξ hξ) (by simp [fixedRadianProfile])
  have hOff (x : E) (hx : x ∉ closedBall (0 : E) Rb) (ξ : E) : β x ξ = 0 := by
    simp [β, fixedInfraredSymbol, haSupport x ξ hx, fixedRadianProfile]
  have frozen (c : E) := exists_order_one_frozen_schwartz_action (a c) (β c) (sphere c).1
    (hβ.comp (contDiff_const.prodMk contDiff_id)) (fun t ht ξ => hHom t ht c ξ) (hMatch c)
  choose B₀ hB₀ using frozen
  refine ⟨B₀,hB₀,?_⟩
  intro hFrozenReal
  let F (u : SchwartzMap E ℂ) := ((BRep u : E → ℂ) - radianLeftQuantization (fun x ξ => (a x ξ : ℂ)) u)
  have split (u : SchwartzMap E ℂ) :
      (BRep u : E → ℂ) = radianLeftQuantization (fun x ξ => (a x ξ : ℂ)) u + F u := by
    dsimp only [F]
    abel
  have principal := principalBound C hSmooth hCompact hSymm hGrad hValue
    a β _ (isCompact_closedBall _ _) hβ hOff hMatch hOdd hHom hMaBudget sphere BRep B₀ hB₀
    (fun θ shape c => by
      simpa only [hB₀] using comparison a haSupport ha hHom budget
        (fun u => (BRep u : E → ℂ)) F split gap θ shape c)
  have values := valueBound a haSupport ha hHom budget BRep gap
  have hEstimate := complete C C₀ C₁ lowerBudget BRep B₀ principal values
  have hMeas (a d : Index) (i j k : J) : Measurable (C a d i j k) := (hSmooth a d i j k).continuous.measurable
  intro c z hPatch hz
  have hSupport (i : J) : tsupport (z.val i : E → ℂ) ⊆ U := by
    apply (closure_mono ?_).trans (hz.trans hPatch)
    intro x hx
    change z.val i x ≠ 0 at hx
    change fieldValueArray z.val x ≠ 0
    intro h
    exact hx (congrArg (fun v => v i) h)
  let w (i : J) := (-Complex.I) • BRep (z.val i)
  have hAgreement (i : J) :
      EqOn (fun x => (realSkewCubicTest B hReal z).val i x) (fun x => w i x) U := by
    intro x hx
    simp only [realSkewCubicTest, w, smul_apply, smul_eq_mul,
      hLocal (z.val i) (hSupport i) hx]
  rw [symmetricAction_test_of_diagonal C hMeas M hValue C₀ C₁ T hDiag z,
    symmetricFrozenAction_test_of_diagonal C c M (fun a d i j k => hValue a d i j k c) (T₀ c) (hFrozenDiag c) z,
    realCompleteCubicTest_eq_of_local_test_agreement C C₀ C₁ z.val (realSkewCubicTest B hReal z).val w hU
      hSupport hAgreement]
  exact hEstimate c z hz

end AnalysisFormalization.A03
