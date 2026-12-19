module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.LocalClassicalAmplitudeFreezing
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.CompleteCubicFreezingAtLeadingConstant
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformGeneralPrincipalFreezing

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000

noncomputable section

namespace AnalysisFormalization.A03

open Filter Function MeasureTheory Metric Set AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview (fieldValueArray)
open scoped ContDiff ComplexConjugate ENNReal Topology

/-- Local freezing with a uniform leading constant, given a local left
order-zero gap. The gap is used only after the leading constant is fixed. -/
theorem exists_symmetric_action_freezing_of_local_left_gap_uniform
    {J : Type} [Fintype J]
    (R L M Ma : ℝ) (hR : 0 < R) (hL : 0 ≤ L) (hMa : 0 ≤ Ma)
    (cut : SchwartzMap E ℂ) (hCut : ∀ ξ, ((cut ξ).re : ℂ) = cut ξ)
    (hEven : ∀ ξ, fixedRadianProfile cut (-ξ) = fixedRadianProfile cut ξ)
    (hLow : ∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1)
    (hHigh : ∀ ξ, 1 < ‖ξ‖ → fixedRadianProfile cut ξ = 0)
    (U : Set E) (hU : IsOpen U) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ (C : Index → Index → J → J → J → E → ℝ)
        (hSmooth : ∀ a d i j k, ContDiff ℝ ∞ (C a d i j k))
        (hCompact : ∀ a d i j k, HasCompactSupport (C a d i j k))
        (hSymm : ∀ a d i j k, C a d i j k = C d a i k j)
        (hGrad : ∀ a d i j k x, ‖fderiv ℝ (C a d i j k) x‖ ≤ L)
        (hValue : ∀ a d i j k x, ‖C a d i j k x‖ ≤ M)
        (C₀ : J × J × J → SchwartzMap E ℂ) (C₁ : Index × J × J × J → SchwartzMap E ℂ)
        (T : SymmetricTrilinearAction (RealEnergyField J))
        (T₀ : E → SymmetricTrilinearAction (RealEnergyField J))
        (hDiag : ∀ v, T.action v v v = realPrincipalCubicPolynomial C v.val + lowerCubicPolynomial C₀ C₁ v.val)
        (hFrozenDiag : ∀ c v, (T₀ c).action v v v =
          realPrincipalCubicPolynomial (fun a d i j k _ => C a d i j k c) v.val)
        (P Rb : ℝ) (hP : 0 < P) (hRP : Rb < P)
        (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρSupport : tsupport ρ ⊆ ball (0 : E) P)
        (hρOne : ∀ x ∈ closedBall (0 : E) Rb, ρ x = 1)
        (a : E → E → ℝ) (haSmooth : ContDiffOn ℝ ∞ (uncurry a) {p : E × E | p.2 ≠ 0})
        (haSupport : ∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0)
        (hOdd : ∀ x ξ, a x (-ξ) = -a x ξ)
        (hHom : ∀ t : ℝ, 0 < t → ∀ x ξ, a x (t • ξ) = t * a x ξ)
        (hMaBudget : PrincipalSymbolJetBudget a Ma)
        (B BRep : SchwartzMap E ℂ → SchwartzMap E ℂ)
        (gap : ∃ D : ℝ≥0∞, D < ⊤ ∧ SchwartzOrderZeroJetBound (fun u =>
          (BRep u : E → ℂ) - radianLeftQuantization (fun x ξ => (a x ξ : ℂ)) u) D D)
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
          ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∃ D : ℝ, 0 ≤ D ∧
            ∀ (c : E) (z : RealEnergyField J), ball c (R * ℓ) ⊆ U →
              tsupport (fieldValueArray z.val) ⊆ ball c (R * ℓ) →
              |T.action z z (realSkewCubicTest B hReal z) -
                (T₀ c).action z z (realSkewCubicTest (B₀ c) (hFrozenReal c) z)| ≤
                A * ℓ * euclideanFieldGradientL3 z.val ^ 3 +
                D * euclideanFieldValueL3 z.val * euclideanFieldGradientL3 z.val ^ 2 := by
  obtain ⟨A, hA, principalBound⟩ :=
    exists_general_principal_freezing_bound_of_comparison_uniform (J := J) R L M hR hL cut hCut Ma hMa
  refine ⟨A.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro C hSmooth hCompact hSymm hGrad hValue C₀ C₁ T T₀ hDiag hFrozenDiag
    P Rb hP hRP ρ hρ hρSupport hρOne a haSmooth haSupport hOdd hHom hMaBudget B BRep gap hLocal hReal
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
  obtain ⟨D, hD, hF⟩ := gap
  have zeroReal (ξ : E) : (((0 : SchwartzMap E ℂ) ξ).re : ℂ) = (0 : SchwartzMap E ℂ) ξ := by simp
  have principal := principalBound C hSmooth hCompact hSymm hGrad hValue
    a β _ (isCompact_closedBall _ _) hβ hOff hMatch hOdd hHom hMaBudget sphere BRep B₀ hB₀
    (fun Θ θ ℓ hℓ hShape => by
      simpa only [hB₀] using exists_affine_original_test_comparison_W13
        P Rb hP hRP ρ hρ hρSupport hρOne a haSupport ha hHom Ma hMa budget
        (fun u => (BRep u : E → ℂ)) F split D D hD hD hF cut 0 hCut zeroReal Θ θ ℓ hℓ hShape)
  have values := CompactScalarWeylTest.exists_action_value_L3_bound_of_left_gap
    P Rb hP hRP ρ hρ hρSupport hρOne a haSupport ha hHom Ma hMa budget BRep ⟨D,hD,hF⟩
  have estimate :=
    general_complete_cubic_freezing_bound_of_scalar_bounds_at_leading_constant C C₀ C₁ R hR BRep B₀ A hA principal values
  have hMeas (a d : Index) (i j k : J) : Measurable (C a d i j k) := (hSmooth a d i j k).continuous.measurable
  intro ℓ hℓ hℓle
  obtain ⟨Dℓ, hDℓ, hEstimate⟩ := estimate ℓ hℓ hℓle
  refine ⟨Dℓ,hDℓ,?_⟩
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

/-- P1 of quantitative freezing. Explicit principal budgets select the
leading constant before the scales, action coefficients, symbol, amplitude,
and the full operator. This stage uses the classical-amplitude interfaces. -/
theorem exists_quantitative_single_symbol_freezing
    {J : Type} [Fintype J] (R : ℝ) (hR : 0 < R)
    (outer : SchwartzMap E ℂ) (_hOuterCompact : HasCompactSupport (outer : E → ℂ))
    (U : Set E) (hU : IsOpen U) (hOuter : ∀ x ∈ U, outer x = 1)
    (Rb : ℝ)
    (cut : SchwartzMap E ℂ) (hCut : ∀ ξ, ((cut ξ).re : ℂ) = cut ξ)
    (hEven : ∀ ξ, fixedRadianProfile cut (-ξ) = fixedRadianProfile cut ξ)
    (hLow : ∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1)
    (hHigh : ∀ ξ, 1 < ‖ξ‖ → fixedRadianProfile cut ξ = 0)
    (L M Ma : ℝ) (hL : 0 ≤ L) (hMa : 0 ≤ Ma) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ ℓ₀ ℓ : ℝ, ℓ₀ ≤ 1 → 0 < ℓ → ℓ ≤ ℓ₀ →
      ∀ (C : Index → Index → J → J → J → E → ℝ)
        (hSmooth : ∀ a d i j k, ContDiff ℝ ∞ (C a d i j k))
        (hCompact : ∀ a d i j k, HasCompactSupport (C a d i j k))
        (hSymm : ∀ a d i j k, C a d i j k = C d a i k j)
        (hGrad : ∀ a d i j k x, ‖fderiv ℝ (C a d i j k) x‖ ≤ L)
        (hValue : ∀ a d i j k x, ‖C a d i j k x‖ ≤ M)
        (a : E → E → ℝ)
        (haSmooth : ContDiffOn ℝ ∞ (fun p : E × E => (a p.1 p.2 : ℂ)) radianPuncturedSymbolDomain)
        (haSupport : ∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0)
        (hOdd : ∀ x ξ, a x (-ξ) = -a x ξ)
        (hHom : ∀ t : ℝ, 0 < t → ∀ x ξ, a x (t • ξ) = t * a x ξ)
        (hMaBudget : PrincipalSymbolJetBudget a Ma)
        (P Rx Ry H : ℝ) (hP : 0 < P) (hRP : max Rb Rx < P) (hH : 1 ≤ H)
        (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρSupport : tsupport ρ ⊆ ball (0 : E) P)
        (hρOne : ∀ x ∈ closedBall (0 : E) (max Rb Rx), ρ x = 1)
        (amp : E → E → E → ℂ) (hAmp : CompactRadianTwoPointOrderOne amp Rx Ry)
        (directions : RadianOrdinaryDirectionalAmplitudeBounds amp)
        (tail : RadianOrderZeroSymbolTail H (fun x ξ => amp x x ξ - (a x ξ : ℂ)))
        (K : E → E → ℂ) (RK : ℝ) (hK : ContDiff ℝ 1 (uncurry K))
        (hKSupport : ∀ x y, x ∉ closedBall (0 : E) RK ∨ y ∉ closedBall (0 : E) RK → K x y = 0)
        (κ : ℕ → SchwartzMap E ℂ) (hκBound : ∀ n ξ, ‖κ n ξ‖ ≤ 1)
        (hκLimit : ∀ ξ, Tendsto (fun n => κ n ξ) atTop (𝓝 1))
        (B : SchwartzMap E ℂ → SchwartzMap E ℂ)
        (representation : ∀ (u v : SchwartzMap E ℂ),
          Tendsto (fun n => weylLebesguePairing (radianTwoPointCutoffAction amp (κ n) u) v) atTop
            (𝓝 (weylLebesguePairing
              (sandwichedScalarTest outer (fun w => (B w : E → ℂ)) u - compactKernelAction K u) v)))
        (hReal : ∀ u : SchwartzMap E ℂ, (∀ x, conj (u x) = u x) →
          ∀ x, conj ((-Complex.I) * B u x) = (-Complex.I) * B u x)
        (C₀ : J × J × J → SchwartzMap E ℂ) (C₁ : Index × J × J × J → SchwartzMap E ℂ)
        (T : SymmetricTrilinearAction (RealEnergyField J))
        (T₀ : E → SymmetricTrilinearAction (RealEnergyField J))
        (hDiag : ∀ v, T.action v v v = realPrincipalCubicPolynomial C v.val + lowerCubicPolynomial C₀ C₁ v.val)
        (hFrozenDiag : ∀ c v, (T₀ c).action v v v =
          realPrincipalCubicPolynomial (fun a d i j k _ => C a d i j k c) v.val),
        ∃ D : ℝ, 0 ≤ D ∧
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
                D * euclideanFieldValueL3 z.val * euclideanFieldGradientL3 z.val ^ 2 := by
  obtain ⟨A, hA, localEstimate⟩ :=
    exists_symmetric_action_freezing_of_local_left_gap_uniform (J := J)
      R L M Ma hR hL hMa cut hCut hEven hLow hHigh U hU
  refine ⟨A, hA, ?_⟩
  intro ℓ₀ ℓ hℓ₀ hℓ hℓle C hSmooth hCompact hSymm hGrad hValue
    a haSmooth haSupport hOdd hHom hMaBudget P Rx Ry H hP hRP hH ρ hρ hρSupport hρOne
    amp hAmp directions tail K RK hK hKSupport κ hκBound hκLimit B representation hReal C₀ C₁ T T₀ hDiag hFrozenDiag
  let Rcmp := max Rb Rx
  have haComparison (x ξ : E) (hx : x ∉ closedBall (0 : E) Rcmp) : a x ξ = 0 :=
    haSupport x ξ (fun hy => hx (closedBall_subset_closedBall (le_max_left Rb Rx) hy))
  have hAmpComparison : CompactRadianTwoPointOrderOne amp Rcmp Ry :=
    ⟨hAmp.jointSmooth, fun x y ξ hx =>
      hAmp.outputSupport x y ξ (fun hy => hx (closedBall_subset_closedBall (le_max_right Rb Rx) hy)),
      hAmp.inputSupport, hAmp.orderOneInputDeriv⟩
  let BRep := fun u => energyProduct outer (B (energyProduct outer u))
  have hRep (u : SchwartzMap E ℂ) : (BRep u : E → ℂ) =
      sandwichedScalarTest outer (fun w => (B w : E → ℂ)) u := by
    funext x
    simp [BRep, energyProduct_apply, sandwichedScalarTest]
  have action : (fun u => (BRep u : E → ℂ)) = compactRadianAmplitudeTestAction amp Rcmp Ry hAmpComparison K := by
    apply compact_radian_amplitude_test_eq_of_pairing_limit amp Rcmp Ry hAmpComparison K RK hK hKSupport κ hκBound hκLimit
      (fun u => (BRep u : E → ℂ)) (fun u => (BRep u).continuous)
    simpa only [hRep] using representation
  have hRealSmooth : ContDiffOn ℝ ∞ (uncurry a) {p : E × E | p.2 ≠ 0} := by
    have domain : {p : E × E | p.2 ≠ 0} = radianPuncturedSymbolDomain := by
      ext p
      simp [radianPuncturedSymbolDomain]
    have unwrap : Complex.reCLM ∘ (fun p : E × E => (a p.1 p.2 : ℂ)) = uncurry a := by
      funext p
      exact Complex.ofReal_re _
    rw [domain]
    simpa only [unwrap] using Complex.reCLM.contDiff.comp_contDiffOn haSmooth
  obtain ⟨_, ha, budget, _⟩ :=
    compact_local_principal_symbol_data_of_budget a Rb hRealSmooth haSupport hHom cut hLow hHigh Ma hMaBudget
  have hOutside (ξ : E) (hξ : H < ‖ξ‖) : fixedRadianProfile cut ξ = 0 := hHigh ξ (hH.trans_lt hξ)
  have gap : ∃ D : ℝ≥0∞, D < ⊤ ∧ SchwartzOrderZeroJetBound (fun u =>
      (BRep u : E → ℂ) - radianLeftQuantization (fun x ξ => (a x ξ : ℂ)) u) D D := by
    simpa only [congrFun action] using exists_compact_classical_amplitude_homogeneous_difference_W13
      P Rcmp Ry H hP hRP ρ hρ hρSupport hρOne amp hAmpComparison directions a haSmooth haComparison tail ha hHom
      Ma hMa budget cut hCut hLow hOutside K RK hK hKSupport
  have hLocal : ∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ U →
      EqOn (fun x => B u x) (fun x => BRep u x) U := by
    intro u hu x hx
    have input : energyProduct outer u = u := by
      ext y
      rw [energyProduct_apply]
      by_cases hy : y ∈ U
      · rw [hOuter y hy, one_mul]
      · have hz : u y = 0 := by
          by_contra hn
          exact hy (hu (subset_tsupport (f := (u : E → ℂ)) hn))
        rw [hz, mul_zero]
    simp [BRep, energyProduct_apply, input, hOuter x hx]
  obtain ⟨B₀, hB₀, estimate⟩ :=
    localEstimate C hSmooth hCompact hSymm hGrad hValue C₀ C₁ T T₀ hDiag hFrozenDiag
      P Rcmp hP hRP ρ hρ hρSupport hρOne a hRealSmooth haComparison hOdd hHom hMaBudget B BRep gap hLocal hReal
  obtain ⟨D, hD, bound⟩ := estimate ℓ hℓ (hℓle.trans hℓ₀)
  exact ⟨D, hD, B₀, hB₀, bound⟩

end AnalysisFormalization.A03
