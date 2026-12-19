module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.QuantitativeFreezingInputs

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 12000000

noncomputable section

namespace AnalysisFormalization.A03

open Filter Function MeasureTheory Metric Set AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview (fieldValueArray)
open scoped ContDiff ComplexConjugate ENNReal NNReal Topology

theorem principal_real_smooth (a : E → E → ℝ)
    (smooth : ContDiffOn ℝ ∞ (fun p : E × E => (a p.1 p.2 : ℂ)) radianPuncturedSymbolDomain) :
    ContDiffOn ℝ ∞ (uncurry a) {p : E × E | p.2 ≠ 0} := by
  have domain : {p : E × E | p.2 ≠ 0} = radianPuncturedSymbolDomain := by
    ext p
    simp [radianPuncturedSymbolDomain]
  have unwrap : Complex.reCLM ∘ (fun p : E × E => (a p.1 p.2 : ℂ)) = uncurry a := by
    funext p
    exact Complex.ofReal_re _
  rw [domain]
  simpa only [unwrap] using Complex.reCLM.contDiff.comp_contDiffOn smooth

theorem exists_quantitative_freezing {J : Type} [Fintype J]
    (R : ℝ) (hR : 0 < R)
    (outer : SchwartzMap E ℂ) (hOuterCompact : HasCompactSupport (outer : E → ℂ))
    (U : Set E) (hU : IsOpen U) (hOuter : ∀ x ∈ U, outer x = 1)
    (Rb : ℝ)
    (cut : SchwartzMap E ℂ) (hCut : ∀ ξ, ((cut ξ).re : ℂ) = cut ξ)
    (hEven : ∀ ξ, fixedRadianProfile cut (-ξ) = fixedRadianProfile cut ξ)
    (hLow : ∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1)
    (hHigh : ∀ ξ, 1 < ‖ξ‖ → fixedRadianProfile cut ξ = 0) :
    ∃ N : ℕ, ∀ (L M Ma : ℝ) (hL : 0 ≤ L) (hMa : 0 ≤ Ma),
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ (ℓ₀ ℓ : ℝ), ℓ₀ ≤ 1 → 0 < ℓ → ℓ ≤ ℓ₀ →
      ∀ (H : ℝ) (Mamp Mtail Mreg MK Mlower : ℝ≥0),
      ∃ D : ℝ, 0 ≤ D ∧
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
        (amp : E → E → E → ℂ) (hAmp : FreezingAmplitudeInput amp)
        (ampBudget : AmplitudePartialBudget amp N Mamp)
        (hH : 1 ≤ H)
        (tail : HighFrequencyTailCoordinateEstimates H (fun x ξ => amp x x ξ - (a x ξ : ℂ)))
        (tailBudget : FiniteHighFrequencyTailCoordinateBudget H (fun x ξ => amp x x ξ - (a x ξ : ℂ)) N Mtail)
        (regBudget : RawPrincipalLowFrequencyJetBudget Rb cut H a Mreg)
        (K : E → E → ℂ) (hK : FreezingKernelInput K) (kernelBudget : CompactKernelC1Budget K MK)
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
        (lowerBudget : lowerCubicCoefficientSeminorm C₀ C₁ ≤ (Mlower : ℝ≥0∞))
        (T : SymmetricTrilinearAction (RealEnergyField J)) (T₀ : E → SymmetricTrilinearAction (RealEnergyField J))
        (hDiag : ∀ v, T.action v v v = realPrincipalCubicPolynomial C v.val + lowerCubicPolynomial C₀ C₁ v.val)
        (hFrozenDiag : ∀ c v, (T₀ c).action v v v =
          realPrincipalCubicPolynomial (fun a d i j k _ => C a d i j k c) v.val),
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
  refine ⟨radianAmplitudeRemainderBudgetOrder, ?_⟩
  intro L M Ma hL hMa
  obtain ⟨A, hA, atGap⟩ := exists_symmetric_action_freezing_at_gap_budget (J := J)
    R L M Ma hR hL hMa cut hCut hEven hLow hHigh U hU
  refine ⟨A, hA, ?_⟩
  intro ℓ₀ ℓ hℓ₀ hℓ hℓle H Mamp Mtail Mreg MK Mlower
  let ψ := freezingWindow outer hOuterCompact Rb
  let W := ψ.rOut
  have hW : 0 < W := ψ.rOut_pos
  let P := W + 3
  let ρ : ContDiffBump (0 : E) := ⟨W+1, W+2, by linarith, by linarith⟩
  have hP : 0 < P := by dsimp only [P]; linarith
  have hWP : W < P := by dsimp only [P]; linarith
  have hρSupport : tsupport (ρ : E → ℝ) ⊆ ball (0 : E) P := by
    rw [ρ.tsupport_eq]
    exact closedBall_subset_ball (by change W+2 < W+3; linarith)
  have hρOne (x : E) (hx : x ∈ closedBall (0 : E) W) : ρ x = 1 :=
    ρ.one_of_mem_closedBall ((closedBall_subset_closedBall (by change W ≤ W+1; linarith)) hx)
  obtain ⟨gapSize, hGapSize, atPartials⟩ := exists_freezing_operator_gap_of_partials
    outer hOuterCompact Rb cut hCut hLow hHigh Ma hMa H Mamp Mtail Mreg MK
  obtain ⟨D, hD, estimate⟩ := atGap P W hP hWP ρ ρ.contDiff hρSupport hρOne ℓ hℓ (hℓle.trans hℓ₀)
    gapSize hGapSize Mlower ENNReal.coe_lt_top
  refine ⟨D, hD, ?_⟩
  intro C hSmooth hCompact hSymm hGrad hValue a haSmooth haSupport hOdd hHom hMaBudget
    amp hAmp ampBudget hH tail tailBudget regBudget K hK kernelBudget κ hκBound hκLimit B
    representation hReal C₀ C₁ lowerBudget T T₀ hDiag hFrozenDiag
  let BRep := fun u => energyProduct outer (B (energyProduct outer u))
  have hRep (u : SchwartzMap E ℂ) : (BRep u : E → ℂ) =
      sandwichedScalarTest outer (fun w => (B w : E → ℂ)) u := by
    funext x
    simp [BRep, energyProduct_apply, sandwichedScalarTest]
  have gap : SchwartzOrderZeroJetBound
      (fun u => (BRep u : E → ℂ) - radianLeftQuantization (fun x ξ => (a x ξ : ℂ)) u) gapSize gapSize := by
    simpa only [hRep] using atPartials a haSmooth haSupport hHom hMaBudget amp hAmp ampBudget
      hH tail tailBudget regBudget K hK kernelBudget κ hκBound hκLimit B representation
  have hLocal : ∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ U →
      EqOn (fun x => B u x) (fun x => BRep u x) U := by
    intro u hu x hx
    have input : energyProduct outer u = u := by
      ext y
      rw [energyProduct_apply]
      by_cases hy : y ∈ U
      · rw [hOuter y hy, one_mul]
      · have hz : u y = 0 := image_eq_zero_of_notMem_tsupport (fun hySupp => hy (hu hySupp))
        rw [hz, mul_zero]
    simp [BRep, energyProduct_apply, input, hOuter x hx]
  have haSupportW (x ξ : E) (hx : x ∉ closedBall (0 : E) W) : a x ξ = 0 :=
    haSupport x ξ (fun hy => hx (closedBall_subset_closedBall (freezingWindow_bounds outer hOuterCompact Rb).2 hy))
  exact estimate C hSmooth hCompact hSymm hGrad hValue C₀ C₁ lowerBudget T T₀ hDiag hFrozenDiag a
    (principal_real_smooth a haSmooth) haSupportW hOdd hHom hMaBudget B BRep gap hLocal hReal

end AnalysisFormalization.A03
