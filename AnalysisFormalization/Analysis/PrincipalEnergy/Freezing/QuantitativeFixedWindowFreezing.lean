module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.LocalFreezingAtGapBudget
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformAffineAmplitudeBudgetExistence
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformAmplitudeDiagonalGap
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformClassicalPrincipalCutoff

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000

noncomputable section

namespace AnalysisFormalization.A03

open Filter Function MeasureTheory Metric Set AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview (fieldValueArray)
open scoped ContDiff ComplexConjugate ENNReal NNReal Topology

/-- A fixed real window. Its plateau contains a neighborhood of both the
outer support and the localization ball of the principal symbol. -/
def freezingWindow (outer : SchwartzMap E ℂ) (hc : HasCompactSupport (outer : E → ℂ))
    (Rb : ℝ) : ContDiffBump (0 : E) :=
  let R₀ := (hc.isCompact.isBounded.subset_closedBall (0 : E)).choose
  let S := max (max R₀ Rb) 1
  ⟨S+1, S+2, by have := le_max_right (max R₀ Rb) (1 : ℝ); dsimp only [S]; linarith,
    by linarith⟩

theorem freezingWindow_bounds (outer : SchwartzMap E ℂ)
    (hc : HasCompactSupport (outer : E → ℂ)) (Rb : ℝ) :
    let ψ := freezingWindow outer hc Rb
    tsupport (outer : E → ℂ) ∪ closedBall 0 Rb ⊆ ball 0 ψ.rIn ∧ Rb ≤ ψ.rOut := by
  let witness := hc.isCompact.isBounded.subset_closedBall (0 : E)
  let R₀ := witness.choose
  let S := max (max R₀ Rb) 1
  have h₀ : R₀ ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have hb : Rb ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  change tsupport (outer : E → ℂ) ∪ closedBall 0 Rb ⊆ ball 0 (S+1) ∧ Rb ≤ S+2
  exact ⟨union_subset (witness.choose_spec.trans (closedBall_subset_ball (by linarith)))
    (closedBall_subset_ball (by linarith)), by linarith⟩

/-- Quantitative freezing for the fixed-window amplitude and kernel. All
numbers used to select the secondary constant precede the concrete data.
The directional amplitude and tail bounds are the internal P2 interfaces. -/
theorem exists_quantitative_fixed_window_freezing
    {J : Type} [Fintype J] (R : ℝ) (hR : 0 < R)
    (outer : SchwartzMap E ℂ) (hOuterCompact : HasCompactSupport (outer : E → ℂ))
    (U : Set E) (hU : IsOpen U) (hOuter : ∀ x ∈ U, outer x = 1)
    (Rb : ℝ)
    (cut : SchwartzMap E ℂ) (hCut : ∀ ξ, ((cut ξ).re : ℂ) = cut ξ)
    (hEven : ∀ ξ, fixedRadianProfile cut (-ξ) = fixedRadianProfile cut ξ)
    (hLow : ∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1)
    (hHigh : ∀ ξ, 1 < ‖ξ‖ → fixedRadianProfile cut ξ = 0) :
    let W := (freezingWindow outer hOuterCompact Rb).rOut
    ∃ N : ℕ, 16 ≤ N ∧
    ∀ L M Ma : ℝ, 0 ≤ L → 0 ≤ Ma →
    ∃ A : ℝ, 0 ≤ A ∧
    ∀ ℓ₀ ℓ : ℝ, ℓ₀ ≤ 1 → 0 < ℓ → ℓ ≤ ℓ₀ →
    ∀ (H : ℝ) (Mamp Mlow Mtail Mreg MK Mlower : ℝ≥0),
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
        (amp : E → E → E → ℂ) (hAmp : CompactRadianTwoPointOrderOne amp W W)
        (directions : RadianOrdinaryDirectionalAmplitudeBounds amp)
        (ampBudget : RadianFiniteDirectionalAmplitudeBudget amp N Mamp)
        (lowBudget : RadianAmplitudeLowFrequencyJetBudget H amp Mlow)
        (hH : 1 ≤ H)
        (tail : RadianOrderZeroSymbolTail H (fun x ξ => amp x x ξ - (a x ξ : ℂ)))
        (tailBudget : RadianFiniteSymbolBudgetOn {ξ | H < ‖ξ‖} (fun x ξ => amp x x ξ - (a x ξ : ℂ)) Mtail)
        (regBudget : RawPrincipalLowFrequencyJetBudget Rb cut H a Mreg)
        (K : E → E → ℂ) (hK : ContDiff ℝ 1 (uncurry K))
        (hKSupport : ∀ x y, x ∉ closedBall (0 : E) W ∨ y ∉ closedBall (0 : E) W → K x y = 0)
        (kernelBudget : CompactKernelC1Budget K MK)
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
        (T : SymmetricTrilinearAction (RealEnergyField J))
        (T₀ : E → SymmetricTrilinearAction (RealEnergyField J))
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
  intro W
  refine ⟨radianAmplitudeRemainderBudgetOrder, by unfold radianAmplitudeRemainderBudgetOrder; omega, ?_⟩
  intro L M Ma hL hMa
  obtain ⟨A, hA, localEstimate⟩ :=
    exists_symmetric_action_freezing_at_gap_budget (J := J)
      R L M Ma hR hL hMa cut hCut hEven hLow hHigh U hU
  refine ⟨A, hA, ?_⟩
  intro ℓ₀ ℓ hℓ₀ hℓ hℓle H Mamp Mlow Mtail Mreg MK Mlower
  by_cases hThreshold : 1 ≤ H
  case neg =>
    refine ⟨0, le_rfl, ?_⟩
    intros
    exact (hThreshold (by assumption)).elim
  have hW : 0 < W := (freezingWindow outer hOuterCompact Rb).rOut_pos
  let P := W + 3
  let ρ : ContDiffBump (0 : E) := ⟨W+1, W+2, by linarith, by linarith⟩
  have hP : 0 < P := by dsimp only [P]; linarith
  have hWP : W < P := by dsimp only [P]; linarith
  have hρSupport : tsupport (ρ : E → ℝ) ⊆ ball (0 : E) P := by
    rw [ρ.tsupport_eq]
    exact closedBall_subset_ball (by change W+2 < W+3; linarith)
  have hρOne (x : E) (hx : x ∈ closedBall (0 : E) W) : ρ x = 1 :=
    ρ.one_of_mem_closedBall ((closedBall_subset_closedBall (by change W ≤ W+1; linarith)) hx)
  have outside (ξ : E) (hξ : H < ‖ξ‖) := hHigh ξ (hThreshold.trans_lt hξ)
  obtain ⟨Ca, hCa, amplitudeGap⟩ := exists_compact_radian_amplitude_diagonal_difference_W13_uniform
    P W W hP hWP ρ ρ.contDiff hρSupport hρOne Mamp Mamp.2
  obtain ⟨Blo, hBlo, diagonalBudget⟩ := exists_radian_diagonal_low_frequency_budget H Mlow
  obtain ⟨Breg, hBreg, regularize⟩ :=
    exists_regularized_principal_low_budget_of_raw_jets Rb H cut hLow Mreg Mreg.2
  obtain ⟨Cf, hCf, diagonalGap⟩ := exists_classical_local_left_homogeneous_difference_W13_uniform
    P W H W hP hWP ρ ρ.contDiff hρSupport hρOne cut hCut hLow outside Ma hMa
    Blo Breg Mtail MK hBlo hBreg Mtail.2 MK.2
  obtain ⟨D, hD, estimate⟩ := localEstimate P W hP hWP ρ ρ.contDiff hρSupport hρOne
    ℓ hℓ (hℓle.trans hℓ₀) (Ca+Cf) (ENNReal.add_lt_top.mpr ⟨hCa,hCf⟩)
    Mlower ENNReal.coe_lt_top
  refine ⟨D, hD, ?_⟩
  intro C hSmooth hCompact hSymm hGrad hValue a haSmooth haSupport hOdd hHom hMaBudget
    amp hAmp directions ampBudget lowBudget _ tail tailBudget regBudget K hK hKSupport kernelBudget
    κ hκBound hκLimit B representation hReal C₀ C₁ lowerBudget T T₀ hDiag hFrozenDiag
  have haComparison (x ξ : E) (hx : x ∉ closedBall (0 : E) W) : a x ξ = 0 :=
    haSupport x ξ (fun hy => hx (closedBall_subset_closedBall (freezingWindow_bounds outer hOuterCompact Rb).2 hy))
  let BRep := fun u => energyProduct outer (B (energyProduct outer u))
  have hRep (u : SchwartzMap E ℂ) : (BRep u : E → ℂ) =
      sandwichedScalarTest outer (fun w => (B w : E → ℂ)) u := by
    funext x
    simp [BRep, energyProduct_apply, sandwichedScalarTest]
  have action : (fun u => (BRep u : E → ℂ)) = compactRadianAmplitudeTestAction amp W W hAmp K := by
    apply compact_radian_amplitude_test_eq_of_pairing_limit amp W W hAmp K W hK hKSupport κ hκBound hκLimit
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
  let actual := compactRadianAmplitudeTestAction amp W W hAmp K
  let diagonal := classicalLocalLeftAction (fun x ξ => amp x x ξ) K
  let principal := radianLeftQuantization (fun x ξ => (a x ξ : ℂ))
  have diagonalData : ClassicalRadianLeftData (fun x ξ => amp x x ξ) a W H :=
    ⟨compact_radian_amplitude_diagonal_smooth amp W W hAmp, haSmooth,
      fun x ξ => hAmp.outputSupport x x ξ, haComparison, tail⟩
  have leftGap : SchwartzOrderZeroJetBound (fun u => (BRep u : E → ℂ) - principal u) (Ca+Cf) (Ca+Cf) := by
    have split : (fun u => (BRep u : E → ℂ) - principal u) =
        fun u => (actual u - diagonal u) + (diagonal u - principal u) := by
      funext u
      rw [congrFun action u]
      dsimp only [actual]
      abel
    rw [split]
    exact schwartz_order_zero_jet_bound_add _ _ Ca Ca Cf Cf
      (amplitudeGap amp hAmp directions ampBudget K)
      (diagonalGap _ a diagonalData ha hHom budget (diagonalBudget amp hAmp.jointSmooth lowBudget)
        (regularize a haSmooth haSupport regBudget) tailBudget K hK hKSupport kernelBudget)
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
  exact estimate C hSmooth hCompact hSymm hGrad hValue C₀ C₁ lowerBudget T T₀ hDiag hFrozenDiag
    a hRealSmooth haComparison hOdd hHom hMaBudget B BRep leftGap hLocal hReal

/-- Each fixed-window instance of the qualitative P2 interfaces admits all
six numerical budgets. Their existence is separate from uniformity on the
class defined by any prescribed values of those budgets. -/
theorem exists_fixed_window_freezing_budgets {J : Type} [Fintype J]
    (N : ℕ) (W Rb H : ℝ) (cut : SchwartzMap E ℂ)
    (hLow : ∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1)
    (amp : E → E → E → ℂ) (hAmp : CompactRadianTwoPointOrderOne amp W W)
    (directions : RadianOrdinaryDirectionalAmplitudeBounds amp)
    (a : E → E → ℝ)
    (ha : ContDiffOn ℝ ∞ (fun p : E × E => (a p.1 p.2 : ℂ)) radianPuncturedSymbolDomain)
    (tail : RadianOrderZeroSymbolTail H (fun x ξ => amp x x ξ - (a x ξ : ℂ)))
    (K : E → E → ℂ) (hK : ContDiff ℝ 1 (uncurry K))
    (hKSupport : ∀ x y, x ∉ closedBall (0 : E) W ∨ y ∉ closedBall (0 : E) W → K x y = 0)
    (C₀ : J × J × J → SchwartzMap E ℂ) (C₁ : Index × J × J × J → SchwartzMap E ℂ) :
    ∃ Mamp Mlow Mtail Mreg MK Mlower : ℝ≥0,
      RadianFiniteDirectionalAmplitudeBudget amp N Mamp ∧
      RadianAmplitudeLowFrequencyJetBudget H amp Mlow ∧
      RadianFiniteSymbolBudgetOn {ξ | H < ‖ξ‖} (fun x ξ => amp x x ξ - (a x ξ : ℂ)) Mtail ∧
      RawPrincipalLowFrequencyJetBudget Rb cut H a Mreg ∧ CompactKernelC1Budget K MK ∧
      lowerCubicCoefficientSeminorm C₀ C₁ ≤ (Mlower : ℝ≥0∞) := by
  obtain ⟨A, hA, ampBound⟩ := exists_finite_directional_amplitude_budget amp directions N
  obtain ⟨L, hL, lowBound⟩ := exists_amplitude_low_frequency_jet_budget amp W W H hAmp
  obtain ⟨T, hT, tailBound⟩ := tail.exists_finite_budget
  obtain ⟨P, hP, principal⟩ := exists_raw_principal_low_frequency_jet_budget Rb H cut hLow a ha
  obtain ⟨S, hS, kernel⟩ := exists_compact_kernel_c1_budget W K hK hKSupport
  refine ⟨⟨A,hA⟩, ⟨L,hL⟩, ⟨T,hT⟩, ⟨P,hP⟩, ⟨S,hS⟩, (lowerCubicCoefficientSeminorm C₀ C₁).toNNReal,
    ampBound, lowBound, tailBound, principal, kernel, ?_⟩
  rw [ENNReal.coe_toNNReal (lowerCubicCoefficientSeminorm_lt_top C₀ C₁).ne]

end AnalysisFormalization.A03
