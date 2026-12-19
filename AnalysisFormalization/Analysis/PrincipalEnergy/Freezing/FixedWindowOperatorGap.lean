module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.QuantitativeFixedWindowFreezing

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A03

open Filter Function Metric Set AnalysisFormalization.A02.FrequencySplit
open scoped ContDiff ENNReal NNReal Topology

/-- A uniform order-zero bound for the difference between the sandwiched test and the
principal left quantization. The window and numerical P2 budgets determine the bound
before the symbol, amplitude, kernel, regularizers, and test operator are supplied. -/
theorem exists_fixed_window_operator_gap (Rb : ℝ)
    (outer : SchwartzMap E ℂ) (hc : HasCompactSupport (outer : E → ℂ))
    (cut : SchwartzMap E ℂ) (hCut : ∀ ξ, ((cut ξ).re : ℂ) = cut ξ)
    (hLow : ∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1)
    (hHigh : ∀ ξ, 1 < ‖ξ‖ → fixedRadianProfile cut ξ = 0)
    (Ma : ℝ) (hMa : 0 ≤ Ma) (H : ℝ) (hThreshold : 1 ≤ H)
    (Mamp Mlow Mtail Mreg MK : ℝ≥0) :
    let W := (freezingWindow outer hc Rb).rOut
    ∃ G : ℝ≥0∞, G < ⊤ ∧
      ∀ (a : E → E → ℝ),
        ContDiffOn ℝ ∞ (fun p : E × E => (a p.1 p.2 : ℂ)) radianPuncturedSymbolDomain →
        (∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0) →
        (∀ t : ℝ, 0 < t → ∀ x ξ, a x (t • ξ) = t * a x ξ) →
        PrincipalSymbolJetBudget a Ma →
      ∀ (amp : E → E → E → ℂ), CompactRadianTwoPointOrderOne amp W W →
        RadianOrdinaryDirectionalAmplitudeBounds amp →
        RadianFiniteDirectionalAmplitudeBudget amp radianAmplitudeRemainderBudgetOrder Mamp →
        RadianAmplitudeLowFrequencyJetBudget H amp Mlow →
        RadianOrderZeroSymbolTail H (fun x ξ => amp x x ξ - (a x ξ : ℂ)) →
        RadianFiniteSymbolBudgetOn {ξ | H < ‖ξ‖} (fun x ξ => amp x x ξ - (a x ξ : ℂ)) Mtail →
        RawPrincipalLowFrequencyJetBudget Rb cut H a Mreg →
      ∀ (K : E → E → ℂ), ContDiff ℝ 1 (uncurry K) →
        (∀ x y, x ∉ closedBall (0 : E) W ∨ y ∉ closedBall (0 : E) W → K x y = 0) →
        CompactKernelC1Budget K MK →
      ∀ (κ : ℕ → SchwartzMap E ℂ), (∀ n ξ, ‖κ n ξ‖ ≤ 1) →
        (∀ ξ, Tendsto (fun n => κ n ξ) atTop (𝓝 1)) →
      ∀ (B : SchwartzMap E ℂ → SchwartzMap E ℂ),
        (∀ u v : SchwartzMap E ℂ,
          Tendsto (fun n => weylLebesguePairing (radianTwoPointCutoffAction amp (κ n) u) v) atTop
            (𝓝 (weylLebesguePairing
              (sandwichedScalarTest outer (fun w => (B w : E → ℂ)) u - compactKernelAction K u) v))) →
        SchwartzOrderZeroJetBound (fun u => sandwichedScalarTest outer (fun w => (B w : E → ℂ)) u -
          radianLeftQuantization (fun x ξ => (a x ξ : ℂ)) u) G G := by
  intro W
  have hW : 0 < W := (freezingWindow outer hc Rb).rOut_pos
  let P := W + 3
  let ρ : ContDiffBump (0 : E) := ⟨W + 1, W + 2, by linarith, by linarith⟩
  have hP : 0 < P := by dsimp only [P]; linarith
  have hWP : W < P := by dsimp only [P]; linarith
  have hρSupport : tsupport (ρ : E → ℝ) ⊆ ball (0 : E) P := by
    rw [ρ.tsupport_eq]
    exact closedBall_subset_ball (by change W + 2 < W + 3; linarith)
  have hρOne (x : E) (hx : x ∈ closedBall (0 : E) W) : ρ x = 1 :=
    ρ.one_of_mem_closedBall ((closedBall_subset_closedBall (by change W ≤ W + 1; linarith)) hx)
  have outside (ξ : E) (hξ : H < ‖ξ‖) := hHigh ξ (hThreshold.trans_lt hξ)
  obtain ⟨Ca, hCa, amplitudeGap⟩ := exists_compact_radian_amplitude_diagonal_difference_W13_uniform
    P W W hP hWP ρ ρ.contDiff hρSupport hρOne Mamp Mamp.2
  obtain ⟨Blo, hBlo, diagonalBudget⟩ := exists_radian_diagonal_low_frequency_budget H Mlow
  obtain ⟨Breg, hBreg, regularize⟩ :=
    exists_regularized_principal_low_budget_of_raw_jets Rb H cut hLow Mreg Mreg.2
  obtain ⟨Cf, hCf, diagonalGap⟩ := exists_classical_local_left_homogeneous_difference_W13_uniform
    P W H W hP hWP ρ ρ.contDiff hρSupport hρOne cut hCut hLow outside Ma hMa
    Blo Breg Mtail MK hBlo hBreg Mtail.2 MK.2
  refine ⟨Ca + Cf, ENNReal.add_lt_top.mpr ⟨hCa, hCf⟩, ?_⟩
  intro a haSmooth haSupport hHom hMaBudget amp hAmp directions ampBudget lowBudget tail tailBudget
    regBudget K hK hKSupport kernelBudget κ hκBound hκLimit B representation
  have hRealSmooth : ContDiffOn ℝ ∞ (uncurry a) {p : E × E | p.2 ≠ 0} :=
    (Complex.reCLM.contDiff.comp_contDiffOn haSmooth).mono fun p hp => ⟨mem_univ _, hp⟩
  obtain ⟨_, ha, principalBudget, _⟩ :=
    compact_local_principal_symbol_data_of_budget a Rb hRealSmooth haSupport hHom cut hLow hHigh Ma hMaBudget
  have hRbW : Rb ≤ W := (freezingWindow_bounds outer hc Rb).2
  have diagonalData : ClassicalRadianLeftData (fun x ξ => amp x x ξ) a W H :=
    ⟨compact_radian_amplitude_diagonal_smooth amp W W hAmp, haSmooth,
      fun x ξ => hAmp.outputSupport x x ξ,
      fun x ξ hx => haSupport x ξ (fun hy => hx (closedBall_subset_closedBall hRbW hy)), tail⟩
  let Q := sandwichedScalarTest outer (fun w => (B w : E → ℂ))
  have action : Q = compactRadianAmplitudeTestAction amp W W hAmp K :=
    compact_radian_amplitude_test_eq_of_pairing_limit amp W W hAmp K W hK hKSupport κ hκBound hκLimit
      Q (fun u => outer.continuous.mul (B (energyProduct outer u)).continuous) representation
  have diagonalToPrincipal := diagonalGap _ a diagonalData ha hHom principalBudget
    (diagonalBudget amp hAmp.jointSmooth lowBudget) (regularize a haSmooth haSupport regBudget)
    tailBudget K hK hKSupport kernelBudget
  change SchwartzOrderZeroJetBound (fun u => Q u - radianLeftQuantization (fun x ξ => (a x ξ : ℂ)) u) _ _
  rw [action]
  simpa only [sub_add_sub_cancel] using schwartz_order_zero_jet_bound_add _ _ Ca Ca Cf Cf
    (amplitudeGap amp hAmp directions ampBudget K) diagonalToPrincipal

end AnalysisFormalization.A03
