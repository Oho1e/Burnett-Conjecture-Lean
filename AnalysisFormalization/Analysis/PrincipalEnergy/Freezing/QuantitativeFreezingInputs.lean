module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.HighFrequencyTailAtOne
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.HighFrequencyTailCoordinates
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.FixedWindowAmplitudeBudgets
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.FixedWindowOperatorGap

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A03

open Filter Function Metric Set AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open scoped ContDiff ENNReal NNReal Topology

structure FreezingAmplitudeInput (amp : E → E → E → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2)
  compactBase : ∃ S : Set (E × E), IsCompact S ∧ ∀ x y ξ, (x,y) ∉ S → amp x y ξ = 0
  estimates : AmplitudePartialEstimates amp

structure FreezingKernelInput (K : E → E → ℂ) : Prop where
  regular : ContDiff ℝ 1 (uncurry K)
  compact : HasCompactSupport (uncurry K)

structure FixedWindowBudgetNumbers where
  amplitude : ℝ≥0
  low : ℝ≥0
  tail : ℝ≥0
  principal : ℝ≥0
  kernel : ℝ≥0
  lower : ℝ≥0

def fixedWindowBudgetNumbersFromPartials (ψ : ContDiffBump (0 : E)) (N : ℕ) (H : ℝ)
    (amp tail principal kernel lower : ℝ≥0) : FixedWindowBudgetNumbers :=
  let full := cutAmplitudeJetFactor ψ N * amp
  let radius : ℝ≥0 := ⟨1 + max H 0, by have := le_max_right H (0 : ℝ); linarith⟩
  let far := windowTailFactor ψ 8 * (4 ^ N * tail)
  ⟨full, full * 2, max far (radius ^ 8 * (full * radius + principal)),
    principal, freezingWindowKernelC1Factor ψ * kernel, lower⟩

theorem fixed_window_symbol_inputs (outer : SchwartzMap E ℂ) (hc : HasCompactSupport (outer : E → ℂ))
    (Rb : ℝ) (cut : SchwartzMap E ℂ) (hLow : ∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1)
    (hHigh : ∀ ξ, 1 < ‖ξ‖ → fixedRadianProfile cut ξ = 0)
    (N : ℕ) (hN : 16 ≤ N) (H : ℝ) (hH : 1 ≤ H) (Mamp Mtail Mreg MK Mlower : ℝ≥0)
    (a : E → E → ℝ)
    (haSmooth : ContDiffOn ℝ ∞ (fun p : E × E => (a p.1 p.2 : ℂ)) radianPuncturedSymbolDomain)
    (haSupport : ∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0)
    (amp : E → E → E → ℂ) (amplitude : FreezingAmplitudeInput amp)
    (fullBudget : AmplitudePartialBudget amp N Mamp)
    (tail : HighFrequencyTailCoordinateEstimates H (fun x ξ => amp x x ξ - (a x ξ : ℂ)))
    (tailBudget : FiniteHighFrequencyTailCoordinateBudget H (fun x ξ => amp x x ξ - (a x ξ : ℂ)) N Mtail)
    (regBudget : RawPrincipalLowFrequencyJetBudget Rb cut H a Mreg) :
    let ψ := freezingWindow outer hc Rb
    let numbers := fixedWindowBudgetNumbersFromPartials ψ N H Mamp Mtail Mreg MK Mlower
    let cropped := freezingWindowAmplitude ψ amp
    let remainder := fun x ξ => cropped x x ξ - (a x ξ : ℂ)
    CompactRadianTwoPointOrderOne cropped ψ.rOut ψ.rOut ∧
      RadianOrdinaryDirectionalAmplitudeBounds cropped ∧
      RadianFiniteDirectionalAmplitudeBudget cropped N numbers.amplitude ∧
      RadianAmplitudeLowFrequencyJetBudget 1 cropped numbers.low ∧
      RadianOrderZeroSymbolTail 1 remainder ∧
      RadianFiniteSymbolBudgetOn {ξ | 1 < ‖ξ‖} remainder numbers.tail ∧
      RawPrincipalLowFrequencyJetBudget Rb cut 1 a numbers.principal := by
  intro ψ numbers cropped remainder
  obtain ⟨compact, directions⟩ := window_amplitude_qualitative ψ amp amplitude.smooth amplitude.estimates
  obtain ⟨directional, low⟩ := window_amplitude_finite_budget ψ amp amplitude.smooth N hN Mamp fullBudget
  have cover : closedBall (0 : E) Rb ⊆ ball 0 ψ.rIn :=
    subset_union_right.trans (freezingWindow_bounds outer hc Rb).1
  have high := window_tail_of_estimates ψ Rb H hH cover amp amplitude.smooth a haSmooth haSupport
    tail.toHighFrequencyTailEstimates
  have highFinite := window_tail_finite_budget ψ Rb H hH cover amp amplitude.smooth a haSmooth
    haSupport N hN _ tailBudget.toFiniteHighFrequencyTailBudget
  let radius : ℝ≥0 := ⟨1+max H 0, by have := le_max_right H (0 : ℝ); linarith⟩
  have below : RadianAmplitudeLowFrequencyJetBudget H cropped (numbers.amplitude * radius : ℝ≥0) := low H
  obtain ⟨atOne, finiteAtOne, regAtOne⟩ := high_frequency_tail_at_one ψ.rOut Rb H cut cropped a
    (windowTailFactor ψ 8 * (4^N * Mtail)) (numbers.amplitude * radius) Mreg hH hLow hHigh
    compact.jointSmooth (fun x ξ => compact.outputSupport x x ξ) haSmooth haSupport high highFinite below regBudget
  refine ⟨compact, directions, directional, ?_, atOne, finiteAtOne, regAtOne⟩
  change RadianAmplitudeLowFrequencyJetBudget 1 cropped ((cutAmplitudeJetFactor ψ N * Mamp : ℝ≥0) * (2:ℝ))
  simpa only [max_eq_left (zero_le_one : (0:ℝ) ≤ 1), one_add_one_eq_two] using low 1

theorem fixed_window_six_freezing_budgets {J : Type} [Fintype J]
    (outer : SchwartzMap E ℂ) (hc : HasCompactSupport (outer : E → ℂ)) (Rb : ℝ) (cut : SchwartzMap E ℂ)
    (hLow : ∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1)
    (hHigh : ∀ ξ, 1 < ‖ξ‖ → fixedRadianProfile cut ξ = 0)
    (N : ℕ) (hN : 16 ≤ N) (H : ℝ) (hH : 1 ≤ H) (Mamp Mtail Mreg MK Mlower : ℝ≥0)
    (a : E → E → ℝ)
    (haSmooth : ContDiffOn ℝ ∞ (fun p : E × E => (a p.1 p.2 : ℂ)) radianPuncturedSymbolDomain)
    (haSupport : ∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0)
    (amp : E → E → E → ℂ) (amplitude : FreezingAmplitudeInput amp)
    (fullBudget : AmplitudePartialBudget amp N Mamp)
    (tail : HighFrequencyTailCoordinateEstimates H (fun x ξ => amp x x ξ - (a x ξ : ℂ)))
    (tailBudget : FiniteHighFrequencyTailCoordinateBudget H (fun x ξ => amp x x ξ - (a x ξ : ℂ)) N Mtail)
    (regBudget : RawPrincipalLowFrequencyJetBudget Rb cut H a Mreg)
    (K : E → E → ℂ) (kernel : FreezingKernelInput K) (kernelBudget : CompactKernelC1Budget K MK)
    (C₀ : J × J × J → SchwartzMap E ℂ) (C₁ : Index × J × J × J → SchwartzMap E ℂ)
    (lowerBudget : lowerCubicCoefficientSeminorm C₀ C₁ ≤ (Mlower : ℝ≥0∞)) :
    let ψ := freezingWindow outer hc Rb
    let numbers := fixedWindowBudgetNumbersFromPartials ψ N H Mamp Mtail Mreg MK Mlower
    let cropped := freezingWindowAmplitude ψ amp
    RadianFiniteDirectionalAmplitudeBudget cropped N numbers.amplitude ∧
      RadianAmplitudeLowFrequencyJetBudget 1 cropped numbers.low ∧
      RadianFiniteSymbolBudgetOn {ξ | 1 < ‖ξ‖} (fun x ξ => cropped x x ξ - (a x ξ : ℂ)) numbers.tail ∧
      RawPrincipalLowFrequencyJetBudget Rb cut 1 a numbers.principal ∧
      CompactKernelC1Budget (freezingWindowKernel ψ K) numbers.kernel ∧
      lowerCubicCoefficientSeminorm C₀ C₁ ≤ (numbers.lower : ℝ≥0∞) := by
  intro ψ numbers cropped
  obtain ⟨_, _, directional, low, _, high, reg⟩ := fixed_window_symbol_inputs outer hc Rb cut hLow hHigh
    N hN H hH Mamp Mtail Mreg MK Mlower a haSmooth haSupport amp amplitude fullBudget tail tailBudget regBudget
  exact ⟨directional, low, high, reg, freezingWindowKernel_c1Budget ψ K kernel.regular kernelBudget, lowerBudget⟩

theorem exists_freezing_operator_gap_of_partials
    (outer : SchwartzMap E ℂ) (hc : HasCompactSupport (outer : E → ℂ)) (Rb : ℝ)
    (cut : SchwartzMap E ℂ) (hCut : ∀ ξ, ((cut ξ).re : ℂ) = cut ξ)
    (hLow : ∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1)
    (hHigh : ∀ ξ, 1 < ‖ξ‖ → fixedRadianProfile cut ξ = 0)
    (Ma : ℝ) (hMa : 0 ≤ Ma) (H : ℝ) (Mamp Mtail Mreg MK : ℝ≥0) :
    ∃ G : ℝ≥0∞, G < ⊤ ∧ ∀ (a : E → E → ℝ),
      ContDiffOn ℝ ∞ (fun p : E × E => (a p.1 p.2 : ℂ)) radianPuncturedSymbolDomain →
      (∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0) →
      (∀ t : ℝ, 0 < t → ∀ x ξ, a x (t • ξ) = t * a x ξ) → PrincipalSymbolJetBudget a Ma →
      ∀ amp : E → E → E → ℂ, FreezingAmplitudeInput amp →
      AmplitudePartialBudget amp radianAmplitudeRemainderBudgetOrder Mamp → 1 ≤ H →
      HighFrequencyTailCoordinateEstimates H (fun x ξ => amp x x ξ - (a x ξ : ℂ)) →
      FiniteHighFrequencyTailCoordinateBudget H (fun x ξ => amp x x ξ - (a x ξ : ℂ)) radianAmplitudeRemainderBudgetOrder Mtail →
      RawPrincipalLowFrequencyJetBudget Rb cut H a Mreg →
      ∀ K : E → E → ℂ, FreezingKernelInput K → CompactKernelC1Budget K MK →
      ∀ κ : ℕ → SchwartzMap E ℂ, (∀ n ξ, ‖κ n ξ‖ ≤ 1) → (∀ ξ, Tendsto (fun n => κ n ξ) atTop (𝓝 1)) →
      ∀ B : SchwartzMap E ℂ → SchwartzMap E ℂ,
      (∀ u v : SchwartzMap E ℂ, Tendsto (fun n => weylLebesguePairing (radianTwoPointCutoffAction amp (κ n) u) v)
        atTop (𝓝 (weylLebesguePairing (sandwichedScalarTest outer (fun w => (B w : E → ℂ)) u - compactKernelAction K u) v))) →
      SchwartzOrderZeroJetBound (fun u => sandwichedScalarTest outer (fun w => (B w : E → ℂ)) u -
        radianLeftQuantization (fun x ξ => (a x ξ : ℂ)) u) G G := by
  let ψ := freezingWindow outer hc Rb
  let N := radianAmplitudeRemainderBudgetOrder
  have order : 16 ≤ N := by dsimp [N,radianAmplitudeRemainderBudgetOrder]; omega
  let numbers := fixedWindowBudgetNumbersFromPartials ψ N H Mamp Mtail Mreg MK 0
  obtain ⟨G, finite, consume⟩ := exists_fixed_window_operator_gap Rb outer hc cut hCut hLow hHigh
    Ma hMa 1 le_rfl numbers.amplitude numbers.low numbers.tail numbers.principal numbers.kernel
  refine ⟨G, finite, ?_⟩
  intro a ha support hom ma amp amplitude fullBudget hH tail tailBudget regBudget K kernel kernelBudget
    κ hκBound hκLimit B representation
  obtain ⟨compact, directions, directional, low, high, far, reg⟩ := fixed_window_symbol_inputs outer hc Rb cut
    hLow hHigh N order H hH Mamp Mtail Mreg MK 0 a ha support amp amplitude fullBudget tail tailBudget regBudget
  exact consume a ha support hom ma _ compact directions directional low high far reg _
    (freezingWindowKernel_contDiff ψ K kernel.regular) (freezingWindowKernel_support ψ K)
    (freezingWindowKernel_c1Budget ψ K kernel.regular kernelBudget) κ hκBound hκLimit B
    (freezingWindow_representation outer hc Rb amp K κ B representation)

end AnalysisFormalization.A03
