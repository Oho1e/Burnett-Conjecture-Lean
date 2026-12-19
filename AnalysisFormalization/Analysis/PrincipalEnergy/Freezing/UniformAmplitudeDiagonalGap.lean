module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformAmplitudeRemainder
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformClassicalOrderZero

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A03

open MeasureTheory Metric Set AnalysisFormalization.A02.FrequencySplit
open scoped ContDiff ENNReal

private theorem radian_diagonal_amplitude_symbol_growth (A : E → E → E → ℂ) (Rx Ry : ℝ)
    (h : CompactRadianTwoPointOrderOne A Rx Ry) :
    RadianLeftSymbolGrowth (fun x ξ => A x x ξ) := by
  obtain ⟨D,D0,b⟩ := h.orderOneInputDeriv 0
  intro x
  have c : Continuous (fun ξ : E => A x x ξ) :=
    ((compact_radian_amplitude_diagonal_smooth A Rx Ry h).continuous.comp
      (continuous_const.prodMk continuous_id))
  refine ⟨c.measurable,D,D0,fun ξ => ?_⟩
  simpa only [norm_iteratedFDeriv_zero] using b x x ξ

/-- The actual amplitude action minus its diagonal left action satisfies a single
W¹,³ estimate for all amplitudes in the prescribed finite directional budget.
The common kernel cancels from this particular difference. -/
theorem exists_compact_radian_amplitude_diagonal_difference_W13_uniform
    (P Rx Ry : ℝ) (hP : 0 < P) (hRP : Rx < P)
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hS : tsupport ρ ⊆ ball (0 : E) P)
    (hOne : ∀ x ∈ closedBall (0 : E) Rx, ρ x = 1) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (amp : E → E → E → ℂ) (h : CompactRadianTwoPointOrderOne amp Rx Ry),
      RadianOrdinaryDirectionalAmplitudeBounds amp →
      RadianFiniteDirectionalAmplitudeBudget amp radianAmplitudeRemainderBudgetOrder M →
      ∀ K : E → E → ℂ, SchwartzOrderZeroJetBound (fun u => compactRadianAmplitudeTestAction amp Rx Ry h K u -
        classicalLocalLeftAction (fun x ξ => amp x x ξ) K u) C C := by
  obtain ⟨S, hS₀, jets⟩ := exists_compact_radian_amplitude_remainder_budget Ry M hM
  obtain ⟨C, hC, left⟩ := exists_radian_classical_order_zero_left_W13_uniform P Rx hP hRP ρ hρ hS hOne S hS₀
  refine ⟨C, hC, ?_⟩
  intro amp h directions budget K
  let b := compactRadianReducedAmplitudeSymbol amp Rx Ry h
  let d (x ξ : E) := amp x x ξ
  let r (x ξ : E) := b x ξ - d x ξ
  have scaled := compact_radian_scaled_order_one_of_directional amp Rx Ry h directions
  have rS : RadianOrderZeroSymbolSeminorms r := compact_radian_two_point_left_diagonal_remainder_order_zero amp Rx Ry scaled
  have supp (x ξ : E) (outside : x ∉ closedBall (0 : E) Rx) : r x ξ = 0 := by
    have z : b x ξ = 0 := compact_radian_two_point_amplitude_reduced_support amp Rx Ry h x ξ outside
    simp only [r, d, z, h.outputSupport x x ξ outside, sub_self]
  have rG : RadianLeftSymbolGrowth r := radian_left_symbol_growth_of_order_zero r rS
  have dG : RadianLeftSymbolGrowth d := radian_diagonal_amplitude_symbol_growth amp Rx Ry h
  have split : (fun x ξ => r x ξ + d x ξ) = b := funext fun x => funext fun ξ => sub_add_cancel _ _
  have eq : (fun u => compactRadianAmplitudeTestAction amp Rx Ry h K u - classicalLocalLeftAction d K u) =
      radianLeftQuantization r := by
    funext u
    have sum := radian_left_quantization_add_actual r d rG dG u
    rw [split] at sum
    change (radianLeftQuantization b u + compactKernelAction K u) -
      (radianLeftQuantization d u + compactKernelAction K u) = _
    rw [sum]
    abel
  exact eq.symm ▸ left r supp rS (jets amp Rx h directions budget)

end AnalysisFormalization.A03
