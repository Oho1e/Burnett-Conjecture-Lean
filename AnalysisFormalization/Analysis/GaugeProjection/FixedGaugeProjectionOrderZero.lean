module

public import AnalysisFormalization.Analysis.GaugeProjection.GaugeProjectionTemperate

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.P01

open Filter Metric
open AnalysisFormalization.A02.FrequencySplit (E)
open AnalysisFormalization.Analysis.ProjectiveNullCaps (weighted_iteratedFDeriv_le_of_unitSphere)
open scoped ContDiff Topology

/-- Each actual regularized component of the four-dimensional projection
has the full weighted order-zero bounds. -/
theorem regularizedGaugeProjectionSymbol_orderZero_weighted (a b c d : Fin 4) :
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : E,
      (max 1 ‖ξ‖) ^ n * ‖iteratedFDeriv ℝ n (regularizedGaugeProjectionSymbol a b c d) ξ‖ ≤ C := by
  intro n
  have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hScale (t : ℝ) (ht : t ≠ 0) (ξ : E) :
      gaugeProjectionSymbol a b c d (t • ξ) = gaugeProjectionSymbol a b c d ξ := by
    rcases lt_or_gt_of_ne ht with hNeg | hPos
    · rw [show t • ξ = -((-t) • ξ) by simp, gaugeProjectionSymbol_even]
      exact gaugeProjectionSymbol_scale a b c d (-t) (neg_pos.mpr hNeg) ξ
    · exact gaugeProjectionSymbol_scale a b c d t hPos ξ
  let U : Set E := {ξ | ξ ≠ 0}
  have hU : IsOpen U := isOpen_ne
  have hSmooth : ContDiffOn ℝ ∞ (gaugeProjectionSymbol a b c d) U :=
    gaugeProjectionSymbol_contDiffOn a b c d
  have hContinuous : ContinuousOn (iteratedFDeriv ℝ n (gaugeProjectionSymbol a b c d)) U :=
    (hSmooth.continuousOn_iteratedFDerivWithin hn hU.uniqueDiffOn).congr
      (fun ξ hξ => (iteratedFDerivWithin_of_isOpen n hU hξ).symm)
  have hSphere : sphere (0 : E) 1 ⊆ U := by
    intro ξ hξ hZero
    simpa [hZero] using mem_sphere_zero_iff_norm.mp hξ
  obtain ⟨C₁, hUnitBound⟩ :=
    (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn (hContinuous.mono hSphere)
  have hC₁ (ξ : E) (hξ : ‖ξ‖ = 1) : ‖iteratedFDeriv ℝ n (gaugeProjectionSymbol a b c d) ξ‖ ≤ C₁ :=
    hUnitBound ξ (mem_sphere_zero_iff_norm.mpr hξ)
  have hCont := (regularizedGaugeProjectionSymbol_contDiff a b c d).continuous_iteratedFDeriv hn
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : E) 3).exists_bound_of_continuousOn hCont.continuousOn
  refine ⟨max 0 (max ((3 : ℝ)^n * C₀) C₁), le_max_left _ _, ?_⟩
  intro ξ
  by_cases hξ : ‖ξ‖ ≤ 3
  · have hMax : max (1 : ℝ) ‖ξ‖ ≤ 3 := max_le (by norm_num) hξ
    calc
      _ ≤ (3 : ℝ)^n * C₀ := mul_le_mul
        (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hMax n)
        (hC₀ ξ (mem_closedBall_zero_iff.mpr hξ)) (norm_nonneg _) (by positivity)
      _ ≤ _ := (le_max_left _ _).trans (le_max_right _ _)
  · have hNear : ∀ᶠ y in 𝓝 ξ, (2 : ℝ) < ‖y‖ :=
      (continuous_norm.tendsto ξ).eventually (Ioi_mem_nhds (lt_trans (by norm_num) (lt_of_not_ge hξ)))
    have hEq : regularizedGaugeProjectionSymbol a b c d =ᶠ[𝓝 ξ] gaugeProjectionSymbol a b c d :=
      hNear.mono fun y hy => regularizedGaugeProjectionSymbol_high a b c d hy.le
    have hξ₀ : ξ ≠ 0 := by
      intro h
      simp [h] at hξ
    have hOne : 1 ≤ ‖ξ‖ := by linarith only [lt_of_not_ge hξ]
    rw [max_eq_right hOne, (hEq.iteratedFDeriv ℝ n).eq_of_nhds]
    exact (weighted_iteratedFDeriv_le_of_unitSphere hSmooth hScale hC₁ hξ₀).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end AnalysisFormalization.P01
