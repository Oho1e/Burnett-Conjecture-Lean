module

public import AnalysisFormalization.Analysis.SignedFourierWindow.SignedWindowWeak
public import AnalysisFormalization.Analysis.SignedFourierWindow.InterpolationMoment
public import AnalysisFormalization.Analysis.SignedFourierWindow.KernelLpExhaustion

@[expose] public section

/-! # Strong signed-window estimates for exponents between one and two -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal (Space)
open FourierTransform MeasureTheory
open scoped NNReal ENNReal

/-- Uniform strong bounds for the specified finite, modulated annular convolutions. -/
theorem signed_window_lower_Lp (a : SchwartzMap Space ℂ) (ha : HasCompactSupport (a : Space → ℂ))
    (cut : ∀ ξ, a ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2) (p : ℝ) (hp : 1 < p) (hp2 : p < 2) :
    ∃ V : ℝ≥0∞, V < ⊤ ∧ ∀ t : ℝ, 0 < t → ∀ (q : Space) (I : Finset ℕ) (c : ℕ → ℂ),
      (∀ k, ‖c k‖ ≤ 1) → ∀ f : Space → ℂ, MemLp f (ENNReal.ofReal p) volume →
      let K := finiteWindowKernel ((fourierCLE ℂ (SchwartzMap Space ℂ)).symm a) t q I c
      eLpNorm (kernelApply K f) (ENNReal.ofReal p) volume ≤
        (V * (ENNReal.ofReal (1 + ‖q‖)) ^ (1 / p)) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨W, hW, weak⟩ := signed_window_weak_one a ha cut
  obtain ⟨_, _, test⟩ := signed_window_operator_estimates a ha cut
  let B := 2 * SchwartzMap.seminorm ℝ 0 0 a
  let P := ENNReal.ofReal ((2 : ℝ) ^ p * p)
  let X := W * ENNReal.ofReal (p - 1)⁻¹
  let Y := (ENNReal.ofReal B) ^ 2 * ENNReal.ofReal (2 - p)⁻¹
  let V := (P * (X + Y)) ^ (1 / p)
  have hp0 : 0 < p := by linarith
  have reciprocal_nonnegative : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have finite_V : V < ⊤ := by
    apply ENNReal.rpow_lt_top_of_nonneg reciprocal_nonnegative
    dsimp only [P, X, Y]
    finiteness
  refine ⟨V, finite_V, ?_⟩
  intro t ht q I c hc f hf
  let φ := (fourierCLE ℂ (SchwartzMap Space ℂ)).symm a
  let K := finiteWindowKernel φ t q I c
  let J := ENNReal.ofReal (1 + ‖q‖)
  have shift_ge_one : 1 ≤ J := by
    simpa only [J, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
      (show (1 : ℝ) ≤ 1 + ‖q‖ by linarith [norm_nonneg q])
  obtain ⟨hK, hi, h2, D, hD⟩ := finite_kernel_regular φ t ht q I c
  have weak_real (h : Space → ℂ) (hh : Integrable h) (z : ℝ) (hz : 0 < z) :
      ENNReal.ofReal z * volume {x | z < ‖kernelApply K h x‖} ≤ (W * J) * ∫⁻ x, ‖h x‖ₑ := by
    have bound := weak t ht q I c hc h hh z.toNNReal (Real.toNNReal_pos.mpr hz)
    change ENNReal.ofReal z * volume {x | ENNReal.ofReal z < ‖kernelApply K h x‖ₑ} ≤ _ at bound
    have level_set :
        {x | ENNReal.ofReal z < ‖kernelApply K h x‖ₑ} = {x | z < ‖kernelApply K h x‖} := by
      ext x
      simp only [Set.mem_ofPred_eq, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hz.le]
    rwa [level_set] at bound
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (apply_nonneg _ _)
  have strong := kernelApply_L2_extension K h2 B hB (test t ht q I c hc).2
  have coefficient : P * ((W * J) * ENNReal.ofReal (p - 1)⁻¹ + Y) ≤ (P * (X + Y)) * J := by
    have enlarge : Y ≤ Y * J := by
      simpa only [mul_one] using mul_le_mul_right shift_ge_one Y
    calc
      _ ≤ P * ((W * J) * ENNReal.ofReal (p - 1)⁻¹ + Y * J) :=
        mul_le_mul_right (add_le_add le_rfl enlarge) _
      _ = _ := by
        dsimp only [X]
        ring
  apply kernelLp_exhaustion K hK hi D hD p hp.le _ _ f hf
  intro g hm hgi
  have moments :=
    kernel_interpolation_moment K hK D hD (W * J) (ENNReal.ofReal B) weak_real strong g hm hgi p hp hp2
  have bound := ENNReal.rpow_le_rpow (moments.trans (mul_le_mul_left coefficient _)) reciprocal_nonnegative
  rw [ENNReal.mul_rpow_of_nonneg _ _ reciprocal_nonnegative,
    ENNReal.mul_rpow_of_nonneg (P * (X + Y)) J reciprocal_nonnegative] at bound
  have exponent_ne_zero := (ENNReal.ofReal_pos.mpr hp0).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal exponent_ne_zero ENNReal.ofReal_ne_top
      (measurable_kernelApply K g hK hm).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal exponent_ne_zero ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  exact bound

end AnalysisFormalization.Analysis.SignedFourierWindow
