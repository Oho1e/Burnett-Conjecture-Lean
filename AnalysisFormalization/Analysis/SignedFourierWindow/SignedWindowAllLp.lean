module

public import AnalysisFormalization.Analysis.SignedFourierWindow.WindowReflection
public import AnalysisFormalization.Analysis.SignedFourierWindow.KernelBilinearDual

@[expose] public section

/-! # Strong signed-window bounds on the full range of finite exponents -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal (Space)
open FourierTransform MeasureTheory
open scoped ENNReal

/-- A uniform bound for the finite, modulated kernels at each exponent `1 < p < ∞`. -/
theorem signed_window_all_Lp (a : SchwartzMap Space ℂ) (ha : HasCompactSupport (a : Space → ℂ))
    (cut : ∀ ξ, a ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2) (p : ℝ) (hp : 1 < p) :
    ∃ V : ℝ≥0∞, V < ⊤ ∧ ∀ t : ℝ, 0 < t → ∀ (q : Space) (I : Finset ℕ) (c : ℕ → ℂ),
      (∀ k, ‖c k‖ ≤ 1) → ∀ f : Space → ℂ, MemLp f (ENNReal.ofReal p) volume →
      let K := finiteWindowKernel ((fourierCLE ℂ (SchwartzMap Space ℂ)).symm a) t q I c
      eLpNorm (kernelApply K f) (ENNReal.ofReal p) volume ≤
        (V * ENNReal.ofReal (1 + ‖q‖)) * eLpNorm f (ENNReal.ofReal p) volume := by
  have shift_ge_one (q : Space) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + ‖q‖) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
      (show (1 : ℝ) ≤ 1 + ‖q‖ by linarith [norm_nonneg q])
  have shift_power (q : Space) (r : ℝ) (hr : 1 ≤ r) :
      (ENNReal.ofReal (1 + ‖q‖)) ^ (1 / r) ≤ ENNReal.ofReal (1 + ‖q‖) := by
    simpa only [div_one, ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le (shift_ge_one q)
      (one_div_le_one_div_of_le zero_lt_one hr)
  rcases lt_trichotomy p 2 with below | rfl | above
  · obtain ⟨V, finite, bound⟩ := signed_window_lower_Lp a ha cut p hp below
    refine ⟨V, finite, ?_⟩
    intro t ht q I c hc f hf
    exact (bound t ht q I c hc f hf).trans
      (mul_le_mul_left (mul_le_mul_right (shift_power q p hp.le) V) _)
  · let B := 2 * SchwartzMap.seminorm ℝ 0 0 a
    have hB : 0 ≤ B := mul_nonneg (by norm_num) (apply_nonneg _ _)
    obtain ⟨_, _, test⟩ := signed_window_operator_estimates a ha cut
    refine ⟨ENNReal.ofReal B, ENNReal.ofReal_lt_top, ?_⟩
    intro t ht q I c hc f hf
    let φ := (fourierCLE ℂ (SchwartzMap Space ℂ)).symm a
    obtain ⟨_, _, h2, _⟩ := finite_kernel_regular φ t ht q I c
    have f2 : MemLp f 2 volume := by simpa using hf
    have bound := kernelApply_L2_extension _ h2 B hB (test t ht q I c hc).2 f f2
    have scale : ENNReal.ofReal B ≤ ENNReal.ofReal B * ENNReal.ofReal (1 + ‖q‖) := by
      simpa only [mul_one] using mul_le_mul_right (shift_ge_one q) (ENNReal.ofReal B)
    simpa [φ] using bound.trans (mul_le_mul_left scale _)
  · let r := p / (p - 1)
    have den : 0 < p - 1 := by linarith
    have hr : 1 < r := (lt_div_iff₀ den).mpr (by linarith)
    have hr2 : r < 2 := (div_lt_iff₀ den).mpr (by linarith)
    obtain ⟨V, finite, bound⟩ := reflected_window_lower_Lp a ha cut r hr hr2
    refine ⟨V, finite, ?_⟩
    intro t ht q I c hc f hf
    let φ := (fourierCLE ℂ (SchwartzMap Space ℂ)).symm a
    let K := finiteWindowKernel φ t q I c
    obtain ⟨hK, integrable_K, _, D, hD⟩ := finite_kernel_regular φ t ht q I c
    have dual := kernelLp_of_reflected_conjugate K hK integrable_K D hD p above
      (V * (ENNReal.ofReal (1 + ‖q‖)) ^ (1 / r)) (bound t ht q I c hc) f hf
    exact dual.trans (mul_le_mul_left (mul_le_mul_right (shift_power q r hr.le) V) _)

end AnalysisFormalization.Analysis.SignedFourierWindow
