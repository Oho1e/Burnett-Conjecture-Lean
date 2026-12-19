module

public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonFiniteKernel
public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonWeakType

@[expose] public section

/-! # A uniform weak type bound for signed finite window sums -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal (Space)
open FourierTransform MeasureTheory
open scoped NNReal ENNReal

/-- Finite dyadic window sums satisfy a weak (1,1) bound with at most linear growth in the shift. -/
theorem signed_window_weak_one (a : SchwartzMap Space ℂ) (ha : HasCompactSupport (a : Space → ℂ))
    (cut : ∀ ξ, a ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2) :
    ∃ U : ℝ≥0∞, U < ⊤ ∧ ∀ (t : ℝ), 0 < t → ∀ (q : Space) (I : Finset ℕ) (c : ℕ → ℂ),
      (∀ k, ‖c k‖ ≤ 1) → ∀ (f : Space → ℂ), Integrable f → ∀ (level : ℝ≥0), 0 < level →
      let K := finiteWindowKernel ((fourierCLE ℂ (SchwartzMap Space ℂ)).symm a) t q I c
      (level : ℝ≥0∞) * volume {x | (level : ℝ≥0∞) < ‖kernelApply K f x‖ₑ} ≤
        (U * ENNReal.ofReal (1 + ‖q‖)) * ∫⁻ y, ‖f y‖ₑ := by
  obtain ⟨C, hC, estimates⟩ := signed_window_operator_estimates a ha cut
  let B := 2 * SchwartzMap.seminorm ℝ 0 0 a
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (apply_nonneg _ _)
  let P : ℝ≥0∞ := 4096 + 768 * (ENNReal.ofReal B) ^ 2
  let U := 2 * (P + 2 * ENNReal.ofReal C)
  have finite : U < ⊤ := by
    dsimp only [U, P]
    finiteness
  refine ⟨U, finite, ?_⟩
  intro t ht q I c hc f hf level hl
  let φ := (fourierCLE ℂ (SchwartzMap Space ℂ)).symm a
  let K := finiteWindowKernel φ t q I c
  obtain ⟨continuous_K, integrable_K, square_K, D, bound_K⟩ := finite_kernel_regular φ t ht q I c
  obtain ⟨hormander, test⟩ := estimates t ht q I c hc
  let g := hf.aestronglyMeasurable.mk f
  have hg : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have representative : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have convolution (x : Space) : kernelApply K f x = kernelApply K g x :=
    integral_congr_ae (representative.mono fun y hy => congrArg (fun z => K (x - y) * z) hy)
  have mass : (∫⁻ y, ‖g y‖ₑ) = ∫⁻ y, ‖f y‖ₑ :=
    lintegral_congr_ae (representative.symm.fun_comp (fun z => ‖z‖ₑ))
  let J := ENNReal.ofReal (1 + ‖q‖)
  have one_le_J : 1 ≤ J := by
    simpa only [J, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
      (show (1 : ℝ) ≤ 1 + ‖q‖ by linarith [norm_nonneg q])
  have coefficient : 2 * (P + 2 * ENNReal.ofReal (C * (1 + ‖q‖))) ≤ U * J := by
    rw [ENNReal.ofReal_mul hC]
    change 2 * (P + 2 * (ENNReal.ofReal C * J)) ≤ (2 * (P + 2 * ENNReal.ofReal C)) * J
    have enlarge : P ≤ P * J := by
      simpa only [mul_one] using mul_le_mul_right one_le_J P
    calc
      _ ≤ 2 * (P * J + 2 * (ENNReal.ofReal C * J)) :=
        mul_le_mul_right (add_le_add enlarge le_rfl) _
      _ = _ := by ring
  have weak := kernel_weak_type K continuous_K square_K D bound_K B hB test _
    (kernel_hormander_enorm K integrable_K _ hormander) g hg (hf.congr representative) level hl
  rw [mass] at weak
  change (level : ℝ≥0∞) * volume {x | (level : ℝ≥0∞) < ‖kernelApply K f x‖ₑ} ≤ _
  simp_rw [convolution]
  exact weak.trans (mul_le_mul_left coefficient _)

end AnalysisFormalization.Analysis.SignedFourierWindow
