module

public import AnalysisFormalization.Analysis.SignedFourierWindow.SignedWindowLowerLp

@[expose] public section

/-! # Reflection of finite signed window kernels -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal (Space)
open FourierTransform MeasureTheory Finset
open scoped FourierTransform ENNReal

def reflectedWindow (a : SchwartzMap Space ℂ) : SchwartzMap Space ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := Space)) a

/-- Reflect the window and negate the shift while preserving the coefficients. -/
theorem reflected_window_kernel (a : SchwartzMap Space ℂ) (t : ℝ) (q : Space) (I : Finset ℕ)
    (c : ℕ → ℂ) (z : Space) :
    finiteWindowKernel ((fourierCLE ℂ (SchwartzMap Space ℂ)).symm (reflectedWindow a)) t (-q) I c z =
      finiteWindowKernel ((fourierCLE ℂ (SchwartzMap Space ℂ)).symm a) t q I c (-z) := by
  have inverse (v : Space) : (fourierCLE ℂ (SchwartzMap Space ℂ)).symm (reflectedWindow a) v =
      (fourierCLE ℂ (SchwartzMap Space ℂ)).symm a (-v) := by
    change ((𝓕⁻ (reflectedWindow a) : SchwartzMap Space ℂ) : Space → ℂ) v =
      ((𝓕⁻ a : SchwartzMap Space ℂ) : Space → ℂ) (-v)
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe]
    exact Real.fourierInv_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) (a : Space → ℂ) v
  unfold finiteWindowKernel shiftedSpatialKernel
  refine sum_congr rfl fun k _ => ?_
  rw [inverse]
  simp only [smul_neg, neg_add_rev, neg_neg, add_comm q]

theorem reflected_window_lower_Lp (a : SchwartzMap Space ℂ) (ha : HasCompactSupport (a : Space → ℂ))
    (cut : ∀ ξ, a ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2) (p : ℝ) (hp : 1 < p) (hp2 : p < 2) :
    ∃ V : ℝ≥0∞, V < ⊤ ∧ ∀ t : ℝ, 0 < t → ∀ (q : Space) (I : Finset ℕ) (c : ℕ → ℂ),
      (∀ k, ‖c k‖ ≤ 1) → ∀ f : Space → ℂ, MemLp f (ENNReal.ofReal p) volume →
      let K := finiteWindowKernel ((fourierCLE ℂ (SchwartzMap Space ℂ)).symm a) t q I c
      eLpNorm (kernelApply (fun z => K (-z)) f) (ENNReal.ofReal p) volume ≤
        (V * (ENNReal.ofReal (1 + ‖q‖)) ^ (1 / p)) * eLpNorm f (ENNReal.ofReal p) volume := by
  let b := reflectedWindow a
  have hb : HasCompactSupport (b : Space → ℂ) :=
    ha.comp_homeomorph (LinearIsometryEquiv.neg ℝ (E := Space)).toHomeomorph
  have annulus (ξ : Space) (hξ : b ξ ≠ 0) : 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2 := by
    simpa only [norm_neg] using cut (-ξ) hξ
  obtain ⟨V, finite, bound⟩ := signed_window_lower_Lp b hb annulus p hp hp2
  refine ⟨V, finite, ?_⟩
  intro t ht q I c hc f hf
  have kernel_eq := funext (reflected_window_kernel a t q I c)
  simpa only [b, kernel_eq, norm_neg] using bound t ht (-q) I c hc f hf

end AnalysisFormalization.Analysis.SignedFourierWindow
