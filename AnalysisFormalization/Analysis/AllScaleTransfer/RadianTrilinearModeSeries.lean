module

public import AnalysisFormalization.Analysis.AllScaleTransfer.RadianTrilinearChange
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! # Trilinear Fourier pairings of summably bounded symbol expansions -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A05

open Filter MeasureTheory
open AnalysisFormalization.A02.FrequencySplit (E Joint radianWeight tau)
open AnalysisFormalization.Analysis.CapFourier (radianTrilinearForm radianTrilinearWeight
  integrable_radianTrilinearWeight_of_bounded)

theorem radianTrilinearForm_hasSum_of_symbol_expansion {ι : Type*} [Countable ι]
    (F : ι → Joint → ℂ) (m : Joint → ℂ) (b : ι → ℝ)
    (hf : ∀ i, AEStronglyMeasurable (F i) volume)
    (hb : Summable b) (hbound : ∀ i p, ‖F i p‖ ≤ b i)
    (hsum : ∀ᵐ p ∂(volume : Measure Joint), HasSum (fun i => F i p) (m p))
    (f g h : SchwartzMap E ℂ) :
    HasSum (fun i => radianTrilinearForm (F i) f g h) (radianTrilinearForm m f g h) := by
  let K := radianWeight (fun _ => 1) f g h
  have constant_weight : radianTrilinearWeight (fun _ => (1 : ℂ)) f g h = K := by
    funext p
    exact one_mul (K p)
  have integrable_weight : Integrable K := by
    rw [← constant_weight]
    exact integrable_radianTrilinearWeight_of_bounded (fun _ => (1 : ℂ))
      aestronglyMeasurable_const 1 (fun _ => norm_one.le) f g h
  have integrated_majorant : Integrable (fun p : Joint => ∑' i, b i * ‖K p‖) := by
    simp_rw [hb.tsum_mul_right]
    exact integrable_weight.norm.const_mul _
  have integrated : HasSum (fun i => ∫ p, F i p * K p) (∫ p, m p * K p) := by
    refine hasSum_integral_of_dominated_convergence (fun i p => b i * ‖K p‖)
      (fun i => (hf i).mul integrable_weight.aestronglyMeasurable) ?_
      (Eventually.of_forall fun p => hb.mul_right ‖K p‖) integrated_majorant ?_
    · intro i
      filter_upwards with p
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound i p) (norm_nonneg _)
    · filter_upwards [hsum] with p hp
      exact hp.mul_right (K p)
  exact integrated.const_smul ((tau ^ 8)⁻¹ : ℝ)

end AnalysisFormalization.A05
