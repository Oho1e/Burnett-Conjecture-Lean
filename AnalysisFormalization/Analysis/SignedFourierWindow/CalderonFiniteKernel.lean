module

public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonCancellation

@[expose] public section

/-! # Regularity of a fixed finite window kernel -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Finset
open scoped ENNReal

theorem finite_kernel_regular (φ : SchwartzMap Space ℂ) (t : ℝ) (ht : 0<t) (q : Space)
    (I : Finset ℕ) (c : ℕ → ℂ) :
    let K := finiteWindowKernel φ t q I c
    Continuous K ∧ Integrable K ∧ MemLp K 2 volume ∧ ∃ D : ℝ, ∀ z, ‖K z‖ ≤ D := by
  let scale (k : ℕ) := (2:ℝ)^k*t
  let K := finiteWindowKernel φ t q I c
  let D := ∑ k ∈ I, ‖c k‖ * (‖(scale k ^ 4)⁻¹‖ * SchwartzMap.seminorm ℝ 0 0 φ)
  have scale_pos (k : ℕ) : 0<scale k := mul_pos (by positivity) ht
  have continuous_K : Continuous K := by
    change Continuous (fun z : Space => ∑ k ∈ I, c k * shiftedSpatialKernel φ (scale k) q z)
    unfold shiftedSpatialKernel
    fun_prop
  have integrable_K : Integrable K := integrable_finsetSum I (fun k _ =>
    (shiftedSpatialKernel_integrable φ (scale_pos k) q).const_mul (c k))
  have uniform (z : Space) : ‖K z‖ ≤ D := by
    refine (norm_sum_le I _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul, shiftedSpatialKernel, norm_smul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ φ _) (norm_nonneg _)) (norm_nonneg _)
  have square_integrable : Integrable (fun z => ‖K z‖^2) := by
    refine (integrable_K.norm.const_mul D).mono' (continuous_K.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (uniform z) (norm_nonneg _)
  exact ⟨continuous_K, integrable_K, (memLp_two_iff_integrable_sq_norm continuous_K.aestronglyMeasurable).mpr
    square_integrable, D, uniform⟩

end AnalysisFormalization.Analysis.SignedFourierWindow
