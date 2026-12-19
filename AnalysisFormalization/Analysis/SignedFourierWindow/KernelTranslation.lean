module

public import AnalysisFormalization.Analysis.SignedFourierWindow.ShiftedTail
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

/-! # An L¹ bound for the translation of a Schwartz kernel -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Metric

private theorem derivative_decay (φ : SchwartzMap Space ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z, (1+‖z‖)^5 * ‖fderiv ℝ φ z‖ ≤ A := by
  let ψ := SchwartzMap.fderivCLM ℝ Space ℂ φ
  let A := (2:ℝ)^5 * (Finset.Iic ((5,0) : ℕ × ℕ)).sup (fun i => SchwartzMap.seminorm ℝ i.1 i.2) ψ
  have bound (z : Space) : (1+‖z‖)^5 * ‖fderiv ℝ φ z‖ ≤ A := by
    simpa [A, ψ, SchwartzMap.fderivCLM_apply] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (5,0)) (k := 5) (n := 0) le_rfl le_rfl ψ z
  exact ⟨A, (norm_nonneg _).trans (by simpa using bound 0), bound⟩

private theorem local_difference (φ : SchwartzMap Space ℂ) (A : ℝ)
    (h : ∀ z, (1+‖z‖)^5 * ‖fderiv ℝ φ z‖ ≤ A) (b z : Space) (hb : ‖b‖ ≤ 1) :
    ‖φ (z-b) - φ z‖ ≤ (32*A/(1+‖z‖)^5)*‖b‖ := by
  have derivative (w : Space) (hw : w ∈ closedBall z 1) :
      ‖fderiv ℝ φ w‖ ≤ 32*A/(1+‖z‖)^5 := by
    have distance : ‖w-z‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hw
    have triangle : ‖z‖ ≤ ‖w‖ + ‖w-z‖ := by simpa using norm_sub_le w (w-z)
    have comparison : 1+‖z‖ ≤ 2*(1+‖w‖) := by linarith [norm_nonneg w]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ ‖fderiv ℝ φ w‖ * (2*(1+‖w‖))^5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) comparison _) (norm_nonneg _)
      _ = 32*((1+‖w‖)^5 * ‖fderiv ℝ φ w‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h w) (by norm_num)
  have inside : z-b ∈ closedBall z 1 := by simpa [mem_closedBall, dist_eq_norm] using hb
  have mean := (convex_closedBall z 1).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => φ.differentiable w) derivative (mem_closedBall_self (by norm_num : (0:ℝ)≤1)) inside
  simpa using mean

theorem schwartz_translation_L1 (φ : SchwartzMap Space ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Space, ‖b‖ ≤ 1 →
      (∫ z : Space, ‖φ (z-b) - φ z‖) ≤ C*‖b‖ := by
  obtain ⟨A, hA, decay⟩ := derivative_decay φ
  let weight (z : Space) := ((1+‖z‖)^5)⁻¹
  have integrable_weight : Integrable weight := by
    have dimension : (Module.finrank ℝ Space : ℝ) < (5:ℝ) := by
      rw [show Module.finrank ℝ Space = 4 from finrank_euclideanSpace_fin]
      norm_num
    have integrable := integrable_one_add_norm (μ := (volume : Measure Space)) dimension
    convert integrable using 1
    ext z
    simp [weight, Real.rpow_neg (by positivity : 0 ≤ 1+‖z‖)]
  have weight_nonnegative : 0 ≤ ∫ z, weight z := integral_nonneg (fun z => by dsimp [weight]; positivity)
  refine ⟨32*A*(∫ z,weight z), by positivity, ?_⟩
  intro b hb
  have translated : Integrable (fun z : Space => φ (z-b)) := by
    simp only [sub_eq_add_neg]
    exact ((measurePreserving_add_right (volume : Measure Space) (-b)).integrable_comp_emb
      (Homeomorph.addRight (-b)).measurableEmbedding (g := (φ : Space → ℂ))).2 φ.integrable
  have majorant (z : Space) : ‖φ (z-b)-φ z‖ ≤ (32*A*‖b‖) * weight z := by
    exact (local_difference φ A decay b z hb).trans_eq (by dsimp [weight]; ring)
  calc
    _ ≤ ∫ z, (32*A*‖b‖) * weight z :=
      integral_mono (translated.sub φ.integrable).norm (integrable_weight.const_mul _) majorant
    _ = _ := by rw [integral_const_mul]; ring

end AnalysisFormalization.Analysis.SignedFourierWindow
