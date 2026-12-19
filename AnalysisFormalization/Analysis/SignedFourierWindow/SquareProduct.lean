module

public import AnalysisFormalization.Analysis.SignedFourierWindow.AnnularSquareLp

@[expose] public section

/-! # Products of finite families of annular windows -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal (Space)
open MeasureTheory Finset
open scoped ENNReal

/-- Cauchy–Schwarz over the scale index for coefficients in the unit disk. -/
theorem band_product_point {n : ℕ} (u v c : Fin n → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ‖∑ i, c i * u i * v i‖ ≤ Real.sqrt (vectorEnergy u) * Real.sqrt (vectorEnergy v) := by
  calc
    _ ≤ ∑ i, ‖c i * u i * v i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hc i)) (norm_nonneg _)
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

private theorem measurable_annular_convolution (a : SchwartzMap Space ℂ) (t : ℝ) (q : Space) (k : ℕ)
    (f : Space → ℂ) (hf : AEStronglyMeasurable f volume) :
    Measurable (kernelApply (annularKernel a t q k) f) := by
  refine kernelApply_measurable_ae _ ?_ _ hf
  unfold annularKernel shiftedSpatialKernel
  fun_prop

theorem measurable_annularSquare {n : ℕ} (e : Fin n ↪ ℕ) (a : SchwartzMap Space ℂ)
    (t : ℝ) (q : Space) (f : Space → ℂ) (hf : AEStronglyMeasurable f volume) :
    Measurable (annularSquare e a t q f) :=
  Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ =>
    (measurable_annular_convolution a t q (e i) f hf).norm.pow_const 2)

/-- A product bound for two finite annular families with independent scale selections. -/
theorem annular_product_Lp (a b : SchwartzMap Space ℂ) (ha : HasCompactSupport (a : Space → ℂ))
    (hb : HasCompactSupport (b : Space → ℂ)) (ca : ∀ ξ, a ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2)
    (cb : ∀ ξ, b ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2) (p s r : ℝ) (hp : 1 < p) (hs : 1 < s)
    [ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal s) (ENNReal.ofReal r)] :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (t d : ℝ), 0 < t → 0 < d → ∀ (q v : Space) (n : ℕ) (e j : Fin n ↪ ℕ)
      (c : Fin n → ℂ), (∀ i, ‖c i‖ ≤ 1) → ∀ (f g : Space → ℂ), MemLp f (ENNReal.ofReal p) volume →
      MemLp g (ENNReal.ofReal s) volume →
      eLpNorm (fun x => ∑ i, c i * kernelApply (annularKernel a t q (e i)) f x *
        kernelApply (annularKernel b d v (j i)) g x) (ENNReal.ofReal r) volume ≤
        (C * ENNReal.ofReal (1 + ‖q‖) * ENNReal.ofReal (1 + ‖v‖)) *
          eLpNorm f (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal s) volume := by
  obtain ⟨U, finite_U, bound_U⟩ := annular_square_all_Lp a ha ca p hp
  obtain ⟨V, finite_V, bound_V⟩ := annular_square_all_Lp b hb cb s hs
  refine ⟨U * V, ENNReal.mul_lt_top finite_U finite_V, ?_⟩
  intro t d ht hd q v n e j c hc f g hf hg
  let u (i : Fin n) := kernelApply (annularKernel a t q (e i)) f
  let w (i : Fin n) := kernelApply (annularKernel b d v (j i)) g
  let F := annularSquare e a t q f
  let G := annularSquare j b d v g
  have mF := measurable_annularSquare e a t q f hf.aestronglyMeasurable
  have mG := measurable_annularSquare j b d v g hg.aestronglyMeasurable
  have sum_meas : Measurable (fun x => ∑ i, c i * u i x * w i x) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (measurable_const.mul
      (measurable_annular_convolution a t q (e i) f hf.aestronglyMeasurable)).mul
        (measurable_annular_convolution b d v (j i) g hg.aestronglyMeasurable)
  calc
    _ ≤ eLpNorm (F • G) (ENNReal.ofReal r) volume := by
      refine eLpNorm_mono sum_meas.aestronglyMeasurable fun x => ?_
      change ‖∑ i, c i * u i x * w i x‖ ≤ ‖F x * G x‖
      rw [Real.norm_of_nonneg (show 0 ≤ F x * G x from mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      exact band_product_point (fun i => u i x) (fun i => w i x) c hc
    _ ≤ eLpNorm F (ENNReal.ofReal p) volume * eLpNorm G (ENNReal.ofReal s) volume :=
      eLpNorm_smul_le_mul_eLpNorm mF.aestronglyMeasurable mG.aestronglyMeasurable
    _ ≤ ((U * ENNReal.ofReal (1 + ‖q‖)) * eLpNorm f (ENNReal.ofReal p) volume) *
        ((V * ENNReal.ofReal (1 + ‖v‖)) * eLpNorm g (ENNReal.ofReal s) volume) :=
      (mul_le_mul_left (bound_U t ht q n e f hf) _).trans (mul_le_mul_right (bound_V d hd v n j g hg) _)
    _ = _ := by ac_rfl

end AnalysisFormalization.Analysis.SignedFourierWindow
