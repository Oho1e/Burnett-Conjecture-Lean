module

public import AnalysisFormalization.Analysis.SignedFourierWindow.SquareProduct
public import AnalysisFormalization.Analysis.SignedFourierWindow.FiniteLowWindow

@[expose] public section

/-! # Summed trilinear products of two annular and one low-pass window families -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal (Space)
open AnalysisFormalization.Analysis.ShiftedFourierWindow (shiftedWindowOperator shiftedWindow_continuous)
open Finset MeasureTheory
open scoped NNReal ENNReal

private theorem three_point {n : ℕ} (u v : Fin n → ℂ) (w : Fin n → Space → ℂ) (x : Space) :
    (∑ i, ‖u i‖ * ‖v i‖ * ‖w i x‖) ≤
      Real.sqrt (vectorEnergy u) * Real.sqrt (vectorEnergy v) * finiteAmplitude w x := by
  have component (i : Fin n) : ‖w i x‖ ≤ finiteAmplitude w x := by
    exact_mod_cast (le_sup (f := fun i => ‖w i x‖₊) (mem_univ i))
  calc
    _ ≤ ∑ i, ‖u i‖ * ‖v i‖ * finiteAmplitude w x := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (component i) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (∑ i, ‖u i‖ * ‖v i‖) * finiteAmplitude w x := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (NNReal.coe_nonneg _)

/-- The windows may use independently selected scales in each of the three families. -/
theorem two_annular_one_low (a b d : SchwartzMap Space ℂ) (ha : HasCompactSupport (a : Space → ℂ))
    (hb : HasCompactSupport (b : Space → ℂ)) (ca : ∀ ξ, a ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2)
    (cb : ∀ ξ, b ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2) (p s z : ℝ) (hp : 1 < p) (hs : 1 < s) (hz : 1 < z)
    (m : ℝ≥0∞) [ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal s) m]
    [ENNReal.HolderTriple m (ENNReal.ofReal z) 1] :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (t u : ℝ), 0 < t → 0 < u → ∀ (q v l : Space) (n : ℕ) (e j : Fin n ↪ ℕ)
      (sc : Fin n → ℝ), (∀ i, 0 < sc i) → ∀ (f g : Space → ℂ) (h : SchwartzMap Space ℂ),
      MemLp f (ENNReal.ofReal p) volume → MemLp g (ENNReal.ofReal s) volume →
      (∫⁻ x, ENNReal.ofReal (∑ i, ‖kernelApply (annularKernel a t q (e i)) f x‖ *
        ‖kernelApply (annularKernel b u v (j i)) g x‖ * ‖shiftedWindowOperator d h (sc i) l x‖)) ≤
      (C * ENNReal.ofReal (1 + ‖q‖) * ENNReal.ofReal (1 + ‖v‖) * ENNReal.ofReal ((1 + ‖l‖) ^ 5)) *
        eLpNorm f (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal s) volume *
        eLpNorm (h : Space → ℂ) (ENNReal.ofReal z) volume := by
  obtain ⟨A, finite_A, bound_A⟩ := annular_square_all_Lp a ha ca p hp
  obtain ⟨B, finite_B, bound_B⟩ := annular_square_all_Lp b hb cb s hs
  obtain ⟨D, finite_D, bound_D⟩ := finite_low_window_Lp d z hz
  refine ⟨A * B * D, ENNReal.mul_lt_top (ENNReal.mul_lt_top finite_A finite_B) finite_D, ?_⟩
  intro t u ht hu q v l n e j sc hsc f g h hf hg
  let F := annularSquare e a t q f
  let G := annularSquare j b u v g
  let w (i : Fin n) := shiftedWindowOperator d h (sc i) l
  let H := finiteAmplitude w
  have mF := measurable_annularSquare e a t q f hf.aestronglyMeasurable
  have mG := measurable_annularSquare j b u v g hg.aestronglyMeasurable
  have mH : Measurable H :=
    measurable_finiteAmplitude w (fun i => (shiftedWindow_continuous _ _ _ (hsc i) _).measurable)
  have pred : AEStronglyMeasurable ((F * G) • H) (volume : Measure Space) :=
    ((mF.mul mG).smul mH).aestronglyMeasurable
  have nonnegative (x : Space) : 0 ≤ (F x * G x) * H x :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (NNReal.coe_nonneg _)
  have pair_bound : eLpNorm (F * G) m volume ≤
      eLpNorm F (ENNReal.ofReal p) volume * eLpNorm G (ENNReal.ofReal s) volume :=
    eLpNorm_smul_le_mul_eLpNorm mF.aestronglyMeasurable mG.aestronglyMeasurable
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal ((F x * G x) * H x) := lintegral_mono fun x => ENNReal.ofReal_le_ofReal
      (three_point (fun i => kernelApply (annularKernel a t q (e i)) f x)
        (fun i => kernelApply (annularKernel b u v (j i)) g x) w x)
    _ = eLpNorm ((F * G) • H) 1 volume := by
      rw [eLpNorm_one_eq_lintegral_eNorm pred]
      exact lintegral_congr fun x => (Real.eNorm_eq_ofReal (nonnegative x)).symm
    _ ≤ eLpNorm (F * G) m volume * eLpNorm H (ENNReal.ofReal z) volume :=
      eLpNorm_smul_le_mul_eLpNorm (mF.mul mG).aestronglyMeasurable mH.aestronglyMeasurable
    _ ≤ (eLpNorm F (ENNReal.ofReal p) volume * eLpNorm G (ENNReal.ofReal s) volume) *
        eLpNorm H (ENNReal.ofReal z) volume := mul_le_mul_left pair_bound _
    _ ≤ _ := by
      have components := (mul_le_mul_left (bound_A t ht q n e f hf) _).trans
        (mul_le_mul_right (bound_B u hu v n j g hg) _)
      refine ((mul_le_mul_left components _).trans (mul_le_mul_right (bound_D h l n sc hsc) _)).trans_eq ?_
      ac_rfl

end AnalysisFormalization.Analysis.SignedFourierWindow
