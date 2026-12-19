module

public import AnalysisFormalization.Analysis.SignedFourierWindow.SignSquareIntegral
public import AnalysisFormalization.Analysis.SignedFourierWindow.SignWindowSum
public import AnalysisFormalization.Analysis.SignedFourierWindow.SignedWindowAllLp

@[expose] public section

/-! # The upper square-function bound for finite families of annular windows -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal (Space)
open AnalysisFormalization.Analysis.ShiftedFourierWindow (shiftedWindowOperator shifted_window_physical)
open FourierTransform MeasureTheory Finset
open scoped ENNReal

private theorem norm_power (f : Space → ℂ) (hf : AEStronglyMeasurable f volume) (p : ℝ) (hp : 0 < p) :
    (eLpNorm f (ENNReal.ofReal p) volume) ^ p = ∫⁻ x, ‖f x‖ₑ ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- The upper square bound is uniform over every finite list of distinct dyadic scales. -/
theorem annular_square_all_Lp (a : SchwartzMap Space ℂ) (ha : HasCompactSupport (a : Space → ℂ))
    (cut : ∀ ξ, a ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2) (p : ℝ) (hp : 1 < p) :
    ∃ V : ℝ≥0∞, V < ⊤ ∧ ∀ (t : ℝ), 0 < t → ∀ (q : Space) (n : ℕ) (e : Fin n ↪ ℕ)
      (f : Space → ℂ), MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (annularSquare e a t q f) (ENNReal.ofReal p) volume ≤
        (V * ENNReal.ofReal (1 + ‖q‖)) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, finite_C, bound⟩ := signed_window_all_Lp a ha cut p hp
  let H := ENNReal.ofReal (24 * 2 ^ p)
  have hp0 : 0 < p := by linarith
  have reciprocal_nonnegative : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have finite_H : H ^ (1 / p) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg reciprocal_nonnegative ENNReal.ofReal_ne_top
  refine ⟨H ^ (1 / p) * C, ENNReal.mul_lt_top finite_H finite_C, ?_⟩
  intro t ht q n e f hf
  let v (i : Fin n) := kernelApply (annularKernel a t q (e i)) f
  let J := ENNReal.ofReal (1 + ‖q‖)
  let N := eLpNorm f (ENNReal.ofReal p) volume
  have measurable_v (i : Fin n) : Measurable (v i) := by
    apply kernelApply_measurable_ae _ _ _ hf.aestronglyMeasurable
    unfold annularKernel shiftedSpatialKernel
    fun_prop
  have measurable_square : Measurable (annularSquare e a t q f) := by
    unfold annularSquare vectorEnergy
    exact Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun i _ => (measurable_v i).norm.pow_const 2)
  have signs (s : Fin n → Bool) : (∫⁻ x, ‖signedVector (fun i => v i x) s‖ₑ ^ p) ≤
      ((C * J) * N) ^ p := by
    obtain ⟨c, hc, expansion⟩ := window_sign_expansion e s a t ht q p hp.le f hf
    let φ := (fourierCLE ℂ (SchwartzMap Space ℂ)).symm a
    let K := finiteWindowKernel φ t q (univ.map e) c
    have continuous_K : Continuous K := (finite_kernel_regular φ t ht q (univ.map e) c).1
    have meas : Measurable (kernelApply K f) :=
      kernelApply_measurable_ae K continuous_K f hf.aestronglyMeasurable
    have eq (x : Space) : signedVector (fun i => v i x) s = kernelApply K f x := expansion x
    simp_rw [eq]
    rw [← norm_power (kernelApply K f) meas.aestronglyMeasurable p hp0]
    exact ENNReal.rpow_le_rpow (bound t ht q _ c hc f hf) hp0.le
  have integral_bound := square_integral_from_signs v measurable_v p hp0 _ signs
  have square_power (x : Space) : ENNReal.ofReal (Real.sqrt (vectorEnergy (fun i => v i x)) ^ p) =
      ‖annularSquare e a t q f x‖ₑ ^ p := by
    dsimp only [annularSquare, v]
    rw [← ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp0.le, ← ofReal_norm,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  simp_rw [square_power] at integral_bound
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      measurable_square.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  have bound_root := ENNReal.rpow_le_rpow integral_bound reciprocal_nonnegative
  rw [ENNReal.mul_rpow_of_nonneg _ _ reciprocal_nonnegative, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at bound_root
  exact bound_root.trans_eq (by
    dsimp only [H, J, N]
    ac_rfl)

/-- On Schwartz input the square uses the physical representative of each modulated window. -/
theorem annular_square_fourier {n : ℕ} (e : Fin n ↪ ℕ) (a f : SchwartzMap Space ℂ)
    (t : ℝ) (ht : 0 < t) (q x : Space) :
    annularSquare e a t q f x =
      Real.sqrt (∑ i, ‖shiftedWindowOperator a f ((2 : ℝ) ^ e i * t) q x‖ ^ 2) := by
  unfold annularSquare vectorEnergy
  apply congrArg Real.sqrt
  refine sum_congr rfl fun i _ => ?_
  rw [shifted_window_physical a f _ (mul_pos (by positivity) ht)]
  rfl

end AnalysisFormalization.Analysis.SignedFourierWindow
