module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! # Vanishing squared energy for finite sums -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Fourier

open MeasureTheory Filter
open scoped Topology BigOperators

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}

set_option maxHeartbeats 800000 in
theorem finite_energy_tendsto_zero
    {G : ℕ → ι → α → ℂ} {a : ℕ → ι → ℂ}
    (hGm : ∀ n i, AEStronglyMeasurable (G n i) μ)
    (hGi : ∀ n i, Integrable (fun x => ‖G n i x‖^2) μ)
    (ha : ∀ n i, ‖a n i‖ ≤ 1)
    (hGt : ∀ i, Tendsto (fun n => ∫ x, ‖G n i x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖∑ i, a n i * G n i x‖^2 ∂μ) atTop (𝓝 0) := by
  classical
  let E (n : ℕ) (x : α) := ∑ i, ‖G n i x‖^2
  have pointwise (n : ℕ) (x : α) :
      ‖∑ i, a n i * G n i x‖^2 ≤ (Fintype.card ι : ℝ) * E n x := by
    have triangle : ‖∑ i, a n i * G n i x‖ ≤ ∑ i, ‖G n i x‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (ha n i) (norm_nonneg _)).trans_eq (one_mul _)
    have cauchySchwarz := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : ι => (1 : ℝ)) (fun i => ‖G n i x‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at cauchySchwarz
    exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr
      triangle).trans cauchySchwarz
  have majorant (n : ℕ) : Integrable (fun x => (Fintype.card ι : ℝ) * E n x) μ :=
    (integrable_finsetSum _ (fun i _ => hGi n i)).const_mul _
  have energyIntegrable (n : ℕ) : Integrable (fun x => ‖∑ i, a n i * G n i x‖^2) μ := by
    have measurable : AEStronglyMeasurable (fun x => ∑ i, a n i * G n i x) μ :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ (fun i _ => (hGm n i).const_mul (a n i))
    refine (majorant n).mono' (measurable.norm.pow 2) ?_
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using pointwise n x
  have limit : Tendsto (fun n => ∫ x, (Fintype.card ι : ℝ) * E n x ∂μ) atTop (𝓝 0) := by
    have sumLimit := (tendsto_finsetSum Finset.univ (fun i _ => hGt i)).const_mul
      (Fintype.card ι : ℝ)
    simpa only [E, integral_const_mul, integral_finsetSum _ (fun i _ => hGi _ i),
      Finset.sum_const_zero, mul_zero] using sumLimit
  exact squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun n => integral_mono (energyIntegrable n) (majorant n) (pointwise n)) limit

end AnalysisFormalization.Fourier
