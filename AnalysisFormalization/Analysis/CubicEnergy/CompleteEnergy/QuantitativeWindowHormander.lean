module

public import AnalysisFormalization.Analysis.CubicEnergy.CompleteEnergy.QuantitativeWindowKernels
public import AnalysisFormalization.Analysis.SignedFourierWindow.HormanderBands
public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonFiniteKernel

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open AnalysisFormalization.Analysis.SignedFourierWindow
open MeasureTheory Metric Finset

private theorem local_difference_bound (φ : SchwartzMap E ℂ) (A : ℝ)
    (h : ∀ z, (1+‖z‖)^5 * ‖fderiv ℝ φ z‖ ≤ A) (b z : E) (hb : ‖b‖ ≤ 1) :
    ‖φ (z-b) - φ z‖ ≤ (32*A/(1+‖z‖)^5)*‖b‖ := by
  have derivative (w : E) (hw : w ∈ closedBall z 1) :
      ‖fderiv ℝ φ w‖ ≤ 32 * A / (1 + ‖z‖)^5 := by
    have dist_le : ‖w - z‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hw
    have triangle : ‖z‖ ≤ ‖w‖ + ‖w - z‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le w (w - z)
    have scale : 1 + ‖z‖ ≤ 2 * (1 + ‖w‖) := by
      linarith only [dist_le, triangle, norm_nonneg w]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ ‖fderiv ℝ φ w‖ * (2 * (1 + ‖w‖))^5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) scale _) (norm_nonneg _)
      _ = 32 * ((1 + ‖w‖)^5 * ‖fderiv ℝ φ w‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h w) (by norm_num)
  have translated : z - b ∈ closedBall z 1 := by simpa [mem_closedBall, dist_eq_norm] using hb
  have estimate := (convex_closedBall z 1).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => φ.differentiable w) derivative (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1)) translated
  simpa using estimate

private theorem translation_L1_bound (φ : SchwartzMap E ℂ) (A : ℝ)
    (h : ∀ z, (1+‖z‖)^5 * ‖fderiv ℝ φ z‖ ≤ A) (b : E) (hb : ‖b‖ ≤ 1) :
    (∫ z : E, ‖φ (z-b) - φ z‖) ≤ (32*A*(∫ z, kernelDecayWeight z))*‖b‖ := by
  have shift : Integrable (fun z : E => φ (z - b)) := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      ((measurePreserving_add_right (volume : Measure E) (-b)).integrable_comp_emb
        (Homeomorph.addRight (-b)).measurableEmbedding).2 φ.integrable
  calc
    _ ≤ ∫ z, (32 * A * ‖b‖) * kernelDecayWeight z :=
      integral_mono (shift.sub φ.integrable).norm (integrable_kernelDecayWeight.const_mul _)
        (fun z => (local_difference_bound φ A h b z hb).trans_eq (by unfold kernelDecayWeight; ring))
    _ = _ := by rw [integral_const_mul]; ring

private theorem unmodulated_difference_integral (φ : SchwartzMap E ℂ) (s : ℝ) (hs : 0<s) (h : E) :
    (∫ z : E, ‖shiftedSpatialKernel φ s 0 (z-h) - shiftedSpatialKernel φ s 0 z‖) =
      ∫ z : E, ‖φ (z - s⁻¹ • h) - φ z‖ := by
  let F := fun z : E => ‖φ (z - s⁻¹ • h) - φ z‖
  have factor (z : E) : ‖shiftedSpatialKernel φ s 0 (z - h) - shiftedSpatialKernel φ s 0 z‖ =
      (s^4)⁻¹ * F (s⁻¹ • z) := by
    simp only [shiftedSpatialKernel, add_zero, F, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (pow_pos hs _))]
  simp_rw [factor]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume F hs.le,
    show Module.finrank ℝ E = 4 from finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]

def annularHormanderBound (A : ℝ) : ℝ :=
  4 * (32*A*(∫ z, kernelDecayWeight z) + 2*A)

theorem annularHormanderBound_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ annularHormanderBound A := by
  have weight_nonneg : 0 ≤ ∫ z, kernelDecayWeight z := integral_nonneg kernelDecayWeight_nonneg
  unfold annularHormanderBound
  positivity

/-- The first spatial moment controls the exterior tail at small scales,
and derivative decay controls translation at large scales. -/
theorem unmodulated_window_hormander (φ : SchwartzMap E ℂ) (A : ℝ) (hA : 0 ≤ A)
    (moment : (∫ z, ‖z‖ * ‖φ z‖) ≤ A)
    (deriv : ∀ z, (1+‖z‖)^5 * ‖fderiv ℝ φ z‖ ≤ A)
    (t : ℝ) (ht : 0 < t) (I : Finset ℕ) (h : E) :
    let K := finiteWindowKernel φ t 0 I (fun _ => 1)
    (∫ z in {z : E | 2*‖h‖ ≤ ‖z‖}, ‖K (z-h)-K z‖) ≤ annularHormanderBound A := by
  intro K
  by_cases h_zero : h = 0
  · subst h
    simp only [sub_zero, sub_self, norm_zero, integral_zero]
    exact annularHormanderBound_nonneg hA
  have hpos : 0 < ‖h‖ := norm_pos_iff.mpr h_zero
  let r (k : ℕ) := (2 : ℝ)^k * t
  let S : Set E := {z | 2 * ‖h‖ ≤ ‖z‖}
  let B (k : ℕ) := shiftedSpatialKernel φ (r k) 0
  let Δ (k : ℕ) (z : E) := B k (z - h) - B k z
  let L := 32 * A * (∫ z, kernelDecayWeight z)
  let D := L + 2 * A
  have weight_nonneg : 0 ≤ ∫ z, kernelDecayWeight z := integral_nonneg kernelDecayWeight_nonneg
  have L_nonneg : 0 ≤ L := by unfold L; positivity
  have D_nonneg : 0 ≤ D := add_nonneg L_nonneg (mul_nonneg zero_le_two hA)
  have rpos (k : ℕ) : 0 < r k := mul_pos (by positivity) ht
  have integrableDelta (k : ℕ) : Integrable (Δ k) := by
    have base : Integrable (B k) := shiftedSpatialKernel_integrable φ (rpos k) 0
    have translated : Integrable (fun z : E => B k (z - h)) := by
      simpa only [sub_eq_add_neg, Function.comp_def] using
        ((measurePreserving_add_right (volume : Measure E) (-h)).integrable_comp_emb
          (Homeomorph.addRight (-h)).measurableEmbedding).2 base
    exact translated.sub base
  have single (k : ℕ) : (∫ z in S, ‖Δ k z‖) ≤ D * min (r k / ‖h‖) (‖h‖ / r k) := by
    by_cases small : r k ≤ ‖h‖
    · have ratio_order : r k / ‖h‖ ≤ ‖h‖ / r k :=
        ((div_le_one hpos).mpr small).trans ((one_le_div (rpos k)).mpr small)
      rw [min_eq_left ratio_order]
      have tail := exterior_difference_tail φ (r k) (rpos k) 0 h hpos
      simp only [norm_zero, zero_mul, add_zero] at tail
      refine tail.trans ?_
      rw [mul_right_comm (2 : ℝ) (r k / ‖h‖)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left moment zero_le_two).trans (le_add_of_nonneg_left L_nonneg))
        (div_nonneg (rpos k).le hpos.le)
    · have large : ‖h‖ ≤ r k := le_of_not_ge small
      have scaledNorm : ‖(r k)⁻¹ • h‖ = ‖h‖ / r k := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (rpos k).le), inv_mul_eq_div]
      have translation : (∫ z, ‖Δ k z‖) ≤ L * (‖h‖ / r k) := by
        change (∫ z, ‖shiftedSpatialKernel φ (r k) 0 (z - h) - shiftedSpatialKernel φ (r k) 0 z‖) ≤ _
        rw [unmodulated_difference_integral φ (r k) (rpos k) h, ← scaledNorm]
        exact translation_L1_bound φ A deriv _ (scaledNorm.trans_le ((div_le_one (rpos k)).mpr large))
      have unitRatio := (div_le_one (rpos k)).mpr large
      rw [min_eq_right (unitRatio.trans ((one_le_div hpos).mpr large))]
      exact (setIntegral_le_integral (integrableDelta k).norm
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans
        (translation.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg zero_le_two hA))
          (div_nonneg hpos.le (rpos k).le)))
  change (∫ z in S, ‖(∑ k ∈ I, 1 * B k (z - h)) - (∑ k ∈ I, 1 * B k z)‖) ≤ _
  simp only [one_mul]
  simp_rw [← sum_sub_distrib]
  change (∫ z in S, ‖∑ k ∈ I, Δ k z‖) ≤ _
  calc
    _ ≤ ∫ z in S, ∑ k ∈ I, ‖Δ k z‖ :=
      integral_mono (integrable_finsetSum I (fun k _ => integrableDelta k)).norm.integrableOn
        (integrable_finsetSum I (fun k _ => (integrableDelta k).norm)).integrableOn
        (fun z => norm_sum_le _ _)
    _ = ∑ k ∈ I, ∫ z in S, ‖Δ k z‖ :=
      integral_finsetSum I (fun k _ => (integrableDelta k).norm.integrableOn)
    _ ≤ ∑ k ∈ I, D * min (r k / ‖h‖) (‖h‖ / r k) := sum_le_sum fun k _ => single k
    _ ≤ D * 4 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (dyadic_difference_sum I t ‖h‖ ht hpos) D_nonneg
    _ = _ := by unfold D L annularHormanderBound; ring

end AnalysisFormalization.A02.FrequencySplit
