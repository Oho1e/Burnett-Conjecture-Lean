module

public import AnalysisFormalization.Analysis.SignedFourierWindow.PhysicalDifferences
public import AnalysisFormalization.Analysis.SignedFourierWindow.DyadicDifferences

@[expose] public section

/-! # The integral Hörmander bound for finitely many annular windows -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Finset
open scoped BigOperators

theorem dyadic_kernel_hormander (φ : SchwartzMap Space ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0<t → ∀ (q h : Space) (I : Finset ℕ) (c : ℕ → ℂ), (∀ k, ‖c k‖ ≤ 1) →
      (∫ z in {z : Space | 2*‖h‖ ≤ ‖z‖},
        ‖(∑ k ∈ I, c k * shiftedSpatialKernel φ ((2:ℝ)^k*t) q (z-h)) -
          (∑ k ∈ I, c k * shiftedSpatialKernel φ ((2:ℝ)^k*t) q z)‖) ≤ C*(1+‖q‖) := by
  obtain ⟨L, hL, large_scale⟩ := large_scale_difference φ
  let M := ∫ z : Space, ‖z‖*‖φ z‖
  let P := ∫ z : Space, ‖φ z‖
  have hM : 0≤M := integral_nonneg fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hP : 0≤P := integral_nonneg fun z => norm_nonneg _
  let A := L+2*(M+P)
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨4*A, by positivity, ?_⟩
  intro t ht q h I c hc
  by_cases hzero : h = 0
  · subst h
    simp only [sub_zero, sub_self, norm_zero, integral_zero]
    positivity
  have positive : 0 < ‖h‖ := norm_pos_iff.mpr hzero
  let r (k : ℕ) := (2:ℝ)^k*t
  let S := {z : Space | 2*‖h‖ ≤ ‖z‖}
  let B (k : ℕ) := shiftedSpatialKernel φ (r k) q
  let D := A*(1+‖q‖)
  let difference (k : ℕ) (z : Space) := B k (z-h)-B k z
  have rpos (k : ℕ) : 0 < r k := mul_pos (by positivity) ht
  have hD : 0 ≤ D := mul_nonneg hA (by positivity)
  have uniform_large : L ≤ D := by
    dsimp only [D, A]
    nlinarith [norm_nonneg q, mul_nonneg hA (norm_nonneg q)]
  have uniform_small : 2*(M+‖q‖*P) ≤ D := by
    dsimp only [D, A]
    nlinarith [mul_nonneg hL (norm_nonneg q), mul_nonneg hM (norm_nonneg q)]
  have integrable_difference (k : ℕ) : Integrable (difference k) := by
    have base : Integrable (B k) := shiftedSpatialKernel_integrable φ (rpos k) q
    have shifted : Integrable (fun z : Space => B k (z-h)) := by
      simp only [sub_eq_add_neg]
      exact ((measurePreserving_add_right (volume : Measure Space) (-h)).integrable_comp_emb
        (Homeomorph.addRight (-h)).measurableEmbedding (g := B k)).2 base
    exact shifted.sub base
  have one_scale (k : ℕ) : (∫ z in S, ‖difference k z‖) ≤ D * min (r k/‖h‖) (‖h‖/r k) := by
    by_cases hk : r k ≤ ‖h‖
    · rw [min_eq_left (((div_le_one positive).mpr hk).trans ((one_le_div (rpos k)).mpr hk))]
      calc
        _ ≤ 2*(r k/‖h‖)*(M+‖q‖*P) := exterior_difference_tail φ (r k) (rpos k) q h positive
        _ = (2*(M+‖q‖*P))*(r k/‖h‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right uniform_small (div_nonneg (rpos k).le positive.le)
    · have ge := le_of_not_ge hk
      rw [min_eq_right (((div_le_one (rpos k)).mpr ge).trans ((one_le_div positive).mpr ge))]
      calc
        _ ≤ ∫ z : Space, ‖difference k z‖ := setIntegral_le_integral (integrable_difference k).norm
          (Filter.Eventually.of_forall fun z => norm_nonneg _)
        _ ≤ L * (‖h‖/r k) := large_scale (r k) q h (rpos k) ge
        _ ≤ _ := mul_le_mul_of_nonneg_right uniform_large (div_nonneg positive.le (rpos k).le)
  let weighted (k : ℕ) (z : Space) := c k * difference k z
  have integrable_weighted (k : ℕ) : Integrable (weighted k) := (integrable_difference k).const_mul _
  have pointwise (z : Space) : ‖∑ k ∈ I, weighted k z‖ ≤ ∑ k ∈ I, ‖difference k z‖ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro k _
    change ‖c k * difference k z‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc k)
  have sum_eq (z : Space) : (∑ k ∈ I, c k * B k (z-h)) - (∑ k ∈ I, c k * B k z) =
      ∑ k ∈ I, weighted k z := by
    rw [← sum_sub_distrib]
    simp only [weighted, difference, mul_sub]
  change (∫ z in S, ‖(∑ k ∈ I, c k * B k (z-h)) - (∑ k ∈ I, c k * B k z)‖) ≤ _
  simp_rw [sum_eq]
  calc
    _ ≤ ∫ z in S, ∑ k ∈ I, ‖difference k z‖ := integral_mono
      (integrable_finsetSum I (fun k _ => integrable_weighted k)).norm.integrableOn
      (integrable_finsetSum I (fun k _ => (integrable_difference k).norm)).integrableOn pointwise
    _ = ∑ k ∈ I, ∫ z in S, ‖difference k z‖ :=
      integral_finsetSum _ (fun k _ => (integrable_difference k).norm.integrableOn)
    _ ≤ ∑ k ∈ I, D * min (r k/‖h‖) (‖h‖/r k) := sum_le_sum (fun k _ => one_scale k)
    _ ≤ D*4 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (dyadic_difference_sum I t ‖h‖ ht positive) hD
    _ = _ := by dsimp only [D]; ring

end AnalysisFormalization.Analysis.SignedFourierWindow
