module

public import AnalysisFormalization.Analysis.CubicEnergy.CompleteEnergy.MikhlinProfileJet
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open MeasureTheory Finset Metric Set
open scoped ContDiff FourierTransform

/-- For a profile supported in the fixed ball, its frequency derivative masses
control weighted spatial derivatives of its inverse Fourier transform. -/
theorem mikhlin_inverse_profile_decay (k N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : SchwartzMap E ℂ),
    tsupport (a : E → ℂ) ⊆ closedBall (0 : E) 2 → ∀ (B : ℝ), 0 ≤ B →
    (∀ n : ℕ, n ≤ N → (∫ ξ, ‖iteratedFDeriv ℝ n (a : E → ℂ) ξ‖) ≤ B) →
    ∀ x : E, (1+‖x‖)^N * ‖iteratedFDeriv ℝ k (𝓕⁻ (a : E → ℂ)) x‖ ≤ C * B := by
  let F : ℝ := (2 * Real.pi)^k * (2 * (k : ℝ) + 2)^N
  let S : ℝ := ((k + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) * (2 : ℝ)^k
  have F_nonneg : 0 ≤ F := by unfold F; positivity
  have S_nonneg : 0 ≤ S := by unfold S; positivity
  refine ⟨(2 : ℝ)^N * (F * S), by positivity, ?_⟩
  intro a ha B hB bound x
  have inverse_eq : 𝓕⁻ (a : E → ℂ) = (𝓕 (a : E → ℂ)) ∘ (LinearIsometryEquiv.neg ℝ (E := E)) := by
    funext y
    exact Real.fourierInv_eq_fourier_neg _ _
  have mass (p j : ℕ) (hp : p ≤ k) (hj : j ≤ N) :
      (∫ ξ, ‖ξ‖^p * ‖iteratedFDeriv ℝ j (a : E → ℂ) ξ‖) ≤ (2 : ℝ)^k * B := by
    let g := fun ξ => ‖iteratedFDeriv ℝ j (a : E → ℂ) ξ‖
    have gi : Integrable g := by
      simpa only [g, pow_zero, one_mul] using a.integrable_pow_mul_iteratedFDeriv volume 0 j
    have pointwise (ξ : E) : ‖ξ‖^p * g ξ ≤ (2 : ℝ)^k * g ξ := by
      by_cases hξ : ξ ∈ closedBall (0 : E) 2
      · have norm_le : ‖ξ‖ ≤ 2 := by simpa only [mem_closedBall, dist_zero_right] using hξ
        have power_le : ‖ξ‖^p ≤ (2 : ℝ)^k :=
          (pow_le_pow_left₀ (norm_nonneg _) norm_le _).trans (pow_le_pow_right₀ (by norm_num) hp)
        exact mul_le_mul_of_nonneg_right power_le (norm_nonneg _)
      · have outside : ξ ∉ tsupport (iteratedFDeriv ℝ j (a : E → ℂ)) :=
          fun h => hξ (ha (tsupport_iteratedFDeriv_subset j h))
        simp only [g, image_eq_zero_of_notMem_tsupport outside, norm_zero, mul_zero, le_refl]
    calc
      _ ≤ ∫ ξ, (2 : ℝ)^k * g ξ :=
        integral_mono (a.integrable_pow_mul_iteratedFDeriv volume p j) (gi.const_mul _) pointwise
      _ = (2 : ℝ)^k * ∫ ξ, g ξ := integral_const_mul _ _
      _ ≤ (2 : ℝ)^k * B := mul_le_mul_of_nonneg_left (bound j hj) (by positivity)
  have powerBound (n : ℕ) (hn : n ≤ N) :
      ‖x‖^n * ‖iteratedFDeriv ℝ k (𝓕⁻ (a : E → ℂ)) x‖ ≤ F * (S * B) := by
    let I := range (k + 1) ×ˢ range (n + 1)
    have series : (∑ p ∈ I, ∫ ξ, ‖ξ‖^p.1 * ‖iteratedFDeriv ℝ p.2 (a : E → ℂ) ξ‖) ≤ S * B := by
      calc
        _ ≤ ∑ _p ∈ I, (2 : ℝ)^k * B := by
          refine sum_le_sum fun p hp => ?_
          have indices : p.1 < k + 1 ∧ p.2 < n + 1 := by
            simpa only [I, mem_product, Finset.mem_range] using hp
          exact mass p.1 p.2 (Nat.lt_succ_iff.mp indices.1) ((Nat.lt_succ_iff.mp indices.2).trans hn)
        _ = ((k + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * ((2 : ℝ)^k * B) := by simp [I, mul_assoc]
        _ ≤ S * B := by
          have hcount : ((n + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
          unfold S
          rw [mul_assoc _ ((2 : ℝ)^k) B]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount (Nat.cast_nonneg _))
            (mul_nonneg (by positivity) hB)
    rw [inverse_eq, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
    have fourierBound := Real.pow_mul_norm_iteratedFDeriv_fourier_le
      (K := ⊤) (N := ⊤) (k := k) (n := n) (a.smooth ⊤)
      (fun p j _ _ => a.integrable_pow_mul_iteratedFDeriv volume p j) le_top le_top (-x)
    simp only [norm_neg] at fourierBound
    have base_le : (1 : ℝ) ≤ 2 * (k : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) k]
    refine fourierBound.trans ((mul_le_mul_of_nonneg_left series (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ base_le hn) (by positivity)) (mul_nonneg S_nonneg hB)
  let A := ‖iteratedFDeriv ℝ k (𝓕⁻ (a : E → ℂ)) x‖
  change (1 + ‖x‖)^N * A ≤ _
  have hA : 0 ≤ A := norm_nonneg _
  by_cases small : ‖x‖ ≤ 1
  · have point : A ≤ F * (S * B) := by simpa only [A, pow_zero, one_mul] using powerBound 0 (Nat.zero_le N)
    calc
      _ ≤ (2 : ℝ)^N * (F * (S * B)) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [small]) N) point hA (by positivity)
      _ = _ := by ring
  · have large : (1 : ℝ) ≤ ‖x‖ := (lt_of_not_ge small).le
    have hx : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith only [large]
    calc
      _ ≤ (2 * ‖x‖)^N * A :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx N) hA
      _ = (2 : ℝ)^N * (‖x‖^N * A) := by rw [mul_pow, mul_assoc]
      _ ≤ (2 : ℝ)^N * (F * (S * B)) :=
        mul_le_mul_of_nonneg_left (powerBound N le_rfl) (by positivity)
      _ = _ := by ring

end AnalysisFormalization.A02.FrequencySplit
