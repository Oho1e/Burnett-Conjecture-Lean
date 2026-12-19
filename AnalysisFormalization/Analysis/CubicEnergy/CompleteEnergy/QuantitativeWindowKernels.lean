module

public import AnalysisFormalization.Analysis.CubicEnergy.CompleteEnergy.MikhlinKernelJet
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open MeasureTheory Metric Set
open scoped ContDiff FourierTransform

def kernelDecayWeight (z : E) : ℝ := ((1 + ‖z‖)^5)⁻¹

theorem integrable_kernelDecayWeight : Integrable kernelDecayWeight := by
  have rank_lt : (Module.finrank ℝ E : ℝ) < 5 := by
    rw [show Module.finrank ℝ E = 4 from finrank_euclideanSpace_fin]
    norm_num
  have h := integrable_one_add_norm (μ := (volume : Measure E)) rank_lt
  convert h using 1
  ext z
  simp [kernelDecayWeight, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖z‖)]

theorem kernelDecayWeight_nonneg (z : E) : 0 ≤ kernelDecayWeight z := by
  unfold kernelDecayWeight
  positivity

private theorem fderiv_norm_le_iterated (f : E → ℂ) (z : E) :
    ‖fderiv ℝ f z‖ ≤ ‖iteratedFDeriv ℝ 1 f z‖ := by
  rw [norm_iteratedFDeriv_one]

/-- Six derivatives on the sphere control the window, the first spatial
moment of its inverse transform and the weighted spatial gradient. -/
theorem mikhlin_profile_kernel_bounds : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (m : E → ℝ), ContDiffOn ℝ ∞ m {ξ | ξ ≠ 0} →
      (∀ t : ℝ, 0 < t → ∀ ξ, m (t • ξ) = m ξ) → ∀ D : ℝ, 0 ≤ D →
      (∀ n : ℕ, n ≤ 6 → ∀ ξ ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ n m ξ‖ ≤ D) →
      ∀ (a : SchwartzMap E ℂ), (∀ ξ, a ξ = ((mikhlinWindow ξ * m ξ : ℝ) : ℂ)) →
      (∀ ξ, a ξ ≠ 0 → 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 2) →
      let φ := (FourierTransform.fourierCLE ℂ (SchwartzMap E ℂ)).symm a
      (∀ ξ, ‖a ξ‖ ≤ A * D) ∧
      ((∫ z, ‖z‖ * ‖φ z‖) ≤ A * D) ∧
      (∀ z, (1+‖z‖)^5 * ‖fderiv ℝ φ z‖ ≤ A * D) := by
  obtain ⟨C, C_nonneg, profile⟩ := mikhlin_profile_derivative_bound 0 6
  obtain ⟨C₀, C₀_nonneg, decay₀⟩ := mikhlin_inverse_profile_decay 0 6
  obtain ⟨C₁, C₁_nonneg, decay₁⟩ := mikhlin_inverse_profile_decay 1 5
  let W : ℝ := ∫ z, kernelDecayWeight z
  have W_nonneg : 0 ≤ W := integral_nonneg kernelDecayWeight_nonneg
  let A := C + C₀ * C * W + C₁ * C
  have zeroBound_nonneg := mul_nonneg (mul_nonneg C₀_nonneg C_nonneg) W_nonneg
  have oneBound_nonneg := mul_nonneg C₁_nonneg C_nonneg
  refine ⟨A, add_nonneg (add_nonneg C_nonneg zeroBound_nonneg) oneBound_nonneg, ?_⟩
  intro m hm hom D D_nonneg jets a ha support φ
  have bound := profile m hm (fun t ht ξ => by simpa only [pow_zero, one_mul] using hom t ht ξ)
    D D_nonneg jets a ha support
  have inBall : tsupport (a : E → ℂ) ⊆ closedBall (0 : E) 2 :=
    closure_minimal
      (fun ξ hx => by simpa only [mem_closedBall, dist_zero_right] using (support ξ hx).2.le)
      isClosed_closedBall
  have inverse : (φ : E → ℂ) = 𝓕⁻ (a : E → ℂ) := SchwartzMap.fourierInv_coe a
  have base_nonneg := mul_nonneg C_nonneg D_nonneg
  have zeroDecay (z : E) : (1 + ‖z‖)^6 * ‖φ z‖ ≤ C₀ * (C * D) := by
    simpa only [← inverse, norm_iteratedFDeriv_zero] using
      decay₀ a inBall (C * D) base_nonneg (fun n hn => (bound n hn).2) z
  have moment_le (z : E) : ‖z‖ * ‖φ z‖ ≤ (C₀ * (C * D)) * kernelDecayWeight z := by
    rw [kernelDecayWeight, ← div_eq_mul_inv]
    refine (le_div_iff₀ (by positivity)).mpr ?_
    calc
      _ = ‖z‖ * ((1 + ‖z‖)^5 * ‖φ z‖) := by ring
      _ ≤ (1 + ‖z‖) * ((1 + ‖z‖)^5 * ‖φ z‖) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 + ‖z‖)^6 * ‖φ z‖ := by ring
      _ ≤ _ := zeroDecay z
  have moment : (∫ z, ‖z‖ * ‖φ z‖) ≤ C₀ * C * W * D := by
    have φint : Integrable (fun z => ‖z‖ * ‖φ z‖) := by
      simpa only [pow_one] using φ.integrable_pow_mul volume 1
    calc
      _ ≤ ∫ z, (C₀ * (C * D)) * kernelDecayWeight z :=
        integral_mono φint (integrable_kernelDecayWeight.const_mul _) moment_le
      _ = _ := by rw [integral_const_mul]; unfold W; ring
  have profile_le : C ≤ A := by dsimp only [A]; linarith only [zeroBound_nonneg, oneBound_nonneg]
  have momentBound_le : C₀ * C * W ≤ A := by dsimp only [A]; linarith only [C_nonneg, oneBound_nonneg]
  have gradient_le : C₁ * C ≤ A := by dsimp only [A]; linarith only [C_nonneg, zeroBound_nonneg]
  refine ⟨fun ξ => ?_, moment.trans (mul_le_mul_of_nonneg_right momentBound_le D_nonneg), fun z => ?_⟩
  · have atZero := (bound 0 (by decide)).1 ξ
    rw [norm_iteratedFDeriv_zero] at atZero
    exact atZero.trans (mul_le_mul_of_nonneg_right profile_le D_nonneg)
  · have atOne := decay₁ a inBall (C * D) base_nonneg
      (fun n hn => (bound n (hn.trans (by decide))).2) z
    rw [← inverse] at atOne
    calc
      _ ≤ (1 + ‖z‖)^5 * ‖iteratedFDeriv ℝ 1 φ z‖ :=
        mul_le_mul_of_nonneg_left (fderiv_norm_le_iterated φ z) (by positivity)
      _ ≤ C₁ * (C * D) := atOne
      _ = (C₁ * C) * D := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right gradient_le D_nonneg

end AnalysisFormalization.A02.FrequencySplit
