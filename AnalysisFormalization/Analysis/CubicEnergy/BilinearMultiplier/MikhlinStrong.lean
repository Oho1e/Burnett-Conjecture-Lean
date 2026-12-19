module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.MikhlinPartition
public import AnalysisFormalization.Analysis.Microlocal.AngularCommutator.FrequencyKernel

@[expose] public section

/-! # Bounded angular symbols and strong convergence on L² -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open AnalysisFormalization.Fourier
open MeasureTheory Filter
open scoped Topology ContDiff ENNReal

theorem mikhlin_bounded_symbol (m : E → ℝ) (hm : ContDiffOn ℝ ∞ m {ξ | ξ ≠ 0})
    (hh : ∀ t : ℝ, 0 < t → ∀ ξ, m (t • ξ) = m ξ) :
    ∃ M : BoundedSymbol E, ∀ ξ, M ξ = (m ξ : ℂ) := by
  obtain ⟨C, _, angular_bound⟩ := degreeZero_derivative_bounds m hm hh 0
  let D := max C ‖m 0‖
  have bound (ξ : E) : ‖(m ξ : ℂ)‖ ≤ D := by
    rw [Complex.norm_real]
    by_cases hξ : ξ = 0
    · simpa only [hξ] using le_max_right C ‖m 0‖
    · have inner_bound : ‖m ξ‖ ≤ C := by simpa using angular_bound ξ hξ
      exact inner_bound.trans (le_max_left _ _)
  have smooth_complex : ContDiffOn ℝ ∞ (fun ξ => (m ξ : ℂ)) ({0}ᶜ : Set E) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hm
  have measurable := Microlocal.AngularCommutator.measurable_of_angular_smooth _ smooth_complex
  exact ⟨⟨_, measurable.aestronglyMeasurable, D, (norm_nonneg _).trans (le_max_right _ _), bound⟩, fun _ => rfl⟩

/-- Uniform symbol bounds and almost everywhere stabilization imply strong L² convergence. -/
theorem mikhlin_strong_L2 (M : BoundedSymbol E) (A : ℕ → BoundedSymbol E)
    (D : ℝ) (hd : ∀ n ξ, ‖A n ξ‖ ≤ D)
    (he : ∀ᵐ ξ ∂(volume : Measure E), ∀ᶠ n : ℕ in atTop, A n ξ = M ξ) (f : ComplexL2 E) :
    Tendsto (fun n => fourierMultiplier (A n) f) atTop (𝓝 (fourierMultiplier M f)) := by
  let F := fourierL2Equiv f
  let g (n : ℕ) (ξ : E) := ‖(A n ξ - M ξ) * F ξ‖ ^ 2
  have integrable_F : Integrable (fun ξ => ‖F ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  have dominated (n : ℕ) (ξ : E) : ‖g n ξ‖ ≤ (D + M.bound) ^ 2 * ‖F ξ‖ ^ 2 := by
    have hnorm := (norm_sub_le (A n ξ) (M ξ)).trans (add_le_add (hd n ξ) (M.norm_le ξ))
    have hsquare : ‖A n ξ - M ξ‖ ^ 2 ≤ (D + M.bound) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hnorm)).mpr hnorm
    simp only [g, Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)
  have measurable_g (n : ℕ) : AEStronglyMeasurable (g n) (volume : Measure E) :=
    (((A n).measurable.sub M.measurable).mul (Lp.aestronglyMeasurable F)).norm.pow 2
  have converges_g : ∀ᵐ ξ ∂(volume : Measure E), Tendsto (fun n => g n ξ) atTop (𝓝 0) :=
    he.mono fun ξ h => tendsto_const_nhds.congr' (h.mono fun n hn => by simp [g, hn])
  have integral_limit : Tendsto (fun n => ∫ ξ, g n ξ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (f := fun _ => (0 : ℝ)) (fun ξ => (D + M.bound) ^ 2 * ‖F ξ‖ ^ 2) measurable_g
      (integrable_F.const_mul _) (fun n => Eventually.of_forall (dominated n)) converges_g
  have norm_sq (n : ℕ) : ‖symbolL2 (A n) F - symbolL2 M F‖ ^ 2 = ∫ ξ, g n ξ := by
    rw [l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (symbolL2 (A n) F) (symbolL2 M F), symbolL2_ae (A n) F,
      symbolL2_ae M F] with ξ hsub hA hM
    simp only [hsub, Pi.sub_apply, hA, hM, g, sub_mul]
  have zero_limit : Tendsto (fun n => symbolL2 (A n) F - symbolL2 M F) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have squared : Tendsto (fun n => ‖symbolL2 (A n) F - symbolL2 M F‖ ^ 2) atTop (𝓝 0) := by
      simpa only [norm_sq] using integral_limit
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using squared.sqrt
  exact fourierL2Equiv.symm.continuous.continuousAt.tendsto.comp (tendsto_sub_nhds_zero_iff.mp zero_limit)

end AnalysisFormalization.A02.FrequencySplit
