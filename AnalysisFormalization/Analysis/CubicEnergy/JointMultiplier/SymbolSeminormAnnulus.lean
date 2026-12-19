module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.SymbolSeminormDecay
public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.AnnularBound

@[expose] public section

/-! # Kernel moments from derivative bounds on the reference shell -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open MeasureTheory Metric Set Filter Finset FourierTransform
open scoped ContDiff FourierTransform

def symbolReferenceShell : Set Freq8 := {ξ | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2}

private theorem shell_closed : IsClosed symbolReferenceShell :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

private theorem shell_compact : IsCompact symbolReferenceShell :=
  (isCompact_closedBall (0 : Freq8) 2).of_isClosed_subset shell_closed
    fun ξ hξ => by simpa only [mem_closedBall, dist_zero_right] using hξ.2

theorem symbolBlock_reference_support (m : Joint → ℝ) :
    tsupport (fun ξ => symbolBlock m (splitFreq ξ)) ⊆ symbolReferenceShell := by
  refine closure_minimal (fun ξ nonzero => ?_) shell_closed
  have one_on_ball (z : Freq8) (small : ‖z‖ ≤ 1) : ballWindow z = 1 :=
    ballWindow.one_of_mem_closedBall (by simpa only [ballWindow, mem_closedBall, dist_zero_right] using small)
  have zero_outside_ball (z : Freq8) (large : 2 ≤ ‖z‖) : ballWindow z = 0 :=
    ballWindow.zero_of_le_dist (by simpa only [ballWindow, dist_zero_right] using large)
  have doubled : ‖(2 : ℝ) • ξ‖ = 2 * ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have mask_nonzero : annularWindow ξ ≠ 0 := fun zero => nonzero (by simp [symbolBlock, zero])
  refine ⟨le_of_not_gt fun small => mask_nonzero ?_, le_of_not_gt fun large => mask_nonzero ?_⟩
  · rw [annularWindow, one_on_ball _ (by linarith), one_on_ball _ (by rw [doubled]; linarith), sub_self]
  · rw [annularWindow, zero_outside_ball _ large.le,
      zero_outside_ball _ (by rw [doubled]; linarith), sub_self]

private theorem derivative_mass (A : SchwartzMap Freq8 ℂ)
    (support_A : tsupport (A : Freq8 → ℂ) ⊆ symbolReferenceShell)
    (i : ℕ) (D : ℝ) (bound : ∀ ξ ∈ symbolReferenceShell, ‖iteratedFDeriv ℝ i (A : Freq8 → ℂ) ξ‖ ≤ D) :
    (∫ ξ, ‖iteratedFDeriv ℝ i (A : Freq8 → ℂ) ξ‖) ≤ D * volume.real symbolReferenceShell := by
  let g (ξ : Freq8) := ‖iteratedFDeriv ℝ i (A : Freq8 → ℂ) ξ‖
  have zero (ξ : Freq8) (outside : ξ ∉ symbolReferenceShell) : g ξ = 0 := by
    have derivative_outside : ξ ∉ tsupport (iteratedFDeriv ℝ i (A : Freq8 → ℂ)) :=
      fun h => outside (support_A (tsupport_iteratedFDeriv_subset i h))
    simp only [g, image_eq_zero_of_notMem_tsupport derivative_outside, norm_zero]
  change (∫ ξ, g ξ) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  have integral_bound := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure Freq8)) (f := g) shell_compact.measure_lt_top
    (fun ξ hx => by simpa only [g, Real.norm_of_nonneg (norm_nonneg _)] using bound ξ hx)
  have nonnegative : 0 ≤ ∫ ξ in symbolReferenceShell, g ξ := integral_nonneg fun _ => norm_nonneg _
  simpa only [Real.norm_of_nonneg nonnegative, mul_comm] using integral_bound

private theorem integrable_polynomial_weight (G : SchwartzMap Freq8 ℂ) (n : ℕ) :
    Integrable (fun u : Freq8 => (1 + ‖u‖)^n * ‖G u‖) := by
  let term (i : ℕ) (u : Freq8) := (n.choose i : ℝ) * (‖u‖^i * ‖G u‖)
  have integrable_term (i : ℕ) : Integrable (term i) :=
    (G.integrable_pow_mul volume i).const_mul (n.choose i : ℝ)
  refine (integrable_finsetSum (range (n + 1)) (fun i _ => integrable_term i)).congr
    (Eventually.of_forall fun u => ?_)
  change (∑ i ∈ range (n + 1), term i u) = (1 + ‖u‖)^n * ‖G u‖
  rw [add_comm 1 ‖u‖, add_pow, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [term, one_pow, mul_one]
  ring

theorem symbolBlock_mixed_moment_finite_derivatives (j k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m : Joint → ℝ) (_hm : ContDiffOn ℝ ∞ m {z | z ≠ 0}) (D : ℝ), 0 ≤ D →
      (∀ i : ℕ, i ≤ j + k + 9 → ∀ ξ ∈ symbolReferenceShell,
        ‖iteratedFDeriv ℝ i (fun u => symbolBlock m (splitFreq u)) ξ‖ ≤ D) →
      (∫ y : Joint, (1 + ‖y.1‖)^j * (1 + ‖y.2‖)^k * ‖blockKernel (symbolBlock m) y‖) ≤ C * D := by
  obtain ⟨K, nonneg_K, weighted⟩ := symbol_inverse_weighted_L1 (j + k)
  let V := volume.real symbolReferenceShell
  have nonneg_V : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨K * V, mul_nonneg nonneg_K nonneg_V, fun m hm D nonneg_D shell_bound => ?_⟩
  obtain ⟨compact, smooth⟩ := symbolBlock_regular m hm
  let A : SchwartzMap Freq8 ℂ :=
    (compact.comp_homeomorph splitFreq.toHomeomorph).toSchwartzMap (smooth.comp splitFreq.contDiff)
  let G := (fourierCLE ℂ (SchwartzMap Freq8 ℂ)).symm A
  let F (u : Freq8) := (1 + ‖u‖)^(j + k) * ‖𝓕⁻ (A : Freq8 → ℂ) u‖
  let H (y : Joint) := (1 + ‖y.1‖)^j * (1 + ‖y.2‖)^k * ‖blockKernel (symbolBlock m) y‖
  have support_A : tsupport (A : Freq8 → ℂ) ⊆ symbolReferenceShell :=
    symbolBlock_reference_support m
  have derivatives (i : ℕ) (hi : i ≤ j + k + 9) :
      (∫ ξ, ‖iteratedFDeriv ℝ i (A : Freq8 → ℂ) ξ‖) ≤ D * V :=
    derivative_mass A support_A i D (shell_bound i hi)
  have integral_F : (∫ u, F u) ≤ K * (D * V) :=
    weighted A (D * V) (mul_nonneg nonneg_D nonneg_V) derivatives
  have bound (u : Freq8) : H (splitFreq u) ≤ F u := by
    have norm_eq := splitFreq_inner u u
    simp only [real_inner_self_eq_norm_sq] at norm_eq
    have left : ‖(splitFreq u).1‖ ≤ ‖u‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith only [norm_eq, sq_nonneg ‖(splitFreq u).2‖])
    have right : ‖(splitFreq u).2‖ ≤ ‖u‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith only [norm_eq, sq_nonneg ‖(splitFreq u).1‖])
    have kernel_eq : blockKernel (symbolBlock m) (splitFreq u) = 𝓕⁻ (A : Freq8 → ℂ) u := by
      simp only [blockKernel, ContinuousLinearEquiv.symm_apply_apply]
      rfl
    dsimp only [H, F]
    rw [kernel_eq, pow_add]
    gcongr
  have integrable_H := splitFreq_preserves_volume.integrable_comp_of_integrable
    (blockKernel_mixed_moment (symbolBlock m) compact smooth j k)
  have inverse_coe : (G : Freq8 → ℂ) = 𝓕⁻ (A : Freq8 → ℂ) := SchwartzMap.fourierInv_coe A
  have integrable_F : Integrable F :=
    (integrable_polynomial_weight G (j + k)).congr (Eventually.of_forall fun u => by simp only [F, inverse_coe])
  change (∫ y, H y) ≤ _
  rw [← splitFreq_preserves_volume.integral_comp splitFreq.toHomeomorph.measurableEmbedding H]
  exact (integral_mono integrable_H integrable_F bound).trans (integral_F.trans_eq (by ring))

end AnalysisFormalization.A02.FrequencySplit
