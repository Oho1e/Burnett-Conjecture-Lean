module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.SymbolSeminormAnnulus

@[expose] public section

/-! # Derivative bounds for multiplication by the fixed annular cutoff -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open Finset MeasureTheory Metric Set
open scoped ContDiff Topology

theorem symbol_reference_cutoff_bound (N : ℕ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (m : Joint → ℝ)
    (_hm : ContDiffOn ℝ ∞ m {z | z ≠ 0}) (D : ℝ), 0 ≤ D →
    (∀ i : ℕ, i ≤ N → ∀ ξ ∈ symbolReferenceShell,
      ‖iteratedFDeriv ℝ i (fun u => m (splitFreq u)) ξ‖ ≤ D) →
    ∀ i : ℕ, i ≤ N → ∀ ξ ∈ symbolReferenceShell,
      ‖iteratedFDeriv ℝ i (fun u => symbolBlock m (splitFreq u)) ξ‖ ≤ L * D := by
  have smooth_window : ContDiff ℝ ∞ annularWindow :=
    ballWindow.contDiff.sub (ballWindow.contDiff.comp (by fun_prop))
  have shell_closed : IsClosed symbolReferenceShell :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have shell_compact : IsCompact symbolReferenceShell :=
    (isCompact_closedBall (0 : Freq8) 2).of_isClosed_subset shell_closed
      (fun ξ hξ => by simpa only [mem_closedBall, dist_zero_right] using hξ.2)
  have window_jet (i : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ ξ ∈ symbolReferenceShell, ‖iteratedFDeriv ℝ i annularWindow ξ‖ ≤ B := by
    have continuous_jet := (smooth_window.continuous_iteratedFDeriv (by exact_mod_cast le_top : (i : WithTop ℕ∞) ≤ ∞)).norm
    obtain ⟨b, bounded⟩ := shell_compact.bddAbove_image continuous_jet.continuousOn
    exact ⟨max b 0, le_max_right _ _, fun ξ hξ => (bounded (mem_image_of_mem _ hξ)).trans (le_max_left _ _)⟩
  choose B nonneg_B window_bound using window_jet
  let L (i : ℕ) := ∑ l ∈ range (i + 1), (i.choose l : ℝ) * B l
  have nonneg_L (i : ℕ) : 0 ≤ L i :=
    sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (nonneg_B l)
  refine ⟨∑ i ∈ range (N + 1), L i, sum_nonneg (fun i _ => nonneg_L i), ?_⟩
  intro m hm D nonneg_D derivatives i hi ξ hξ
  let U : Set Freq8 := {z | z ≠ 0}
  let f (u : Freq8) := m (splitFreq u)
  let g (u : Freq8) := annularWindow u * f u
  have open_U : IsOpen U := isClosed_singleton.isOpen_compl
  have ξ_in : ξ ∈ U := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : 0 < (1 : ℝ) / 2) hξ.1)
  have regular_f : ContDiffOn ℝ ∞ f U := hm.comp splitFreq.contDiff.contDiffOn
    (fun _ nonzero zero => nonzero (splitFreq.injective (zero.trans splitFreq.map_zero.symm)))
  have order : (i : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have symbol_eq : (fun u => symbolBlock m (splitFreq u)) = Complex.ofRealLI ∘ g := by
    funext u
    simp only [symbolBlock, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [symbol_eq, Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    (smooth_window.contDiffAt.mul (regular_f.contDiffAt (open_U.mem_nhds ξ_in))) order]
  have product_rule := norm_iteratedFDerivWithin_mul_le smooth_window.contDiffOn regular_f
    open_U.uniqueDiffOn ξ_in order
  simp only [iteratedFDerivWithin_of_isOpen _ open_U ξ_in] at product_rule
  refine product_rule.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (single_le_sum (fun l _ => nonneg_L l) (mem_range.mpr (by omega : i < N + 1))) nonneg_D))
  rw [show L i = _ from rfl, Finset.sum_mul]
  refine sum_le_sum fun l hl => ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (window_bound l ξ hξ) (Nat.cast_nonneg _))
    (derivatives _ (by omega) ξ hξ) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (nonneg_B l))

theorem symbol_joint_annular_moment (j k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m : Joint → ℝ) (_hm : ContDiffOn ℝ ∞ m {z | z ≠ 0}) (D : ℝ), 0 ≤ D →
      (∀ i : ℕ, i ≤ j + k + 9 → ∀ ξ ∈ symbolReferenceShell,
        ‖iteratedFDeriv ℝ i (fun u => m (splitFreq u)) ξ‖ ≤ D) →
      (∫ y : Joint, (1 + ‖y.1‖)^j * (1 + ‖y.2‖)^k * ‖blockKernel (symbolBlock m) y‖) ≤ C * D := by
  obtain ⟨L, nonneg_L, cutoff⟩ := symbol_reference_cutoff_bound (j + k + 9)
  obtain ⟨K, nonneg_K, moment⟩ := symbolBlock_mixed_moment_finite_derivatives j k
  exact ⟨K * L, mul_nonneg nonneg_K nonneg_L, fun m hm D nonneg_D derivatives =>
    (moment m hm (L * D) (mul_nonneg nonneg_L nonneg_D) (cutoff m hm D nonneg_D derivatives)).trans_eq
      (mul_assoc _ _ _).symm⟩

end AnalysisFormalization.A02.FrequencySplit
