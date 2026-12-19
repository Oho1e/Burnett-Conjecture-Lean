module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.SymbolSeminormSphere
public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.SymbolSeminormCutoff

@[expose] public section

/-! # Mixed kernel moments controlled by the sphere jet of the original symbol -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open MeasureTheory Metric Set AnalysisFormalization.RicciSymbol
open scoped ContDiff

theorem symbol_joint_sphere_moment (j k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m : Joint → ℝ), ContDiffOn ℝ ∞ m {z | z ≠ 0} →
      (∀ t : ℝ, 0 < t → ∀ z, m (t • z) = m z) → ∀ (D : ℝ), 0 ≤ D →
      (∀ i : ℕ, i ≤ j + k + 9 → ∀ ξ ∈ sphere (0 : Freq8) 1,
        ‖iteratedFDeriv ℝ i (fun u => m (splitFreq u)) ξ‖ ≤ D) →
      (∫ y : Joint, (1 + ‖y.1‖)^j * (1 + ‖y.2‖)^k * ‖blockKernel (symbolBlock m) y‖) ≤ C * D := by
  obtain ⟨K, nonneg_K, moment⟩ := symbol_joint_annular_moment j k
  obtain ⟨L, nonneg_L, shell_bound⟩ :=
    symbol_sphere_jet_to_annulus (X := Freq8) 0 (j + k + 9) (1 / 2) 2 (by norm_num) (by norm_num)
  refine ⟨K * L, mul_nonneg nonneg_K nonneg_L, fun m hm homogeneous D nonneg_D derivative_jet => ?_⟩
  let f (u : Freq8) := m (splitFreq u)
  have smooth : ContDiffOn ℝ ∞ f {u | u ≠ 0} :=
    hm.comp splitFreq.contDiff.contDiffOn
      (fun _ nonzero eq => nonzero (splitFreq.injective (eq.trans splitFreq.map_zero.symm)))
  have f_scale (t : ℝ) (ht : 0 < t) (z : Freq8) : f (t • z) = t^0 * f z := by
    dsimp only [f]
    rw [map_smul, homogeneous t ht, pow_zero, one_mul]
  have estimate (i : ℕ) (hi : i ≤ j + k + 9) (ξ : Freq8) (hξ : ξ ∈ symbolReferenceShell) :=
    shell_bound f smooth f_scale D nonneg_D derivative_jet i hi ξ hξ.1 hξ.2
  exact (moment m hm (L * D) (mul_nonneg nonneg_L nonneg_D) estimate).trans_eq (mul_assoc _ _ _).symm

theorem joint_window_cost (j k : ℕ) (cost : j + k ≤ 7) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : E → ℝ), ContDiffOn ℝ ∞ b {x | x ≠ 0} →
      (∀ t : ℝ, 0 < t → ∀ ξ, b (t • ξ) = t * b ξ) →
      ∀ (l : Index) (m : Joint → ℝ), (m = (fun z => lowSymbol b l z.1 z.2) ∨
        m = (fun z => productSymbol l z.1 z.2) ∨ m = (fun z => inputSymbol l z.1 z.2)) →
      ∀ (D : ℝ), 0 ≤ D →
      (∀ i : ℕ, i ≤ 16 → ∀ ξ ∈ sphere (0 : Freq8) 1,
        ‖iteratedFDeriv ℝ i (fun u => m (splitFreq u)) ξ‖ ≤ D) →
      (∫ y : Joint, (1 + ‖y.1‖)^j * (1 + ‖y.2‖)^k * ‖blockKernel (symbolBlock m) y‖) ≤ C * D := by
  obtain ⟨C, nonneg_C, estimate⟩ := symbol_joint_sphere_moment j k
  refine ⟨C, nonneg_C, fun b hb scale l m cases_m D nonneg_D derivatives => ?_⟩
  have regular := (commutator_symbol_decomposition b hb scale).1 l
  refine estimate m ?_ ?_ D nonneg_D (fun i hi => derivatives i (by omega))
  · rcases cases_m with rfl | rfl | rfl
    · exact regular.1.1
    · exact regular.2.1.1
    · exact regular.2.2.1.1
  · intro t ht z
    rcases cases_m with rfl | rfl | rfl
    · exact lowSymbol_scale hb scale l t ht z.1 z.2
    · exact (highSymbols_scale l t ht z.1 z.2).1
    · exact (highSymbols_scale l t ht z.1 z.2).2

end AnalysisFormalization.A02.FrequencySplit
