module

public import AnalysisFormalization.Analysis.Sobolev.TestJet
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

@[expose] public section

/-! # A smooth compactly supported test with integral one -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.X02.NonzeroTest

open MeasureTheory SobolevTestJet
open scoped ContDiff

def bump : ContDiffBump (0 : Space) := default

def unitTest : D :=
  ⟨bump.normed (volume : Measure Space),
    ⟨bump.contDiff_normed (n := ⊤), bump.hasCompactSupport_normed⟩⟩

theorem unitTest_integral : (∫ x : Space, (unitTest : Space → ℝ) x) = 1 :=
  bump.integral_normed

theorem unitTest_nonneg (x : Space) : 0 ≤ (unitTest : Space → ℝ) x :=
  bump.nonneg_normed x

theorem unitTest_integrable : Integrable (unitTest : Space → ℝ) volume :=
  bump.integrable_normed

theorem unitTest_integral_ne_zero : (∫ x : Space, (unitTest : Space → ℝ) x) ≠ 0 := by
  rw [unitTest_integral]
  exact one_ne_zero

theorem exists_test_integral_one : ∃ φ : D, (∫ x : Space, (φ : Space → ℝ) x) = 1 :=
  ⟨unitTest, unitTest_integral⟩

theorem exists_test_integral_ne_zero : ∃ φ : D, (∫ x : Space, (φ : Space → ℝ) x) ≠ 0 :=
  ⟨unitTest, unitTest_integral_ne_zero⟩

end AnalysisFormalization.X02.NonzeroTest
