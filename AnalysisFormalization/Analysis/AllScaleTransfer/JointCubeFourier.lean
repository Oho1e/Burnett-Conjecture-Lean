module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! # Fourier coefficients on the joint frequency cube -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A05.BoxFourier

open MeasureTheory Metric Set
open scoped FourierTransform RealInnerProductSpace

abbrev BoxIndex := Fin 4 ⊕ Fin 4
abbrev BoxSpace := EuclideanSpace ℝ BoxIndex

def boxFourierCube (P : ℝ) : Set BoxSpace := {y | ∀ j : BoxIndex, -P ≤ y j ∧ y j ≤ P}

private theorem cube_eq_preimage (P : ℝ) :
    boxFourierCube P = (WithLp.ofLp (p := 2)) ⁻¹' Icc (fun _ : BoxIndex => -P) (fun _ : BoxIndex => P) := by
  ext y
  change (∀ j : BoxIndex, -P ≤ y j ∧ y j ≤ P) ↔ (∀ j : BoxIndex, -P ≤ y j) ∧ (∀ j : BoxIndex, y j ≤ P)
  exact forall_and

theorem box_fourier_cube_volume (P : ℝ) :
    (volume : Measure BoxSpace) (boxFourierCube P) = (ENNReal.ofReal (2 * P)) ^ 8 := by
  have measurable : MeasurableSet (Icc (fun _ : BoxIndex => -P) (fun _ : BoxIndex => P)) := measurableSet_Icc
  rw [cube_eq_preimage, (PiLp.volume_preserving_ofLp (ι := BoxIndex)).measure_preimage measurable.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  rfl

theorem closed_ball_subset_box_fourier_cube (S P : ℝ) (h : S ≤ P) :
    closedBall (0 : BoxSpace) S ⊆ boxFourierCube P := by
  intro y hy j
  have norm_bound : ‖y‖ ≤ S := by simpa only [mem_closedBall, dist_zero_right] using hy
  have coordinate_bound : |y j| ≤ P := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le y j).trans (norm_bound.trans h)
  exact abs_le.mp coordinate_bound

def boxLatticeVector (k : BoxIndex → ℤ) : BoxSpace := WithLp.toLp 2 (fun j : BoxIndex => (k j : ℝ))

def boxModeFrequency (P : ℝ) (k : BoxIndex → ℤ) : BoxSpace := (2 * P)⁻¹ • boxLatticeVector k

def boxModePhase (P : ℝ) (k : BoxIndex → ℤ) (y : BoxSpace) : ℝ :=
  2 * Real.pi * inner ℝ y (boxModeFrequency P k)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

def boxCubeFourierCoefficient (P : ℝ) (k : BoxIndex → ℤ) (f : BoxSpace → F) : F :=
  ((2 * P) ^ 8)⁻¹ • ∫ y in boxFourierCube P,
    Complex.exp ((↑(-boxModePhase P k y) : ℂ) * Complex.I) • f y

theorem box_cube_fourier_coefficient_eq_fourier (P : ℝ) (k : BoxIndex → ℤ) (f : BoxSpace → F)
    (hz : ∀ y ∉ boxFourierCube P, f y = 0) :
    boxCubeFourierCoefficient P k f = ((2 * P) ^ 8)⁻¹ • 𝓕 f (boxModeFrequency P k) := by
  rw [boxCubeFourierCoefficient, Real.fourier_eq']
  simp only [boxModePhase, ← neg_mul]
  apply congrArg (fun z : F => ((2 * P) ^ 8)⁻¹ • z)
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y outside
  rw [hz y outside, smul_zero]

theorem box_cube_fourier_coefficient_norm_le (P : ℝ) (hP : 0 < P) (k : BoxIndex → ℤ)
    (f : BoxSpace → F) (M : ℝ) (hM : ∀ y ∈ boxFourierCube P, ‖f y‖ ≤ M) :
    ‖boxCubeFourierCoefficient P k f‖ ≤ M := by
  have volume_finite : (volume : Measure BoxSpace) (boxFourierCube P) < ⊤ := by
    rw [box_fourier_cube_volume]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have real_volume : (volume : Measure BoxSpace).real (boxFourierCube P) = (2 * P) ^ 8 := by
    rw [Measure.real, box_fourier_cube_volume, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  have integral_bound : ‖∫ y in boxFourierCube P,
      Complex.exp ((↑(-boxModePhase P k y) : ℂ) * Complex.I) • f y‖ ≤ M * (2 * P) ^ 8 := by
    rw [← real_volume]
    apply norm_setIntegral_le_of_norm_le_const volume_finite
    intro y member
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hM y member
  rw [boxCubeFourierCoefficient, norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul]
  exact (div_le_iff₀ (by positivity)).mpr integral_bound

end AnalysisFormalization.A05.BoxFourier
