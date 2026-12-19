module

public import AnalysisFormalization.Geometry.ConnectionDifference
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! # Spatial Fourier coefficients on a fixed coordinate cube -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A03

open MeasureTheory Metric Set AnalysisFormalization.Geometry.ConnectionDifference AnalysisFormalization.RicciSymbol
open scoped FourierTransform RealInnerProductSpace

def spatialFourierCube (P : ℝ) : Set CoordinateSpace := {y | ∀ j : Index, -P ≤ y j ∧ y j ≤ P}

private theorem cube_eq_preimage (P : ℝ) :
    spatialFourierCube P = (WithLp.ofLp (p := 2)) ⁻¹' Icc (fun _ : Index => -P) (fun _ : Index => P) := by
  ext y
  change (∀ j : Index, -P ≤ y j ∧ y j ≤ P) ↔ (∀ j : Index, -P ≤ y j) ∧ (∀ j : Index, y j ≤ P)
  exact forall_and

theorem spatial_fourier_cube_volume (P : ℝ) :
    (volume : Measure CoordinateSpace) (spatialFourierCube P) = (ENNReal.ofReal (2 * P)) ^ 4 := by
  have measurable : MeasurableSet (Icc (fun _ : Index => -P) (fun _ : Index => P)) := measurableSet_Icc
  rw [cube_eq_preimage, (PiLp.volume_preserving_ofLp (ι := Index)).measure_preimage measurable.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ]
  rfl

theorem closed_ball_subset_spatial_fourier_cube (S P : ℝ) (h : S ≤ P) :
    closedBall (0 : CoordinateSpace) S ⊆ spatialFourierCube P := by
  intro y hy j
  have norm_bound : ‖y‖ ≤ S := by simpa only [mem_closedBall, dist_zero_right] using hy
  have coordinate_bound : |y j| ≤ P := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le y j).trans (norm_bound.trans h)
  exact abs_le.mp coordinate_bound

def spatialLatticeVector (k : Index → ℤ) : CoordinateSpace := WithLp.toLp 2 (fun j : Index => (k j : ℝ))

def spatialModeFrequency (P : ℝ) (k : Index → ℤ) : CoordinateSpace := (2 * P)⁻¹ • spatialLatticeVector k

def spatialModePhase (P : ℝ) (k : Index → ℤ) (y : CoordinateSpace) : ℝ :=
  2 * Real.pi * inner ℝ y (spatialModeFrequency P k)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

def spatialCubeFourierCoefficient (P : ℝ) (k : Index → ℤ) (f : CoordinateSpace → F) : F :=
  ((2 * P) ^ 4)⁻¹ • ∫ y in spatialFourierCube P,
    Complex.exp ((↑(-spatialModePhase P k y) : ℂ) * Complex.I) • f y

theorem spatial_cube_fourier_coefficient_eq_fourier (P : ℝ) (k : Index → ℤ) (f : CoordinateSpace → F)
    (hz : ∀ y ∉ spatialFourierCube P, f y = 0) :
    spatialCubeFourierCoefficient P k f = ((2 * P) ^ 4)⁻¹ • 𝓕 f (spatialModeFrequency P k) := by
  rw [spatialCubeFourierCoefficient, Real.fourier_eq']
  simp only [spatialModePhase, ← neg_mul]
  apply congrArg (fun z : F => ((2 * P) ^ 4)⁻¹ • z)
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y outside
  rw [hz y outside, smul_zero]

theorem spatial_cube_fourier_coefficient_norm_le (P : ℝ) (hP : 0 < P) (k : Index → ℤ)
    (f : CoordinateSpace → F) (M : ℝ) (hM : ∀ y ∈ spatialFourierCube P, ‖f y‖ ≤ M) :
    ‖spatialCubeFourierCoefficient P k f‖ ≤ M := by
  have volume_finite : (volume : Measure CoordinateSpace) (spatialFourierCube P) < ⊤ := by
    rw [spatial_fourier_cube_volume]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have real_volume : (volume : Measure CoordinateSpace).real (spatialFourierCube P) = (2 * P) ^ 4 := by
    rw [Measure.real, spatial_fourier_cube_volume, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  have integral_bound : ‖∫ y in spatialFourierCube P,
      Complex.exp ((↑(-spatialModePhase P k y) : ℂ) * Complex.I) • f y‖ ≤ M * (2 * P) ^ 4 := by
    rw [← real_volume]
    apply norm_setIntegral_le_of_norm_le_const volume_finite
    intro y member
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hM y member
  rw [spatialCubeFourierCoefficient, norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul]
  exact (div_le_iff₀ (by positivity)).mpr integral_bound

end AnalysisFormalization.A03
