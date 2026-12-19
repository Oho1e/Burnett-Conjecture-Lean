module

public import AnalysisFormalization.Analysis.AllScaleTransfer.JointCubeTorusCoefficients

@[expose] public section

/-! # Fourier reconstruction on the joint frequency box -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A05.BoxFourier

open Metric Set
open scoped RealInnerProductSpace

private theorem rescaled_face_zero (P S : ℝ) (hP : 0 < P) (buffer : S < P)
    (f : BoxSpace → ℂ) (support : tsupport f ⊆ closedBall (0 : BoxSpace) S)
    (x : BoxIndex → ℝ) (face : ∃ i, x i = -(1 / 2) ∨ x i = 1 / 2) :
    f (boxRescaleFromUnitCube P x) = 0 := by
  obtain ⟨i, at_face⟩ := face
  let y := boxRescaleFromUnitCube P x
  have boundary_coordinate : |y i| = P := by
    change |(2 * P) * x i| = P
    rcases at_face with negative | positive
    · rw [negative, show 2 * P * -(1 / 2 : ℝ) = -P by ring, abs_neg, abs_of_pos hP]
    · rw [positive, show 2 * P * (1 / 2 : ℝ) = P by ring, abs_of_pos hP]
  by_contra nonzero
  have in_ball : y ∈ closedBall (0 : BoxSpace) S :=
    support (subset_closure (Function.mem_support.mpr nonzero))
  have lower : P ≤ ‖y‖ := by
    simpa only [Real.norm_eq_abs, boundary_coordinate] using PiLp.norm_apply_le y i
  have upper : ‖y‖ ≤ S := by simpa only [mem_closedBall, dist_zero_right] using in_ball
  exact buffer.not_ge (lower.trans upper)

theorem hasSum_box_cube_fourier_series (P S : ℝ) (hP : 0 < P) (hSP : S < P)
    (g : BoxSpace → ℂ) (hg : Continuous g)
    (support : tsupport g ⊆ closedBall (0 : BoxSpace) S)
    (summable : Summable (fun k => boxCubeFourierCoefficient P k g)) :
    ∀ y ∈ boxFourierCube P,
      HasSum (fun k : BoxIndex → ℤ => boxCubeFourierCoefficient P k g *
        Complex.exp ((boxModePhase P k y : ℂ) * Complex.I)) (g y) := by
  have continuous_rescaling : Continuous (boxRescaleFromUnitCube P) :=
    (PiLp.continuous_toLp 2 (fun _ : BoxIndex => ℝ)).const_smul (2 * P)
  obtain ⟨periodic, agrees⟩ := exists_centered_unit_torus_lift (g ∘ boxRescaleFromUnitCube P)
    (hg.comp continuous_rescaling) (fun x _ => rescaled_face_zero P S hP hSP g support x)
  have coefficient_eq (k : BoxIndex → ℤ) :
      UnitAddTorus.mFourierCoeff periodic k = boxCubeFourierCoefficient P k g :=
    unit_torus_coefficient_eq_box_cube P hP g periodic agrees k
  have periodic_summable : Summable (UnitAddTorus.mFourierCoeff periodic) :=
    summable.congr (fun k => (coefficient_eq k).symm)
  intro y hy
  let x := WithLp.ofLp ((2 * P)⁻¹ • y)
  have scale_ne_zero : 2 * P ≠ 0 := by positivity
  have rescale : boxRescaleFromUnitCube P x = y := by
    simp only [x, boxRescaleFromUnitCube, WithLp.toLp_ofLp, smul_smul, mul_inv_cancel₀ scale_ne_zero, one_smul]
  have hx : x ∈ centeredUnitFourierCube := (box_rescale_mem_cube P hP x).mp (rescale.symm ▸ hy)
  have series := UnitAddTorus.hasSum_mFourier_series_apply_of_summable periodic_summable (centeredUnitTorusMod x)
  rw [agrees x hx, Function.comp_apply, rescale] at series
  refine series.congr_fun fun k => ?_
  rw [coefficient_eq k, unit_torus_character_eq_box_phase P hP, rescale, smul_eq_mul]

end AnalysisFormalization.A05.BoxFourier
