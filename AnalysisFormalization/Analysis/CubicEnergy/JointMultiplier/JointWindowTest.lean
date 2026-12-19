module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.JointTrilinearFourier
public import AnalysisFormalization.Analysis.ShiftedFourierWindow.LowPassFourier

@[expose] public section

/-! # Schwartz tests given by a dilated Fourier window -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open AnalysisFormalization.Analysis.ShiftedFourierWindow
open FourierTransform MeasureTheory
open scoped FourierTransform RealInnerProductSpace

theorem JointWindowTestAux.dilated_temp (a : SchwartzMap E ℂ) (s : ℝ) :
    (fun z : E => a (s • z)).HasTemperateGrowth := by
  by_cases hs : s = 0
  · simp only [hs, zero_smul]
    exact Function.HasTemperateGrowth.const _
  · let scale := (LinearEquiv.smulOfNeZero (K := ℝ) (M := E) s hs).toContinuousLinearEquiv
    exact (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale a).hasTemperateGrowth

open JointWindowTestAux

/-- Multiply the Fourier transform of a Schwartz function by the dilated window. -/
def windowTest (a f : SchwartzMap E ℂ) (s : ℝ) : SchwartzMap E ℂ :=
  (fourierCLE ℂ (SchwartzMap E ℂ)).symm
    (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (dilated_temp a s)
      (fourierCLE ℂ (SchwartzMap E ℂ) f))

theorem windowTest_fourier (a f : SchwartzMap E ℂ) (s : ℝ) (z : E) :
    𝓕 (windowTest a f s : E → ℂ) z = 𝓕 (f : E → ℂ) z * a (s • z) :=
  congrArg (fun k : SchwartzMap E ℂ => k z) ((fourierCLE ℂ (SchwartzMap E ℂ)).apply_symm_apply _)

private def winWave (t : ℝ) : ℂ := Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)

private theorem winWave_add (t u : ℝ) : winWave (t + u) = winWave t * winWave u := by
  unfold winWave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Spatial translation is the modulation with the ratio of the two dilations. -/
theorem windowTest_translate (a f : SchwartzMap E ℂ) (t s : ℝ) (ht : 0 < t) (x y : E) :
    windowTest a f t (x - s • y) = shiftedWindowOperator a f t ((-s / t) • y) x := by
  let g := windowTest a f t
  have inverse : 𝓕⁻ (𝓕 (g : E → ℂ)) (x - s • y) = g (x - s • y) := by
    rw [← SchwartzMap.fourier_coe g, ← SchwartzMap.fourierInv_coe (𝓕 g : SchwartzMap E ℂ)]
    exact congrArg (fun k : SchwartzMap E ℂ => k (x - s • y)) ((fourierCLE ℂ (SchwartzMap E ℂ)).symm_apply_apply g)
  change g (x - s • y) = _
  rw [← inverse, Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  change winWave (inner ℝ ξ (x - s • y)) * 𝓕 (windowTest a f t : E → ℂ) ξ =
    (winWave (inner ℝ ξ x) * winWave (inner ℝ (t • ξ) ((-s / t) • y)) * a (t • ξ)) * 𝓕 (f : E → ℂ) ξ
  rw [windowTest_fourier, inner_sub_right, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
  have scale : t * ((-s / t) * inner ℝ ξ y) = -(s * inner ℝ ξ y) := by field_simp
  rw [scale, sub_eq_add_neg, winWave_add]
  ring

end AnalysisFormalization.A02.FrequencySplit
