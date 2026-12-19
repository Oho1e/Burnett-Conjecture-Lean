module

public import AnalysisFormalization.Analysis.AllScaleTransfer.RadialThirdCutoff
public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.MikhlinPartition
public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.CMBilinearDualDensity
public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.JointWindowTest

@[expose] public section

/-! # Schwartz profiles for the low endpoint and the thick radial cutoff -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A05

open AnalysisFormalization.Analysis.ShiftedFourierWindow
open FourierTransform MeasureTheory Set Metric Finset
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.Analysis.CapFourier
open scoped ContDiff FourierTransform BigOperators

def endpointLowProfile : SchwartzMap E ℂ :=
  CMBilinearDual.schwartzBump radialBallBump

theorem LowEndpointWindowsAux.high_profile_exists :
    ∃ a : SchwartzMap E ℂ, (∀ x, a x = (mikhlinWindow x : ℂ)) ∧
      HasCompactSupport (a : E → ℂ) ∧ (∀ x, a x ≠ 0 → 1 / 2 < ‖x‖ ∧ ‖x‖ < 2) := by
  simpa only [mul_one] using mikhlin_profile_exists (fun _ => (1 : ℝ)) contDiffOn_const

open LowEndpointWindowsAux

def endpointHighProfile : SchwartzMap E ℂ := Classical.choose high_profile_exists

theorem endpointHighProfile_properties :
    (∀ x, endpointHighProfile x = (mikhlinWindow x : ℂ)) ∧
      HasCompactSupport (endpointHighProfile : E → ℂ) ∧
      (∀ x, endpointHighProfile x ≠ 0 → 1 / 2 < ‖x‖ ∧ ‖x‖ < 2) :=
  Classical.choose_spec high_profile_exists

theorem LowEndpointWindowsAux.thick_profile_compact : HasCompactSupport (fun x : E => (thickProductCutoff 1 x : ℂ)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 4)
  intro x hx
  have nonzero : thickProductCutoff 1 x ≠ 0 := by
    intro zero
    exact hx (by simp only [zero, Complex.ofReal_zero])
  have outer := (tsupport_thickProductCutoff_subset (by norm_num : (0 : ℝ) < 1)
    (subset_tsupport _ nonzero)).2
  exact mem_closedBall.mpr (by simpa only [dist_zero_right, mul_one] using outer)

def endpointThickProfile : SchwartzMap E ℂ :=
  thick_profile_compact.toSchwartzMap (Complex.ofRealCLM.contDiff.comp (thickProductCutoff_smooth 1))

theorem endpointThickProfile_apply (x : E) : endpointThickProfile x = (thickProductCutoff 1 x : ℂ) :=
  rfl

private theorem mikhlinBall_eq_radialBallBump : mikhlinBall = radialBallBump := rfl

private theorem tau_cancel_scale (s : ℝ) : tau * s⁻¹ * tau⁻¹ = s⁻¹ := by
  have nonzero : tau ≠ 0 := (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
  rw [mul_comm tau s⁻¹, mul_assoc, mul_inv_cancel₀ nonzero, mul_one]

theorem endpoint_profiles_at_radian_frequency (r : ℝ) (gap : ℕ) (ξ : E) :
    let p := tau⁻¹ • ξ
    endpointLowProfile ((tau * (r / (2 : ℝ)^gap)⁻¹) • p) =
        (radialLowCutoff (r / (2 : ℝ)^gap) ξ : ℂ) ∧
      endpointHighProfile ((tau * r⁻¹) • p) = (radialAnnularCutoff r ξ : ℂ) ∧
      endpointThickProfile ((tau * r⁻¹) • p) = (thickProductCutoff r ξ : ℂ) := by
  dsimp only
  simp only [smul_smul, tau_cancel_scale]
  refine ⟨rfl, ?_, ?_⟩
  · rw [endpointHighProfile_properties.1, mikhlinWindow, mikhlinBall_eq_radialBallBump]
    change (↑(radialBallBump (r⁻¹ • ξ) - radialBallBump ((2 : ℝ) • (r⁻¹ • ξ))) : ℂ) =
      ↑(radialBallBump (r⁻¹ • ξ) - radialBallBump ((r / 2)⁻¹ • ξ))
    rw [smul_smul, inv_div, div_eq_mul_inv]
  · rw [endpointThickProfile_apply, thickProductCutoff, thickProductCutoff]
    simp only [inv_one, radialLowCutoff, smul_smul]
    rw [inv_div]
    norm_num [div_eq_mul_inv]

def endpointPartScale (k : ℕ) : ℝ := (2 : ℝ)^k * (1 / 4)

theorem endpointPartScale_pos (k : ℕ) : 0 < endpointPartScale k := by
  unfold endpointPartScale
  positivity

theorem LowEndpointWindowsAux.endpoint_part_compact (k : ℕ) :
    HasCompactSupport (fun x : E =>
      endpointHighProfile x * endpointThickProfile ((endpointPartScale k)⁻¹ • x)) :=
  endpointHighProfile_properties.2.1.mul_right

def endpointThickPart (k : ℕ) : SchwartzMap E ℂ := by
  have dilation : ContDiff ℝ ∞ (fun x : E => (endpointPartScale k)⁻¹ • x) := by fun_prop
  exact (endpoint_part_compact k).toSchwartzMap
    ((endpointHighProfile.smooth _).mul
      ((endpointThickProfile.smooth _).comp dilation))

theorem endpointThickPart_properties (k : ℕ) :
    HasCompactSupport (endpointThickPart k : E → ℂ) ∧
      (∀ x, endpointThickPart k x ≠ 0 → 1 / 2 < ‖x‖ ∧ ‖x‖ < 2) := by
  refine ⟨endpoint_part_compact k, fun x hx => endpointHighProfile_properties.2.2 x ?_⟩
  intro zero
  apply hx
  change endpointHighProfile x * endpointThickProfile ((endpointPartScale k)⁻¹ • x) = 0
  rw [zero, zero_mul]

theorem endpointThickProfile_six_parts (x : E) :
    (∑ k : Fin 6, endpointThickPart k (endpointPartScale k • x)) = endpointThickProfile x := by
  classical
  have part (k : Fin 6) : endpointThickPart k (endpointPartScale k • x) =
      endpointHighProfile (endpointPartScale k • x) * endpointThickProfile x := by
    change endpointHighProfile (endpointPartScale k • x) *
      endpointThickProfile ((endpointPartScale k)⁻¹ • (endpointPartScale k • x)) = _
    rw [smul_smul, inv_mul_cancel₀ (endpointPartScale_pos k).ne', one_smul]
  simp_rw [part, ← Finset.sum_mul]
  by_cases zero : endpointThickProfile x = 0
  · simp only [zero, mul_zero]
  have nonzero : thickProductCutoff 1 x ≠ 0 := by
    intro h
    exact zero (by rw [endpointThickProfile_apply, h, Complex.ofReal_zero])
  have radial_support := tsupport_thickProductCutoff_subset (by norm_num : (0 : ℝ) < 1)
    (subset_tsupport _ nonzero)
  have inner_value : mikhlinBall ((1 / 4 : ℝ) • x) = 1 := by
    apply mikhlinBall.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    change (1 / 4) * ‖x‖ ≤ 1
    linarith [radial_support.2]
  have outer_value : mikhlinBall ((16 : ℝ) • x) = 0 := by
    apply mikhlinBall.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
    change 2 ≤ 16 * ‖x‖
    linarith [radial_support.1]
  have window (y : E) : endpointHighProfile y = ((mikhlinWindow y * (1 : ℝ) : ℝ) : ℂ) := by
    simpa only [mul_one] using endpointHighProfile_properties.1 y
  have collapse := mikhlin_telescope (fun _ => (1 : ℝ)) (fun _ _ _ => rfl) endpointHighProfile window
    (1 / 4) (by norm_num) x 6
  have partition : (∑ k : Fin 6, endpointHighProfile (endpointPartScale k • x)) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => endpointHighProfile (endpointPartScale n • x))]
    simpa only [endpointPartScale, show (2 : ℝ)^6 * (1 / 4) = 16 by norm_num, inner_value, outer_value,
      sub_zero, Complex.ofReal_one, mul_one] using collapse
  rw [partition, one_mul]

private theorem schwartz_6_sum_apply (f : Fin 6 → SchwartzMap E ℂ) (ξ : E) :
    (∑ k, f k) ξ = ∑ k, f k ξ := by
  rw [sum_apply]

private theorem endpointThick_windowTest_six_parts (f : SchwartzMap E ℂ) (t : ℝ) :
    windowTest endpointThickProfile f t =
      ∑ k : Fin 6, windowTest (endpointThickPart k) f (endpointPartScale k * t) := by
  apply (fourierCLE ℂ (SchwartzMap E ℂ)).injective
  ext ξ : 1
  rw [map_sum, schwartz_6_sum_apply]
  change 𝓕 (windowTest endpointThickProfile f t : E → ℂ) ξ =
    ∑ k : Fin 6, 𝓕 (windowTest (endpointThickPart k) f (endpointPartScale k * t) : E → ℂ) ξ
  simp_rw [windowTest_fourier, ← smul_smul, ← Finset.mul_sum, endpointThickProfile_six_parts]

theorem shiftedEndpointThickWindow_six_parts (f : SchwartzMap E ℂ) {t : ℝ} (ht : 0 < t) (x : E) :
    shiftedWindowOperator endpointThickProfile f t 0 x =
      ∑ k : Fin 6, shiftedWindowOperator (endpointThickPart k) f (endpointPartScale k * t) 0 x := by
  have at_zero (a : SchwartzMap E ℂ) {s : ℝ} (hs : 0 < s) :
      shiftedWindowOperator a f s 0 x = windowTest a f s x := by
    simpa only [neg_zero, zero_div, smul_zero, sub_zero] using
      (windowTest_translate a f s 0 hs x (0 : E)).symm
  rw [at_zero _ ht, endpointThick_windowTest_six_parts, schwartz_6_sum_apply]
  exact Finset.sum_congr rfl fun k _ => (at_zero _ (mul_pos (endpointPartScale_pos k) ht)).symm

end AnalysisFormalization.A05
