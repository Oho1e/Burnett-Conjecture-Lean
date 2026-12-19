module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.AmplitudePartialDerivatives
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.MultilinearCoordinateBounds
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.DirectionalAmplitudeExtraction
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.ScaledAmplitudeWindowJets
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.FixedWindowRepresentation

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A03

open Metric Set AnalysisFormalization.A02.FrequencySplit
open scoped ContDiff NNReal

theorem scaled_amplitude_budget_of_partials (amp : E → E → E → ℂ)
    (smooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (N : ℕ) (M : ℝ≥0) (budget : AmplitudePartialBudget amp N M) :
    ScaledAmplitudeBudget amp N (12 ^ N * (M : ℝ)) := by
  intro k order x y ξ
  have entry := amplitude_opNorm_le_of_axis_bounds
    (iteratedFDeriv ℝ k (scaledAmplitude amp x y ξ) 0)
    (fun choices => scaled_amplitude_coordinate_bound amp smooth N M budget k order x y ξ choices)
  rw [mul_assoc]
  exact entry.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) order) (by positivity))

def cutAmplitudeJetFactor (ψ : ContDiffBump (0 : E)) (k : ℕ) : ℝ≥0 :=
  ⟨windowJetFactor (ψ.hasCompactSupport.toSchwartzMap ψ.contDiff) k ^ 2 * 12 ^ k, by positivity⟩

theorem window_amplitude_scaled_budget (ψ : ContDiffBump (0 : E)) (amp : E → E → E → ℂ)
    (smooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (N : ℕ) (M : ℝ≥0) (budget : AmplitudePartialBudget amp N M) :
    ScaledAmplitudeBudget (freezingWindowAmplitude ψ amp) N (cutAmplitudeJetFactor ψ N * M : ℝ≥0) := by
  let window : SchwartzMap E ℝ := ψ.hasCompactSupport.toSchwartzMap ψ.contDiff
  have cropped := (scaled_amplitude_budget_of_partials amp smooth N M budget).window window smooth
  change ScaledAmplitudeBudget _ N ((windowJetFactor window N ^ 2 * 12 ^ N) * (M : ℝ))
  rw [mul_assoc]
  exact cropped

theorem window_amplitude_partial_budget (ψ : ContDiffBump (0 : E)) (amp : E → E → E → ℂ)
    (smooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (N : ℕ) (M : ℝ≥0) (budget : AmplitudePartialBudget amp N M) :
    AmplitudePartialBudget (freezingWindowAmplitude ψ amp) N (cutAmplitudeJetFactor ψ N * M) :=
  amplitude_partial_budget_of_scaled_jets _ (freezingWindowAmplitude_smooth ψ amp smooth) N _
    (window_amplitude_scaled_budget ψ amp smooth N M budget)

theorem window_amplitude_qualitative (ψ : ContDiffBump (0 : E)) (amp : E → E → E → ℂ)
    (smooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (estimates : AmplitudePartialEstimates amp) :
    CompactRadianTwoPointOrderOne (freezingWindowAmplitude ψ amp) ψ.rOut ψ.rOut ∧
      RadianOrdinaryDirectionalAmplitudeBounds (freezingWindowAmplitude ψ amp) := by
  have cropped := freezingWindowAmplitude_smooth ψ amp smooth
  have per (k : ℕ) : ∃ M : ℝ, ScaledAmplitudeBudget (freezingWindowAmplitude ψ amp) k M := by
    obtain ⟨M, bound⟩ := estimates.finite k
    exact ⟨_, window_amplitude_scaled_budget ψ amp smooth k M bound⟩
  exact ⟨⟨cropped, freezingWindowAmplitude_outputSupport ψ amp, freezingWindowAmplitude_inputSupport ψ amp,
    orderOneInputDeriv_of_scaledAmplitudeBudget cropped per⟩,
    radian_ordinary_directional_amplitude_bounds_of_scaled _ cropped per⟩

theorem window_amplitude_finite_budget (ψ : ContDiffBump (0 : E)) (amp : E → E → E → ℂ)
    (smooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (N : ℕ) (hN : 16 ≤ N) (M : ℝ≥0) (budget : AmplitudePartialBudget amp N M) :
    let cap := cutAmplitudeJetFactor ψ N * M
    RadianFiniteDirectionalAmplitudeBudget (freezingWindowAmplitude ψ amp) N cap ∧
      ∀ H : ℝ, RadianAmplitudeLowFrequencyJetBudget H (freezingWindowAmplitude ψ amp) (cap * (1 + max H 0)) := by
  intro cap
  have scaled := window_amplitude_scaled_budget ψ amp smooth N M budget
  exact ⟨radian_finite_directional_amplitude_budget_of_scaled _
    (freezingWindowAmplitude_smooth ψ amp smooth) N _ scaled, fun H => scaled.lowFrequency H hN⟩

end AnalysisFormalization.A03
