module

public import AnalysisFormalization.Analysis.CubicEnergy.CompleteEnergy.CompactFrequencyRegularization
public import AnalysisFormalization.Analysis.CubicEnergy.CompleteEnergy.CompleteCubicEuclidean
public import AnalysisFormalization.Analysis.Fourier.FixedInfraredSchwartz
public import AnalysisFormalization.Analysis.GaugeProjection.GaugeProjectionSymbol

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 3500

noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open Filter Metric AnalysisFormalization.RicciSymbol AnalysisFormalization.Analysis.SignedFourierWindow
open AnalysisFormalization.P01 (gaugeProjectionInfrared gaugeProjectionInfrared_contDiff
  gaugeProjectionInfrared_zero gaugeProjectionInfrared_one)
open scoped ContDiff Topology

private def cubicInfraredReferenceCut : SchwartzMap E ℂ := by
  let profile (ξ : E) : ℂ := ((1 - gaugeProjectionInfrared (tau * ‖ξ‖) : ℝ) : ℂ)
  have tauPos : 0 < tau := mul_pos (by norm_num) Real.pi_pos
  have compact : HasCompactSupport profile := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (2 / tau))
    intro ξ hξ
    by_contra outside
    rw [mem_closedBall_zero_iff] at outside
    have large : 2 ≤ tau * ‖ξ‖ := by
      have h := (div_lt_iff₀ tauPos).mp (lt_of_not_ge outside)
      simpa only [mul_comm] using h.le
    exact hξ (by simp [profile, gaugeProjectionInfrared_one large])
  have smooth : ContDiff ℝ ∞ profile := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξ : ξ = 0
    · have openLow : IsOpen {y : E | tau * ‖y‖ < (1 : ℝ)} :=
        isOpen_lt (continuous_const.mul continuous_norm) continuous_const
      have near := openLow.mem_nhds (show ξ ∈ {y : E | tau * ‖y‖ < (1 : ℝ)} by simp [hξ])
      refine (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [near] with y hy
      have small : tau * ‖y‖ < (1 : ℝ) := hy
      simp [profile, gaugeProjectionInfrared_zero small.le]
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
        (contDiffAt_const.sub (gaugeProjectionInfrared_contDiff.contDiffAt.comp ξ
          (contDiffAt_const.mul (contDiffAt_id.norm ℝ hξ))))
  exact compact.toSchwartzMap smooth

private theorem cubicInfraredReferenceCut_real (ξ : E) :
    ((cubicInfraredReferenceCut ξ).re : ℂ) = cubicInfraredReferenceCut ξ := by
  change (((1 - gaugeProjectionInfrared (tau * ‖ξ‖) : ℝ) : ℂ).re : ℂ) =
    ((1 - gaugeProjectionInfrared (tau * ‖ξ‖) : ℝ) : ℂ)
  rw [Complex.ofReal_re]

private theorem cubicInfraredReferenceCut_profile (ζ : E) :
    fixedRadianProfile cubicInfraredReferenceCut ζ = 1 - gaugeProjectionInfrared ‖ζ‖ := by
  have hτ : 0 < tau := mul_pos (by norm_num) Real.pi_pos
  have hnorm : tau * ‖tau⁻¹ • ζ‖ = ‖ζ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le), ← mul_assoc,
      mul_inv_cancel₀ hτ.ne', one_mul]
  change ((1 - gaugeProjectionInfrared (tau * ‖tau⁻¹ • ζ‖) : ℝ) : ℂ).re = _
  rw [Complex.ofReal_re, hnorm]

private theorem cubicInfraredReferenceCut_plateau :
    ∀ᶠ ζ in 𝓝 (0 : E), fixedRadianProfile cubicInfraredReferenceCut ζ = 1 := by
  have h : (0 : E) ∈ {ζ : E | ‖ζ‖ < (1 : ℝ)} := by simp
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with ζ hζ
  have hsmall : ‖ζ‖ < (1 : ℝ) := hζ
  rw [cubicInfraredReferenceCut_profile, gaugeProjectionInfrared_zero hsmall.le, sub_zero]

private theorem cubicInfraredReferenceCut_outside (ζ : E) (hζ : 2 < ‖ζ‖) :
    fixedRadianProfile cubicInfraredReferenceCut ζ = 0 := by
  rw [cubicInfraredReferenceCut_profile, gaugeProjectionInfrared_one hζ.le, sub_self]

/-- Continuity of the complete radian Fourier energy on real Schwartz fields.
The inhomogeneous estimate covers smooth real modifications of the symbol
supported in a bounded frequency region. -/
theorem completeRadianCubic_continuity {J : Type} [Fintype J]
    (c : EnergyIndex J → J → ℝ)
    (hc : ∀ a d i j l, c ((a, d), (i, j)) l = c ((d, a), (j, i)) l)
    (q : Index → Index → J → J → J → ℝ) (b : E → ℝ)
    (hb : ContDiffOn ℝ ∞ b {ζ | ζ ≠ 0})
    (hom : ∀ t : ℝ, 0 < t → ∀ ζ, b (t • ζ) = t * b ζ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ u v : RealEnergyField J,
      |completeCubicEnergy c q b u - completeCubicEnergy c q b v| ≤
        C * euclideanFieldGradientL3 (↑(u - v) : J → SchwartzMap E ℂ) *
          (euclideanFieldGradientL3 (u : J → SchwartzMap E ℂ) +
            euclideanFieldGradientL3 (v : J → SchwartzMap E ℂ)) ^ 2) ∧
    (∀ r : E → ℝ, ContDiff ℝ ∞ r → (∃ R : ℝ, ∀ ζ, R < ‖ζ‖ → r ζ = b ζ) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : RealEnergyField J,
        |completeCubicEnergy c q r u - completeCubicEnergy c q r v| ≤
          C * euclideanFieldW13 (↑(u - v) : J → SchwartzMap E ℂ) *
            (euclideanFieldW13 (u : J → SchwartzMap E ℂ) +
              euclideanFieldW13 (v : J → SchwartzMap E ℂ)) ^ 2) := by
  refine ⟨complete_cubic_energy_difference_euclidean c hc q b hb hom, ?_⟩
  intro r hr hAgree
  obtain ⟨R, hR⟩ := hAgree
  exact compact_frequency_regularization_continuity c hc q
    cubicInfraredReferenceCut cubicInfraredReferenceCut_real cubicInfraredReferenceCut_plateau
    2 cubicInfraredReferenceCut_outside b r hb hom hr R hR

end AnalysisFormalization.A02.FrequencySplit
