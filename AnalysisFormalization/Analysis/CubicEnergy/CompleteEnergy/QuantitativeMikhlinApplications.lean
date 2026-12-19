module

public import AnalysisFormalization.Analysis.CubicEnergy.CompleteEnergy.QuantitativeMikhlin
public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.MikhlinApplications
public import AnalysisFormalization.Analysis.CubicEnergy.CompleteEnergy.SymbolSeminormLow

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open AnalysisFormalization.Analysis.SignedFourierWindow
open MeasureTheory Metric AnalysisFormalization.Fourier AnalysisFormalization.RicciSymbol
open scoped ContDiff ENNReal

/-- The quantitative bound extends to the entire complex Lᵖ space and
retains the pointwise Fourier action on Schwartz tests almost everywhere. -/
theorem homogeneous_multiplier_all_Lp_sphere_bound (p : ℝ) (hp : 1<p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : E → ℝ), ContDiffOn ℝ ∞ m {ξ | ξ ≠ 0} →
      (∀ t : ℝ, 0<t → ∀ ξ, m (t • ξ) = m ξ) → ∀ D : ℝ, 0 ≤ D →
      (∀ n : ℕ, n ≤ 6 → ∀ ξ ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ n m ξ‖ ≤ D) →
      let P := ENNReal.ofReal p
      letI : Fact (1 ≤ P) := ⟨by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le⟩
      ∃ (M : BoundedSymbol E) (S : Lp ℂ P (volume : Measure E) →L[ℂ] Lp ℂ P volume),
        (∀ ξ, M ξ = (m ξ : ℂ)) ∧ (∀ f, ‖S f‖ ≤ C * D * ‖f‖) ∧
        (∀ (f : E → ℂ) (h₂ : MemLp f 2 volume) (hp' : MemLp f P volume),
          (S (hp'.toLp f) : E → ℂ) =ᵐ[volume] (fourierMultiplier M (h₂.toLp f) : E → ℂ)) ∧
        (∀ f : SchwartzMap E ℂ, (S (f.toLp P volume) : E → ℂ) =ᵐ[volume] radianAction m f) := by
  obtain ⟨C, C_finite, bound⟩ := homogeneous_multiplier_intersection_sphere_bound p hp
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro m hm hom D D_nonneg jets P
  let : Fact (1 ≤ P) := ⟨by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨M, hM⟩ := mikhlin_bounded_symbol m hm hom
  let K := C * ENNReal.ofReal D
  have K_finite : K < ⊤ := ENNReal.mul_lt_top C_finite ENNReal.ofReal_lt_top
  obtain ⟨S, boundS, agrees⟩ := mikhlin_extend_from_intersection P ENNReal.ofReal_ne_top
    (fourierMultiplier M) K K_finite (fun f hf₂ hfp => (bound m hm hom D D_nonneg jets M hM f hf₂ hfp).2)
  refine ⟨M, S, hM, fun f => ?_, agrees, fun f => ?_⟩
  · simpa only [K, ENNReal.toReal_mul, ENNReal.toReal_ofReal D_nonneg] using boundS f
  · exact (agrees f (f.memLp 2 volume) (f.memLp P volume)).trans (mikhlin_action_test m M hM hom f)

/-- One constant controls the angular factors for all four coordinate indices. -/
theorem angularComponent_schwartz_sphere_bound (p : ℝ) (hp : 1<p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (b : E → ℝ), ContDiffOn ℝ ∞ b {ξ | ξ ≠ 0} →
      (∀ (t : ℝ), 0<t → ∀ ξ, b (t • ξ) = t*b ξ) → ∀ D : ℝ, 0 ≤ D →
      (∀ n : ℕ, n ≤ 6 → ∀ ξ ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ n b ξ‖ ≤ D) →
      ∀ (j : Index) (f : SchwartzMap E ℂ),
        eLpNorm (radianAction (angularComponent b j) f) (ENNReal.ofReal p) volume ≤
          C * ENNReal.ofReal D * eLpNorm (f : E → ℂ) (ENNReal.ofReal p) volume := by
  obtain ⟨C, C_finite, bound⟩ := homogeneous_multiplier_intersection_sphere_bound p hp
  obtain ⟨J, J_nonneg, angularJet⟩ := angular_component_sphere_jet 6
  refine ⟨C * ENNReal.ofReal J, ENNReal.mul_lt_top C_finite ENNReal.ofReal_lt_top, ?_⟩
  intro b hb bHom D D_nonneg bJet j f
  let m := angularComponent b j
  have smooth : ContDiffOn ℝ ∞ m {ξ | ξ ≠ 0} := angularComponent_contDiffOn b hb j
  have homogeneous : ∀ t : ℝ, 0 < t → ∀ ξ, m (t • ξ) = m ξ := angularComponent_scale bHom j
  obtain ⟨M, formula⟩ := mikhlin_bounded_symbol m smooth homogeneous
  have estimate :=
    (bound m smooth homogeneous (J * D) (mul_nonneg J_nonneg D_nonneg)
      (angularJet b hb D D_nonneg bJet j) M formula f (f.memLp 2 volume) (f.memLp _ volume)).2
  rw [← eLpNorm_congr_ae (mikhlin_action_test m M formula homogeneous f)]
  simpa only [SchwartzMap.toLp, ENNReal.ofReal_mul J_nonneg, mul_assoc] using estimate

end AnalysisFormalization.A02.FrequencySplit
