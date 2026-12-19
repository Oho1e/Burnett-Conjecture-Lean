module

public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.CMBilinearDualInputs
public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.CMBilinearDualSpectrum
public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.MikhlinApplications

@[expose] public section

/-! # A linear multiplier acting at the bilinear output frequency -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open MeasureTheory AnalysisFormalization.Fourier
open scoped ContDiff ENNReal FourierTransform

theorem joint_bilinear_outer_schwartz_bound (r : ℝ) (hr : 1 < r)
    (c : E → ℝ) (hc : ContDiffOn ℝ ∞ c {ξ | ξ ≠ 0})
    (hch : ∀ t : ℝ, 0 < t → ∀ ξ, c (t • ξ) = c ξ) :
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∃ D : ℝ, (∀ ξ, ‖c ξ‖ ≤ D) ∧
      ∀ (m : Joint → ℝ), Measurable m →
        ∀ (d : ℝ), (∀ y, ‖m y‖ ≤ d) → ∀ (f g : SchwartzMap E ℂ),
          MemLp (jointBilinear m f g) (ENNReal.ofReal r) volume →
          MemLp (jointBilinear (fun y => c (y.1 + y.2) * m y) f g) (ENNReal.ofReal r) volume ∧
            eLpNorm (jointBilinear (fun y => c (y.1 + y.2) * m y) f g) (ENNReal.ofReal r) volume ≤
              L * eLpNorm (jointBilinear m f g) (ENNReal.ofReal r) volume := by
  let P := ENNReal.ofReal r
  let _ : Fact (1 ≤ P) := ⟨by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.le⟩
  obtain ⟨M, S, C, hM, norm_S, agree, _⟩ := homogeneous_multiplier_all_Lp c hc hch r hr
  have measurable_c : Measurable c := measurable_of_continuousOn_compl_singleton 0 hc.continuousOn
  refine ⟨ENNReal.ofReal (max C 0), ENNReal.ofReal_lt_top, M.bound, ?_, ?_⟩
  · intro ξ
    simpa only [hM, Complex.norm_real] using M.norm_le ξ
  intro m hm d hd f g hfg
  let u := jointBilinear m f g
  obtain ⟨h₂, output⟩ := jointBilinear_fourierMultiplier_output m hm hd c measurable_c M hM f g
  let v := hfg.toLp u
  have representative : (S v : E → ℂ) =ᵐ[volume] jointBilinear (fun y => c (y.1 + y.2) * m y) f g :=
    (agree u h₂ hfg).trans output
  have norm_v : ‖S v‖ ≤ max C 0 * ‖v‖ :=
    (norm_S v).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
  have bound : ‖S v‖ₑ ≤ ENNReal.ofReal (max C 0) * ‖v‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (le_max_right C 0)]
    exact ENNReal.ofReal_le_ofReal norm_v
  refine ⟨(Lp.memLp (S v)).ae_eq representative, ?_⟩
  rw [← eLpNorm_congr_ae representative, ← Lp.eNorm_def, ← Lp.eNorm_toLp hfg]
  exact bound

theorem joint_spectral_bilinear_outer_bound (p s r : ℝ) (hp : 1 < p) (hs : 1 < s) (hr : 1 < r)
    (he : r⁻¹ = p⁻¹ + s⁻¹)
    (m : Joint → ℝ) (hm : ContDiffOn ℝ ∞ m {y | y ≠ 0})
    (hmh : ∀ t : ℝ, 0 < t → ∀ y, m (t • y) = m y)
    (c : E → ℝ) (hc : ContDiffOn ℝ ∞ c {ξ | ξ ≠ 0})
    (hch : ∀ t : ℝ, 0 < t → ∀ ξ, c (t • ξ) = c ξ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (F G : E → ℂ),
      ContDiffOn ℝ ∞ F {ξ | ξ ≠ 0} → ContDiffOn ℝ ∞ G {ξ | ξ ≠ 0} →
      Integrable F → Integrable G →
      MemLp (𝓕⁻ F) (ENNReal.ofReal p) volume → MemLp (𝓕⁻ G) (ENNReal.ofReal s) volume →
      MemLp (jointSpectralBilinear (fun y => c (y.1 + y.2) * m y) F G) (ENNReal.ofReal r) volume ∧
        eLpNorm (jointSpectralBilinear (fun y => c (y.1 + y.2) * m y) F G) (ENNReal.ofReal r) volume ≤
          C * (eLpNorm (𝓕⁻ F) (ENNReal.ofReal p) volume * eLpNorm (𝓕⁻ G) (ENNReal.ofReal s) volume) := by
  obtain ⟨measurable_m, d, hd⟩ := homogeneous_joint_symbol_measurable_bounded m hm hmh
  obtain ⟨K, finite_K, bilinear⟩ := joint_bilinear_bound p s r hp hs hr he m hm hmh
  obtain ⟨L, finite_L, D, hD, outer⟩ := joint_bilinear_outer_schwartz_bound r hr c hc hch
  have measurable_c : Measurable c := measurable_of_continuousOn_compl_singleton 0 hc.continuousOn
  let a (y : Joint) := c (y.1 + y.2) * m y
  have measurable_a : Measurable a := (measurable_c.comp (measurable_fst.add measurable_snd)).mul measurable_m
  have bound_a (y : Joint) : ‖a y‖ ≤ D * d := by
    change ‖c (y.1 + y.2) * m y‖ ≤ D * d
    rw [norm_mul]
    exact mul_le_mul (hD _) (hd y) (norm_nonneg _) ((norm_nonneg (c 0)).trans (hD 0))
  have finite := ENNReal.mul_lt_top finite_L finite_K
  refine ⟨L * K, finite, joint_spectral_bilinear_of_schwartz_bound hp hs a measurable_a bound_a finite ?_⟩
  intro f g
  obtain ⟨in_Lp, bnd⟩ := bilinear f g
  obtain ⟨output_Lp, output_bound⟩ := outer m measurable_m d hd f g in_Lp
  exact ⟨output_Lp, output_bound.trans ((mul_le_mul' (le_refl L) bnd).trans_eq (mul_assoc _ _ _).symm)⟩

end AnalysisFormalization.A02.FrequencySplit
