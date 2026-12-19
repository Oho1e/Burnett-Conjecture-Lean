module

public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.CMBilinearDualBound
public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.CMBilinearDualCutoffLp

@[expose] public section

/-! # Bilinear bounds for inputs specified by integrable spectra -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open AnalysisFormalization.Analysis.CenteredMaximal
open AnalysisFormalization.Analysis.ShiftedFourierWindow
open AnalysisFormalization.Analysis.SignedFourierWindow
open MeasureTheory Metric Filter CMBilinearDual
open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace Topology

def CMBilinearDualInputsAux.spectralPhase (x : E) (y : Joint) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * (inner ℝ y.1 x + inner ℝ y.2 x)) : ℂ) * Complex.I)

open CMBilinearDualInputsAux

def CMBilinearDualInputsAux.spectralDensity (m : Joint → ℝ) (F G : E → ℂ) (x : E) (y : Joint) : ℂ :=
  (m y : ℂ) * (spectralPhase x y * (F y.1 * G y.2))

def jointSpectralBilinear (m : Joint → ℝ) (F G : E → ℂ) (x : E) : ℂ :=
  ∫ y, spectralDensity m F G x y

theorem jointSpectralBilinear_schwartz (m : Joint → ℝ) (f g : SchwartzMap E ℂ) :
    jointSpectralBilinear m (𝓕 (f : E → ℂ)) (𝓕 (g : E → ℂ)) = jointBilinear m f g := rfl

private theorem spectralDensity_integrable (m : Joint → ℝ) (hm : Measurable m)
    {D : ℝ} (hD : ∀ y, ‖m y‖ ≤ D) {F G : E → ℂ} (hiF : Integrable F) (hiG : Integrable G)
    (x : E) : Integrable (spectralDensity m F G x) := by
  have phase_norm (y : Joint) : ‖spectralPhase x y‖ = 1 := by
    simp [spectralPhase, Complex.norm_exp]
  have phase_continuous : Continuous (spectralPhase x) := by
    unfold spectralPhase
    fun_prop
  have factor_measurable : Measurable (fun y => (m y : ℂ) * spectralPhase x y) :=
    (Complex.continuous_ofReal.measurable.comp hm).mul phase_continuous.measurable
  have integrable := (hiF.mul_prod hiG).bdd_mul factor_measurable.aestronglyMeasurable
    (Eventually.of_forall fun y => by
      simpa only [norm_mul, phase_norm, mul_one, Complex.norm_real] using hD y)
  refine integrable.congr (Eventually.of_forall fun y => ?_)
  simp only [spectralDensity, mul_assoc]

theorem jointSpectralBilinear_tendsto_annular (m : Joint → ℝ) (hm : Measurable m)
    {D : ℝ} (hD : ∀ y, ‖m y‖ ≤ D) (F G : E → ℂ)
    (fS : ContDiffOn ℝ ∞ F {ξ | ξ ≠ 0}) (gS : ContDiffOn ℝ ∞ G {ξ | ξ ≠ 0})
    (hiF : Integrable F) (hiG : Integrable G) (x : E) :
    Tendsto (fun n => jointBilinear m (annularInput F fS n) (annularInput G gS n) x)
      atTop (𝓝 (jointSpectralBilinear m F G x)) := by
  let A := spectralDensity m F G x
  let w (n : ℕ) (y : Joint) := (inputAnnularMask n y.1 : ℂ) * (inputAnnularMask n y.2 : ℂ)
  have integrable_A : Integrable A := spectralDensity_integrable m hm hD hiF hiG x
  have continuous_w (n : ℕ) : Continuous (w n) :=
    (Complex.continuous_ofReal.comp ((inputAnnularMask_contDiff n).continuous.comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp ((inputAnnularMask_contDiff n).continuous.comp continuous_snd))
  have bound_w (n : ℕ) (y : Joint) : ‖w n y‖ ≤ 1 := by
    simp only [w, norm_mul, Complex.norm_real]
    exact (mul_le_mul_of_nonneg_right (inputAnnularMask_norm_le n y.1) (norm_nonneg _)).trans
      (by simpa only [one_mul] using inputAnnularMask_norm_le n y.2)
  have input_ne : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 :=
    (Set.countable_singleton (0 : E)).ae_notMem volume
  have first_ne : ∀ᵐ y ∂(volume : Measure Joint), y.1 ≠ 0 := by
    rw [Measure.volume_eq_prod E E]
    exact Measure.quasiMeasurePreserving_fst.ae input_ne
  have second_ne : ∀ᵐ y ∂(volume : Measure Joint), y.2 ≠ 0 := by
    rw [Measure.volume_eq_prod E E]
    exact Measure.quasiMeasurePreserving_snd.ae input_ne
  have pointwise : ∀ᵐ y ∂(volume : Measure Joint), Tendsto (fun n => w n y * A y) atTop (𝓝 (A y)) := by
    filter_upwards [first_ne, second_ne] with y hy hz
    apply tendsto_const_nhds.congr'
    filter_upwards [inputAnnularMask_eventually_one hy, inputAnnularMask_eventually_one hz] with n hn hn'
    simp only [w, hn, hn', Complex.ofReal_one, one_mul]
  have convergence := tendsto_integral_of_dominated_convergence (F := fun n y => w n y * A y)
    (fun y => ‖A y‖) (fun n => (continuous_w n).aestronglyMeasurable.mul integrable_A.aestronglyMeasurable)
    integrable_A.norm (fun n => Eventually.of_forall fun y => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (bound_w n y)) pointwise
  refine convergence.congr fun n => ?_
  apply integral_congr_ae
  filter_upwards with y
  unfold w A spectralDensity spectralPhase testCarrier
  rw [annularInput_fourier, annularInput_fourier]
  ring

private theorem annularInput_norm_tendsto (F : E → ℂ) (hF : ContDiffOn ℝ ∞ F {ξ | ξ ≠ 0})
    (hiF : Integrable F) {p : ℝ} (hp : 1 < p) (hu : MemLp (𝓕⁻ F) (ENNReal.ofReal p) volume) :
    Tendsto (fun n => eLpNorm (annularInput F hF n : E → ℂ) (ENNReal.ofReal p) volume) atTop
      (𝓝 (eLpNorm (𝓕⁻ F) (ENNReal.ofReal p) volume)) := by
  let P := ENNReal.ofReal p
  let _ : Fact (1 ≤ P) := ⟨by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le⟩
  let v := fun n => (annularInput F hF n).toLp P volume
  have convergence : Tendsto v atTop (𝓝 (hu.toLp (𝓕⁻ F))) := by
    apply Lp.tendsto_Lp_of_tendsto_eLpNorm (𝓕⁻ F) hu
    have represented (n : ℕ) : eLpNorm ((v n : E → ℂ) - 𝓕⁻ F) P volume =
        eLpNorm ((annularInput F hF n : E → ℂ) - 𝓕⁻ F) P volume :=
      eLpNorm_congr_ae (((annularInput F hF n).coeFn_toLp P volume).sub EventuallyEq.rfl)
    exact (annularInput_tendsto_eLpNorm F hF hiF hp hu).congr fun n => (represented n).symm
  have norm_v (n : ℕ) : ‖v n‖ₑ = eLpNorm (annularInput F hF n : E → ℂ) P volume :=
    Lp.eNorm_toLp ((annularInput F hF n).memLp P volume)
  simpa only [Function.comp_def, norm_v, Lp.eNorm_toLp] using
    (continuous_eNorm.tendsto (hu.toLp (𝓕⁻ F))).comp convergence

theorem joint_spectral_bilinear_of_schwartz_bound {p s r : ℝ} (hp : 1 < p) (hs : 1 < s)
    (m : Joint → ℝ) (hm : Measurable m) {D : ℝ} (hD : ∀ y, ‖m y‖ ≤ D)
    {C : ℝ≥0∞} (hC : C < ⊤)
    (bound : ∀ f g : SchwartzMap E ℂ,
      MemLp (jointBilinear m f g) (ENNReal.ofReal r) volume ∧
      eLpNorm (jointBilinear m f g) (ENNReal.ofReal r) volume ≤
        C * (eLpNorm (f : E → ℂ) (ENNReal.ofReal p) volume * eLpNorm (g : E → ℂ) (ENNReal.ofReal s) volume))
    (F G : E → ℂ) (fS : ContDiffOn ℝ ∞ F {ξ | ξ ≠ 0}) (gS : ContDiffOn ℝ ∞ G {ξ | ξ ≠ 0})
    (hiF : Integrable F) (hiG : Integrable G)
    (hpF : MemLp (𝓕⁻ F) (ENNReal.ofReal p) volume) (hsG : MemLp (𝓕⁻ G) (ENNReal.ofReal s) volume) :
    MemLp (jointSpectralBilinear m F G) (ENNReal.ofReal r) volume ∧
      eLpNorm (jointSpectralBilinear m F G) (ENNReal.ofReal r) volume ≤
        C * (eLpNorm (𝓕⁻ F) (ENNReal.ofReal p) volume * eLpNorm (𝓕⁻ G) (ENNReal.ofReal s) volume) := by
  let f := annularInput F fS
  let g := annularInput G gS
  let u := fun n => jointBilinear m (f n) (g n)
  have measurable_u (n : ℕ) : AEStronglyMeasurable (u n) volume :=
    (bound (f n) (g n)).1.aestronglyMeasurable
  have convergence : ∀ᵐ x ∂(volume : Measure E),
      Tendsto (fun n => u n x) atTop (𝓝 (jointSpectralBilinear m F G x)) :=
    Eventually.of_forall (jointSpectralBilinear_tendsto_annular m hm hD F G fS gS hiF hiG)
  have measurable_limit := aestronglyMeasurable_of_tendsto_ae atTop measurable_u convergence
  have norm_f := annularInput_norm_tendsto F fS hiF hp hpF
  have norm_g := annularInput_norm_tendsto G gS hiG hs hsG
  have norm_limit := ENNReal.Tendsto.const_mul (a := C)
    (ENNReal.Tendsto.mul norm_f (Or.inr hsG.eLpNorm_lt_top.ne) norm_g (Or.inr hpF.eLpNorm_lt_top.ne))
    (Or.inr hC.ne)
  have limit_bound : eLpNorm (jointSpectralBilinear m F G) (ENNReal.ofReal r) volume ≤
      C * (eLpNorm (𝓕⁻ F) (ENNReal.ofReal p) volume * eLpNorm (𝓕⁻ G) (ENNReal.ofReal s) volume) :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm measurable_u _ measurable_limit convergence).trans
      ((liminf_le_liminf (Eventually.of_forall fun n => (bound (f n) (g n)).2)).trans_eq norm_limit.liminf_eq)
  exact ⟨memLp_iff.mpr (limit_bound.trans_lt
    (ENNReal.mul_lt_top hC (ENNReal.mul_lt_top hpF.eLpNorm_lt_top hsG.eLpNorm_lt_top))), limit_bound⟩

theorem joint_spectral_bilinear_bound (p s r : ℝ) (hp : 1 < p) (hs : 1 < s) (hr : 1 < r)
    (he : r⁻¹ = p⁻¹ + s⁻¹)
    (m : Joint → ℝ) (hm : ContDiffOn ℝ ∞ m {y | y ≠ 0})
    (hh : ∀ t : ℝ, 0 < t → ∀ y, m (t • y) = m y) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (F G : E → ℂ),
      ContDiffOn ℝ ∞ F {ξ | ξ ≠ 0} → ContDiffOn ℝ ∞ G {ξ | ξ ≠ 0} →
      Integrable F → Integrable G →
      MemLp (𝓕⁻ F) (ENNReal.ofReal p) volume → MemLp (𝓕⁻ G) (ENNReal.ofReal s) volume →
      MemLp (jointSpectralBilinear m F G) (ENNReal.ofReal r) volume ∧
        eLpNorm (jointSpectralBilinear m F G) (ENNReal.ofReal r) volume ≤
          C * (eLpNorm (𝓕⁻ F) (ENNReal.ofReal p) volume * eLpNorm (𝓕⁻ G) (ENNReal.ofReal s) volume) := by
  obtain ⟨measurable_m, _, bounded_m⟩ := homogeneous_joint_symbol_measurable_bounded m hm hh
  obtain ⟨C, hC, bound⟩ := joint_bilinear_bound p s r hp hs hr he m hm hh
  exact ⟨C, hC, joint_spectral_bilinear_of_schwartz_bound hp hs m measurable_m bounded_m hC bound⟩

theorem joint_spectral_bilinear_sphere_bound (p s r : ℝ) (hp : 1 < p) (hs : 1 < s) (hr : 1 < r)
    (he : r⁻¹ = p⁻¹ + s⁻¹) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ (m : Joint → ℝ), ContDiffOn ℝ ∞ m {y | y ≠ 0} →
      (∀ t : ℝ, 0 < t → ∀ y, m (t • y) = m y) → ∀ (D : ℝ), 0 ≤ D →
      (∀ i : ℕ, i ≤ 15 → ∀ ξ ∈ sphere (0 : Freq8) 1,
        ‖iteratedFDeriv ℝ i (fun u => m (splitFreq u)) ξ‖ ≤ D) →
      ∀ (F G : E → ℂ), ContDiffOn ℝ ∞ F {ξ | ξ ≠ 0} → ContDiffOn ℝ ∞ G {ξ | ξ ≠ 0} →
        Integrable F → Integrable G →
        MemLp (𝓕⁻ F) (ENNReal.ofReal p) volume → MemLp (𝓕⁻ G) (ENNReal.ofReal s) volume →
        MemLp (jointSpectralBilinear m F G) (ENNReal.ofReal r) volume ∧
          eLpNorm (jointSpectralBilinear m F G) (ENNReal.ofReal r) volume ≤
            K * ENNReal.ofReal D *
              (eLpNorm (𝓕⁻ F) (ENNReal.ofReal p) volume * eLpNorm (𝓕⁻ G) (ENNReal.ofReal s) volume) := by
  obtain ⟨K, finite_K, bounds⟩ := joint_bilinear_sphere_bound p s r hp hs hr he
  refine ⟨K, finite_K, fun m hm hh D hD derivatives => ?_⟩
  obtain ⟨measurable_m, _, bounded_m⟩ := homogeneous_joint_symbol_measurable_bounded m hm hh
  exact joint_spectral_bilinear_of_schwartz_bound hp hs m measurable_m bounded_m
    (ENNReal.mul_lt_top finite_K ENNReal.ofReal_lt_top) (bounds m hm hh D hD derivatives)

end AnalysisFormalization.A02.FrequencySplit
