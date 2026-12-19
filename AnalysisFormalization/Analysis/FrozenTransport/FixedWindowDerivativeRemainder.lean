module

public import AnalysisFormalization.Analysis.Fourier.RadianCoordinateDerivative
public import AnalysisFormalization.Analysis.Fourier.FixedInfraredSchwartz
public import AnalysisFormalization.Analysis.GaugeProjection.GaugeProjectionLp

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 3600
set_option maxHeartbeats 3200000

noncomputable section

namespace AnalysisFormalization.C02

open Filter MeasureTheory Set Metric AnalysisFormalization.Analysis.ShiftedFourierWindow
open AnalysisFormalization.Analysis.CenteredMaximal (maximalConstant maximalConstant_finite)
open AnalysisFormalization.Analysis.HminusWeightedDual (fourier_pderiv)
open AnalysisFormalization.A02.FrequencySplit (E tau windowTest windowTest_fourier windowTest_translate)
open AnalysisFormalization.A07 (coordinateDerivative fixedInfraredSchwartz)
open AnalysisFormalization.P01 (projectionInfraredAction gaugeProjectionInfrared gaugeProjectionInfrared_contDiff
  gaugeProjectionInfrared_zero gaugeProjectionInfrared_one)
open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace Topology

private theorem fixedWindowTau_positive : 0 < tau := mul_pos (by norm_num) Real.pi_pos

private def lowInfraredComplement (η : ℝ → ℝ) (p : E) : ℂ :=
  ((1 - η (tau * ‖p‖) : ℝ) : ℂ)

private theorem lowInfraredComplement_contDiff
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) {r : ℝ} (hr : 0 < r)
    (hzero : ∀ s ≤ r, η s = 0) : ContDiff ℝ ∞ (lowInfraredComplement η) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p = 0
  · have small : tau * ‖p‖ < r := by simpa [hp] using hr
    have open_low : IsOpen {q : E | tau * ‖q‖ < r} :=
      isOpen_lt (continuous_const.mul continuous_norm) continuous_const
    have near := open_low.mem_nhds (show p ∈ {q : E | tau * ‖q‖ < r} from small)
    refine (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [near] with q hq
    simp [lowInfraredComplement, hzero _ hq.le]
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (contDiffAt_const.sub (hη.contDiffAt.comp p (contDiffAt_const.mul (contDiffAt_id.norm ℝ hp))))

private theorem lowInfraredComplement_hasCompactSupport
    (η : ℝ → ℝ) {R : ℝ} (hone : ∀ s ≥ R, η s = 1) :
    HasCompactSupport (lowInfraredComplement η) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (R / tau))
  intro p hp
  by_contra outside
  rw [mem_closedBall_zero_iff] at outside
  have large : R ≤ tau * ‖p‖ := by
    have h := (div_lt_iff₀ fixedWindowTau_positive).mp (lt_of_not_ge outside)
    simpa only [mul_comm] using h.le
  exact hp (by simp [lowInfraredComplement, hone _ large])

private def lowInfraredSchwartz (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (r R : ℝ) (hr : 0 < r) (hzero : ∀ s ≤ r, η s = 0) (hone : ∀ s ≥ R, η s = 1) : SchwartzMap E ℂ :=
  (lowInfraredComplement_hasCompactSupport η hone).toSchwartzMap
    (lowInfraredComplement_contDiff η hη hr hzero)

/-- Fourier profile of the derivative of the actual inverse Fourier window. -/
private def derivativeWindow (b : Fin 4) (φ : SchwartzMap E ℂ) : SchwartzMap E ℂ :=
  FourierTransform.fourierCLE ℂ (SchwartzMap E ℂ)
    (coordinateDerivative b ((FourierTransform.fourierCLE ℂ (SchwartzMap E ℂ)).symm φ))

private theorem fourier_coordinateDerivative (b : Fin 4) (f : SchwartzMap E ℂ) (ξ : E) :
    𝓕 (coordinateDerivative b f : E → ℂ) ξ = (2 * Real.pi * Complex.I) *
      (inner ℝ ξ (EuclideanSpace.single b 1) : ℂ) * 𝓕 (f : E → ℂ) ξ := by
  have h : coordinateDerivative b f = LineDeriv.lineDerivOp (EuclideanSpace.single b (1 : ℝ)) f := rfl
  rw [h, fourier_pderiv]

private theorem derivativeWindow_apply (b : Fin 4) (φ : SchwartzMap E ℂ) (ξ : E) :
    derivativeWindow b φ ξ = (2 * Real.pi * Complex.I) *
      (inner ℝ ξ (EuclideanSpace.single b 1) : ℂ) * φ ξ := by
  let F := FourierTransform.fourierCLE ℂ (SchwartzMap E ℂ)
  let ψ := F.symm φ
  have h : F ψ = φ := F.apply_symm_apply φ
  have hψ : 𝓕 (ψ : E → ℂ) ξ = φ ξ := by
    have he := congrArg (fun v : SchwartzMap E ℂ => v ξ) h
    simpa only [F, FourierTransform.fourierCLE_apply, SchwartzMap.fourier_coe] using he
  unfold derivativeWindow
  rw [FourierTransform.fourierCLE_apply]
  rw [SchwartzMap.fourier_coe, fourier_coordinateDerivative]
  exact congrArg (fun z : ℂ => (2 * Real.pi * Complex.I) *
    (inner ℝ ξ (EuclideanSpace.single b 1) : ℂ) * z) hψ

private theorem coordinateDerivative_windowTest_one (b : Fin 4) (φ f : SchwartzMap E ℂ) :
    coordinateDerivative b (windowTest φ f 1) = windowTest (derivativeWindow b φ) f 1 := by
  apply (FourierTransform.fourierCLE ℂ (SchwartzMap E ℂ)).injective
  ext ξ
  change 𝓕 (coordinateDerivative b (windowTest φ f 1) : E → ℂ) ξ =
    𝓕 (windowTest (derivativeWindow b φ) f 1 : E → ℂ) ξ
  rw [fourier_coordinateDerivative, windowTest_fourier, windowTest_fourier,
    one_smul, derivativeWindow_apply]
  ring

/-- A fixed Schwartz frequency window and its differentiated output are
bounded on the original field's finite-exponent space. -/
theorem exists_fixedWindow_coordinateDerivative_Lp_bound
    (b : Fin 4) (φ : SchwartzMap E ℂ) (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : SchwartzMap E ℂ,
      eLpNorm (coordinateDerivative b (windowTest φ f 1) : E → ℂ) (ENNReal.ofReal p) volume ≤
        C * eLpNorm (f : E → ℂ) (ENNReal.ofReal p) volume := by
  let ψ := derivativeWindow b φ
  obtain ⟨K, hK, hWindow⟩ := maximalShiftedWindow_Lp ψ
  let C := K * maximalConstant p ^ (1 / p)
  have hC : C < ⊤ := ENNReal.mul_lt_top hK
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (maximalConstant_finite p).ne)
  refine ⟨C, hC, fun f => ?_⟩
  rw [coordinateDerivative_windowTest_one]
  have pointwise (x : E) : ‖windowTest ψ f 1 x‖ₑ ≤ maximalShiftedWindow ψ f 0 x := by
    have eq := windowTest_translate ψ f 1 1 one_pos x (0 : E)
    simp only [smul_zero, sub_zero] at eq
    rw [eq]
    exact le_iSup_of_le ⟨1, one_pos⟩ le_rfl
  calc
    _ ≤ eLpNorm (maximalShiftedWindow ψ f 0) (ENNReal.ofReal p) volume :=
      eLpNorm_mono_eNorm (windowTest ψ f 1).continuous.aestronglyMeasurable pointwise
    _ ≤ _ := by simpa [C] using hWindow f (0 : E) p hp

/-- Fixed bounded-frequency terms vanish after one derivative when the
undifferentiated original fields tend to zero in finite-exponent norm. -/
theorem tendsto_fixedWindow_coordinateDerivative_Lp_zero
    (b : Fin 4) (φ : SchwartzMap E ℂ) (p : ℝ) (hp : 1 < p) (f : ℕ → SchwartzMap E ℂ)
    (hf : Tendsto (fun n => (eLpNorm (f n : E → ℂ) (ENNReal.ofReal p) volume).toReal) atTop (𝓝 0)) :
    Tendsto (fun n =>
      (eLpNorm (coordinateDerivative b (windowTest φ (f n) 1) : E → ℂ) (ENNReal.ofReal p) volume).toReal)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := exists_fixedWindow_coordinateDerivative_Lp_bound b φ p hp
  have hUpper : Tendsto (fun n => C.toReal * (eLpNorm (f n : E → ℂ) (ENNReal.ofReal p) volume).toReal)
      atTop (𝓝 0) := by simpa only [mul_zero] using hf.const_mul C.toReal
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun n => ?_) hUpper
  have hFinite : C * eLpNorm (f n : E → ℂ) (ENNReal.ofReal p) volume < ⊤ :=
    ENNReal.mul_lt_top hC ((f n).memLp (ENNReal.ofReal p) volume).eLpNorm_lt_top
  exact (ENNReal.toReal_mono hFinite.ne (h (f n))).trans_eq ENNReal.toReal_mul

/-- Comparing two fixed frequency windows keeps the original field in
both slots. The difference is again a single Schwartz window. -/
theorem tendsto_fixedWindows_difference_coordinateDerivative_Lp_zero
    (b : Fin 4) (φ ψ : SchwartzMap E ℂ) (p : ℝ) (hp : 1 < p) (f : ℕ → SchwartzMap E ℂ)
    (hf : Tendsto (fun n => (eLpNorm (f n : E → ℂ) (ENNReal.ofReal p) volume).toReal) atTop (𝓝 0)) :
    Tendsto (fun n =>
      (eLpNorm (coordinateDerivative b (windowTest φ (f n) 1 - windowTest ψ (f n) 1) : E → ℂ)
        (ENNReal.ofReal p) volume).toReal) atTop (𝓝 0) := by
  have difference (g : SchwartzMap E ℂ) : windowTest (φ - ψ) g 1 = windowTest φ g 1 - windowTest ψ g 1 := by
    apply (FourierTransform.fourierCLE ℂ (SchwartzMap E ℂ)).injective
    rw [map_sub]
    ext ξ
    change 𝓕 (windowTest (φ - ψ) g 1 : E → ℂ) ξ =
      𝓕 (windowTest φ g 1 : E → ℂ) ξ - 𝓕 (windowTest ψ g 1 : E → ℂ) ξ
    simp only [windowTest_fourier, one_smul, sub_apply, mul_sub]
  simpa only [difference] using tendsto_fixedWindow_coordinateDerivative_Lp_zero b (φ - ψ) p hp f hf

/-- The original high-pass convention has exactly this vanishing derivative
remainder on the same field. -/
theorem tendsto_projectionInfrared_coordinateDerivative_remainder_Lp_zero
    (b : Fin 4) (p : ℝ) (hp : 1 < p) (f : ℕ → SchwartzMap E ℂ)
    (hf : Tendsto (fun n => (eLpNorm (f n : E → ℂ) (ENNReal.ofReal p) volume).toReal) atTop (𝓝 0)) :
    Tendsto (fun n =>
      (eLpNorm (coordinateDerivative b (f n - projectionInfraredAction (f n)) : E → ℂ)
        (ENNReal.ofReal p) volume).toReal) atTop (𝓝 0) := by
  let φ := lowInfraredSchwartz gaugeProjectionInfrared gaugeProjectionInfrared_contDiff
    1 2 zero_lt_one (fun _ hs => gaugeProjectionInfrared_zero hs) (fun _ hs => gaugeProjectionInfrared_one hs)
  have eq (n : ℕ) : f n - projectionInfraredAction (f n) = windowTest φ (f n) 1 := by
    change f n - (f n - windowTest φ (f n) 1) = _
    exact sub_sub_cancel _ _
  simpa only [eq] using tendsto_fixedWindow_coordinateDerivative_Lp_zero b φ p hp f hf

end AnalysisFormalization.C02
