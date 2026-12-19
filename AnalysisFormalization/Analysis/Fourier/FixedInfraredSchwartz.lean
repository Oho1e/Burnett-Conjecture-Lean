module

public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.RadianFrequency
public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.JointWindowTest
public import AnalysisFormalization.Analysis.ShiftedFourierWindow.LowPassLp

@[expose] public section

/-! # A fixed infrared cutoff on Schwartz functions -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace AnalysisFormalization.A07

open Filter Set Metric MeasureTheory FourierTransform
open AnalysisFormalization.A02.FrequencySplit (E radianFourier radianFourier_scaled tau windowTest
  windowTest_fourier windowTest_translate)
open AnalysisFormalization.Analysis.CenteredMaximal (maximalConstant maximalConstant_finite)
open AnalysisFormalization.Analysis.ShiftedFourierWindow
open scoped Topology ContDiff FourierTransform ENNReal

private theorem tau_positive : 0 < tau := mul_pos (by norm_num) Real.pi_pos

def FixedInfraredSchwartzAux.lowInfraredComplement (η : ℝ → ℝ) (p : E) : ℂ :=
  ((1 - η (tau * ‖p‖) : ℝ) : ℂ)

open FixedInfraredSchwartzAux

theorem FixedInfraredSchwartzAux.lowInfraredComplement_contDiff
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

theorem FixedInfraredSchwartzAux.lowInfraredComplement_hasCompactSupport
    (η : ℝ → ℝ) {R : ℝ} (hone : ∀ s ≥ R, η s = 1) :
    HasCompactSupport (lowInfraredComplement η) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (R / tau))
  intro p hp
  by_contra outside
  rw [mem_closedBall_zero_iff] at outside
  have large : R ≤ tau * ‖p‖ := by
    have h := (div_lt_iff₀ tau_positive).mp (lt_of_not_ge outside)
    simpa only [mul_comm] using h.le
  exact hp (by simp [lowInfraredComplement, hone _ large])

def FixedInfraredSchwartzAux.lowInfraredSchwartz (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (r R : ℝ) (hr : 0 < r) (hzero : ∀ s ≤ r, η s = 0) (hone : ∀ s ≥ R, η s = 1) : SchwartzMap E ℂ :=
  (lowInfraredComplement_hasCompactSupport η hone).toSchwartzMap
    (lowInfraredComplement_contDiff η hη hr hzero)

/-- Subtract the compact low-frequency complement at scale one. -/
def fixedInfraredSchwartz (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (r R : ℝ) (hr : 0 < r) (hzero : ∀ s ≤ r, η s = 0) (hone : ∀ s ≥ R, η s = 1)
    (f : SchwartzMap E ℂ) : SchwartzMap E ℂ :=
  f - windowTest (lowInfraredSchwartz η hη r R hr hzero hone) f 1

private theorem fixedInfraredSchwartz_fourier
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (r R : ℝ) (hr : 0 < r)
    (hzero : ∀ s ≤ r, η s = 0) (hone : ∀ s ≥ R, η s = 1)
    (f : SchwartzMap E ℂ) (p : E) :
    𝓕 (fixedInfraredSchwartz η hη r R hr hzero hone f : E → ℂ) p =
      (η (tau * ‖p‖) : ℂ) * 𝓕 (f : E → ℂ) p := by
  let φ := lowInfraredSchwartz η hη r R hr hzero hone
  change fourierCLE ℂ (SchwartzMap E ℂ) (f - windowTest φ f 1) p = _
  rw [map_sub]
  change 𝓕 (f : E → ℂ) p - 𝓕 (windowTest φ f 1 : E → ℂ) p = _
  rw [windowTest_fourier, one_smul]
  change 𝓕 (f : E → ℂ) p - 𝓕 (f : E → ℂ) p * ((1 - η (tau * ‖p‖) : ℝ) : ℂ) = _
  rw [Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem fixedInfraredSchwartz_radianFourier
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (r R : ℝ) (hr : 0 < r)
    (hzero : ∀ s ≤ r, η s = 0) (hone : ∀ s ≥ R, η s = 1)
    (f : SchwartzMap E ℂ) (p : E) :
    radianFourier (fixedInfraredSchwartz η hη r R hr hzero hone f) p = (η ‖p‖ : ℂ) * radianFourier f p := by
  have scale : tau • (tau⁻¹ • p) = p := by
    rw [smul_smul, mul_inv_cancel₀ tau_positive.ne', one_smul]
  have norm_scale : tau * ‖tau⁻¹ • p‖ = ‖p‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr tau_positive.le),
      ← mul_assoc, mul_inv_cancel₀ tau_positive.ne', one_mul]
  calc
    _ = 𝓕 (fixedInfraredSchwartz η hη r R hr hzero hone f : E → ℂ) (tau⁻¹ • p) := by
      rw [← radianFourier_scaled, scale]
    _ = _ := by rw [fixedInfraredSchwartz_fourier, norm_scale, ← radianFourier_scaled, scale]

theorem exists_fixedInfraredSchwartz_Lp_bound
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (r R : ℝ) (hr : 0 < r)
    (hzero : ∀ s ≤ r, η s = 0) (hone : ∀ s ≥ R, η s = 1)
    (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : SchwartzMap E ℂ,
      eLpNorm (fixedInfraredSchwartz η hη r R hr hzero hone f : E → ℂ) (ENNReal.ofReal p) volume ≤
        C * eLpNorm (f : E → ℂ) (ENNReal.ofReal p) volume := by
  let φ := lowInfraredSchwartz η hη r R hr hzero hone
  obtain ⟨K, finite_K, bound⟩ := maximalShiftedWindow_Lp φ
  let D := K * maximalConstant p ^ (1 / p)
  have finite_D : D < ⊤ := ENNReal.mul_lt_top finite_K
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (maximalConstant_finite p).ne)
  refine ⟨1 + D, ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, finite_D⟩, ?_⟩
  intro f
  have pointwise (x : E) : ‖windowTest φ f 1 x‖ₑ ≤ maximalShiftedWindow φ f 0 x := by
    have translate := windowTest_translate φ f 1 1 one_pos x (0 : E)
    simp only [smul_zero, sub_zero] at translate
    rw [translate]
    exact le_iSup_of_le ⟨1, one_pos⟩ le_rfl
  have window_bound : eLpNorm (windowTest φ f 1 : E → ℂ) (ENNReal.ofReal p) volume ≤
      D * eLpNorm (f : E → ℂ) (ENNReal.ofReal p) volume := by
    calc
      _ ≤ eLpNorm (maximalShiftedWindow φ f 0) (ENNReal.ofReal p) volume :=
        eLpNorm_mono_eNorm (windowTest φ f 1).continuous.aestronglyMeasurable pointwise
      _ ≤ _ := by simpa [D] using bound f (0 : E) p hp
  change eLpNorm ((f : E → ℂ) - (windowTest φ f 1 : E → ℂ)) (ENNReal.ofReal p) volume ≤ _
  have one_le : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  calc
    _ ≤ eLpNorm (f : E → ℂ) (ENNReal.ofReal p) volume +
        eLpNorm (windowTest φ f 1 : E → ℂ) (ENNReal.ofReal p) volume := eLpNorm_sub_le one_le
    _ ≤ _ := by
      rw [add_mul, one_mul]
      exact add_le_add le_rfl window_bound

end AnalysisFormalization.A07
