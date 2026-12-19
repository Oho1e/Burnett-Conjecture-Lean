module

public import AnalysisFormalization.Analysis.Cubic.OffNullGeometry
public import AnalysisFormalization.Analysis.Fourier.SchwartzTail
public import AnalysisFormalization.Analysis.Fourier.Modulation

@[expose] public section

/-! # Fourier energy in regions separated from nearly null frequencies -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.CubicOffNull

open MeasureTheory Filter CubicExplicit CubicFrequencies
open scoped Topology FourierTransform

theorem minkowskiQ_continuous : Continuous minkowskiQ := by
  unfold minkowskiQ
  fun_prop

theorem offNullRegion_measurableSet (δ : ℝ) : MeasurableSet (offNullRegion δ) := by
  change MeasurableSet (({0} : Set Space)ᶜ ∩ {ξ : Space | δ * ‖ξ‖^2 ≤ |minkowskiQ ξ|})
  apply MeasurableSet.inter (isClosed_singleton.measurableSet.compl)
  exact (isClosed_le (continuous_const.mul (continuous_norm.pow 2))
    minkowskiQ_continuous.abs).measurableSet

theorem offNull_translated_fourier_energy_tendsto_zero
    {δ : ℝ} (hδ : 0 < δ) (χ : SchwartzMap Space ℂ)
    {κ : ℕ → Space} (hκ : ∀ n, κ n ≠ 0)
    (hκnorm : Tendsto (fun n => ‖κ n‖) atTop atTop)
    (hq : ∀ᶠ n in atTop, |minkowskiQ (κ n)| ≤ (δ/8) * ‖κ n‖^2) :
    Tendsto (fun n => ∫ ξ in offNullRegion δ, ‖𝓕 (χ : Space → ℂ) (ξ - κ n)‖^2)
      atTop (𝓝 0) := by
  let S (n : ℕ) : Set Space := {ζ | ζ + κ n ∈ offNullRegion δ}
  have measurable (n : ℕ) : MeasurableSet (S n) :=
    (offNullRegion_measurableSet δ).preimage (continuous_id.add continuous_const).measurable
  have gap : Tendsto (fun n => separationConstant δ * ‖κ n‖) atTop atTop :=
    Tendsto.const_mul_atTop (separationConstant_pos hδ) hκnorm
  have escape (ζ : Space) : ∀ᶠ n in atTop, ζ ∉ S n := by
    filter_upwards [hq, gap.eventually (Ioi_mem_atTop ‖ζ‖)] with n near radius inside
    have separated := offNull_separation hδ (hκ n) near inside
    rw [add_sub_cancel_right] at separated
    exact (not_lt_of_ge separated) radius
  have convergence := Fourier.integral_indicator_norm_sq_tendsto_zero
    (Fourier.fourier_norm_sq_integrable χ) measurable escape
  apply convergence.congr'
  filter_upwards with n
  let density (ξ : Space) := ‖𝓕 (χ : Space → ℂ) ξ‖^2
  change (∫ ζ, (S n).indicator density ζ) = ∫ ξ in offNullRegion δ, density (ξ - κ n)
  rw [← integral_indicator (offNullRegion_measurableSet δ)]
  rw [← integral_add_right_eq_self
    ((offNullRegion δ).indicator (fun ξ => density (ξ - κ n))) (κ n)]
  apply integral_congr_ae
  exact Eventually.of_forall fun ζ => by
    by_cases h : ζ + κ n ∈ offNullRegion δ
    · simp [S, h]
    · simp [S, h]

theorem fAngularFrequency_offNull_energy_tendsto_zero
    {δ : ℝ} (hδ : 0 < δ) (χ : SchwartzMap Space ℂ) {s : ℝ} (hs : s^2 = 1) :
    Tendsto (fun n => ∫ ξ in offNullRegion δ,
      ‖𝓕 (χ : Space → ℂ) (ξ - fAngularFrequency n s)‖^2) atTop (𝓝 0) :=
  offNull_translated_fourier_energy_tendsto_zero hδ χ
    (fun n => fAngularFrequency_ne_zero n hs) (tendsto_norm_fAngularFrequency hs)
    (fAngularFrequency_eventually_near_null hδ hs)

private theorem wAngularFrequency_near_null {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    |minkowskiQ (wAngularFrequency n)| ≤ (δ/8) * ‖wAngularFrequency n‖^2 := by
  rw [minkowskiQ_wAngularFrequency, abs_zero]
  positivity

theorem wAngularFrequency_offNull_energy_tendsto_zero
    {δ : ℝ} (hδ : 0 < δ) (χ : SchwartzMap Space ℂ) :
    Tendsto (fun n => ∫ ξ in offNullRegion δ,
      ‖𝓕 (χ : Space → ℂ) (ξ - wAngularFrequency n)‖^2) atTop (𝓝 0) :=
  offNull_translated_fourier_energy_tendsto_zero hδ χ wAngularFrequency_ne_zero
    tendsto_norm_wAngularFrequency (Eventually.of_forall (wAngularFrequency_near_null hδ))

theorem offNull_scaled_modulation_energy_tendsto_zero
    {δ c : ℝ} (hδ : 0 < δ) (hc : c ≠ 0) (χ : SchwartzMap Space ℂ)
    {κ : ℕ → Space} (hκ : ∀ n, κ n ≠ 0)
    (hκnorm : Tendsto (fun n => ‖κ n‖) atTop atTop)
    (hq : ∀ᶠ n in atTop, |minkowskiQ (κ n)| ≤ (δ/8) * ‖κ n‖^2) :
    Tendsto (fun n => ∫ ξ in offNullRegion δ,
      ‖𝓕 (Fourier.modulate (c • κ n) (χ : Space → ℂ)) ξ‖^2) atTop (𝓝 0) := by
  have scaledNorm : Tendsto (fun n => ‖c • κ n‖) atTop atTop := by
    simpa only [norm_smul, Real.norm_eq_abs] using
      Tendsto.const_mul_atTop (abs_pos.mpr hc) hκnorm
  have scaledNear : ∀ᶠ n in atTop, |minkowskiQ (c • κ n)| ≤ (δ/8) * ‖c • κ n‖^2 :=
    hq.mono fun _ hn => near_null_smul hn
  simpa only [Fourier.fourier_modulate] using
    offNull_translated_fourier_energy_tendsto_zero hδ χ
      (fun n => smul_ne_zero hc (hκ n)) scaledNorm scaledNear

theorem f_normalized_mode_offNull_energy_tendsto_zero
    {δ : ℝ} (hδ : 0 < δ) (χ : SchwartzMap Space ℂ)
    {s ε : ℝ} (hs : s^2 = 1) (hε : ε ≠ 0) :
    Tendsto (fun n => ∫ ξ in offNullRegion δ,
      ‖𝓕 (Fourier.modulate ((ε / (2 * Real.pi)) • fAngularFrequency n s)
        (χ : Space → ℂ)) ξ‖^2) atTop (𝓝 0) :=
  offNull_scaled_modulation_energy_tendsto_zero hδ
    (div_ne_zero hε (mul_ne_zero (by norm_num) Real.pi_ne_zero)) χ
    (fun n => fAngularFrequency_ne_zero n hs) (tendsto_norm_fAngularFrequency hs)
    (fAngularFrequency_eventually_near_null hδ hs)

theorem w_normalized_mode_offNull_energy_tendsto_zero
    {δ : ℝ} (hδ : 0 < δ) (χ : SchwartzMap Space ℂ)
    {ε : ℝ} (hε : ε ≠ 0) :
    Tendsto (fun n => ∫ ξ in offNullRegion δ,
      ‖𝓕 (Fourier.modulate ((ε / (2 * Real.pi)) • wAngularFrequency n)
        (χ : Space → ℂ)) ξ‖^2) atTop (𝓝 0) :=
  offNull_scaled_modulation_energy_tendsto_zero hδ
    (div_ne_zero hε (mul_ne_zero (by norm_num) Real.pi_ne_zero)) χ
    wAngularFrequency_ne_zero tendsto_norm_wAngularFrequency
    (Eventually.of_forall (wAngularFrequency_near_null hδ))

end AnalysisFormalization.CubicOffNull
