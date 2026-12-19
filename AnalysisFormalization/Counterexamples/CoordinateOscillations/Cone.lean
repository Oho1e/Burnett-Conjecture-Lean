module

public import AnalysisFormalization.Analysis.Cubic.OffNullGradient

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace AnalysisFormalization.CoordinateOscillations
open MeasureTheory Filter
open scoped ContDiff Topology
open CubicExplicit

open scoped FourierTransform RealInnerProductSpace

/-- Complements of conic neighborhoods of the two first spatial directions. -/
def away (R : ℝ) : Set Space :=
  {ξ | |ξ 1| ≤ R * (|ξ 0| + |ξ 2| + |ξ 3|)}

theorem away_measurable (R : ℝ) : MeasurableSet (away R) := by
  exact (isClosed_le (by fun_prop : Continuous (fun ξ : Space => |ξ 1|))
    (by fun_prop : Continuous (fun ξ : Space => R * (|ξ 0| + |ξ 2| + |ξ 3|)))).measurableSet

theorem shifted_decay (χ : SchwartzMap Space ℂ) (R : ℝ) (k : ℕ → ℝ)
    (hk : Tendsto (fun n => |k n|) atTop atTop) :
    Tendsto (fun n => ∫ ξ in away R,
      ‖𝓕 (χ : Space → ℂ) (ξ - k n • basis 1)‖^2) atTop (𝓝 0) := by
  let S (n : ℕ) : Set Space := {ζ | ζ + k n • basis 1 ∈ away R}
  have hm (n : ℕ) : MeasurableSet (S n) :=
    (away_measurable R).preimage (continuous_id.add continuous_const).measurable
  have he (ζ : Space) : ∀ᶠ n in atTop, ζ ∉ S n := by
    filter_upwards [hk.eventually (Ioi_mem_atTop
      (R * (|ζ 0| + |ζ 2| + |ζ 3|) + |ζ 1|))] with n h hin
    simp [S,away,basis_apply] at hin
    exact (not_le_of_gt h) ((show |k n| ≤ |ζ 1 + k n| + |ζ 1| by
      simpa using abs_sub (ζ 1 + k n) (ζ 1)).trans (add_le_add_left hin _))
  apply (Fourier.integral_indicator_norm_sq_tendsto_zero
    (Fourier.fourier_norm_sq_integrable χ) hm he).congr'
  filter_upwards with n
  let density (ξ : Space) := ‖𝓕 (χ : Space → ℂ) ξ‖^2
  change (∫ ζ, (S n).indicator density ζ) = ∫ ξ in away R, density (ξ - k n • basis 1)
  rw [← integral_indicator (away_measurable R)]
  rw [← integral_add_right_eq_self
    ((away R).indicator (fun ξ => density (ξ - k n • basis 1))) (k n • basis 1)]
  apply integral_congr_ae
  filter_upwards with ζ
  by_cases h : ζ + k n • basis 1 ∈ away R <;> simp [S,h]

theorem fourier_sum {ι : Type} [Fintype ι] (f : ι → Space → ℂ)
    (hi : ∀ i, Integrable (f i)) (ξ : Space) :
    𝓕 (fun x => ∑ i, f i x) ξ = ∑ i, 𝓕 (f i) ξ := by
  classical
  suffices h : ∀ s : Finset ι, 𝓕 (∑ i ∈ s, f i) = ∑ i ∈ s, 𝓕 (f i) by
    rw [show (fun x => ∑ i, f i x) = ∑ i, f i by ext x; simp [Finset.sum_apply],h,Finset.sum_apply]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    funext x
    simp [Real.fourier_eq]
  | @insert i s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h,Fourier.fourier_add (hi i)
      (integrable_finsetSum' _ (fun j _ => hi j)),ih]

theorem packets_decay {ι : Type} [Fintype ι] (χ : SchwartzMap Space ℂ) (R : ℝ)
    (k : ℕ → ι → ℝ) (a : ℕ → ι → ℂ)
    (hk : ∀ i, Tendsto (fun n => |k n i|) atTop atTop) (ha : ∀ n i, ‖a n i‖ ≤ 1) :
    Tendsto (fun n => ∫ ξ in away R,
      ‖𝓕 (fun x => ∑ i, a n i * Fourier.modulate (k n i • basis 1) (χ : Space → ℂ) x) ξ‖ ^ 2)
        atTop (𝓝 0) := by
  let G := fun n i (ξ : Space) => 𝓕 (χ : Space → ℂ) (ξ - k n i • basis 1)
  have h₁ (n : ℕ) (i : ι) :
      AEStronglyMeasurable (G n i) (volume.restrict (away R)) :=
    (((SchwartzMap.fourierTransformCLM ℂ χ).continuous.comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable).restrict
  have h₂ (n : ℕ) (i : ι) :
      Integrable (fun ξ => ‖G n i ξ‖^2) (volume.restrict (away R)) := by
    have h := (Fourier.fourier_norm_sq_integrable χ).comp_add_right (-(k n i • basis 1))
    have h' : Integrable (fun ξ => ‖G n i ξ‖^2) (volume : Measure Space) := by
      simpa only [G, sub_eq_add_neg] using h
    exact h'.restrict
  apply (Fourier.finite_energy_tendsto_zero h₁ h₂ ha
    (fun i => shifted_decay χ R (fun n => k n i) (hk i))).congr'
  filter_upwards with n
  apply integral_congr_ae
  filter_upwards with ξ
  let f (i : ι) := a n i • Fourier.modulate (k n i • basis 1) (χ : Space → ℂ)
  have hi (i : ι) : Integrable (f i) :=
    (Fourier.modulate_integrable _ χ.integrable).const_mul _
  change _ = ‖𝓕 (fun x => ∑ i, f i x) ξ‖ ^ 2
  rw [fourier_sum f hi]
  simp only [f,Fourier.fourier_const_smul,Pi.smul_apply,smul_eq_mul,Fourier.fourier_modulate,G]

end AnalysisFormalization.CoordinateOscillations
