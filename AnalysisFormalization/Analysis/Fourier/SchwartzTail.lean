module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! # Squared Fourier tails on Euclidean space -/

noncomputable section

namespace AnalysisFormalization.Fourier

open MeasureTheory Filter
open scoped FourierTransform Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem schwartz_norm_sq_integrable (f : SchwartzMap V ℂ) :
    Integrable (fun ξ => ‖f ξ‖^2) (volume : Measure V) :=
  (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp
    (f.memLp 2 volume)

theorem fourier_norm_sq_integrable (f : SchwartzMap V ℂ) :
    Integrable (fun ξ => ‖𝓕 (f : V → ℂ) ξ‖^2) (volume : Measure V) :=
  schwartz_norm_sq_integrable (SchwartzMap.fourierTransformCLM ℂ f)

/-- The energy over measurable sets that eventually omit each point tends to zero. -/
theorem integral_indicator_norm_sq_tendsto_zero
    {g : V → ℂ} (hg : Integrable (fun ξ => ‖g ξ‖^2) (volume : Measure V))
    {S : ℕ → Set V} (hS : ∀ n, MeasurableSet (S n))
    (hescape : ∀ ξ, ∀ᶠ n in atTop, ξ ∉ S n) :
    Tendsto (fun n => ∫ ξ, (S n).indicator (fun η => ‖g η‖^2) ξ)
      atTop (𝓝 0) := by
  let energy : V → ℝ := fun ξ => ‖g ξ‖^2
  have bound (n : ℕ) (ξ : V) : ‖(S n).indicator energy ξ‖ ≤ energy ξ := by
    have nonneg : 0 ≤ energy ξ := sq_nonneg _
    by_cases hx : ξ ∈ S n
    · simp only [Set.indicator_of_mem hx, Real.norm_of_nonneg nonneg, le_refl]
    · simpa only [Set.indicator_of_notMem hx, norm_zero] using nonneg
  have pointwise (ξ : V) : Tendsto (fun n => (S n).indicator energy ξ) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hescape ξ] with n hn
    simp only [Set.indicator_of_notMem hn]
  simpa only [integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence (f := fun _ : V => (0 : ℝ)) energy
      (Eventually.of_forall fun n => hg.aestronglyMeasurable.indicator (hS n))
      (Eventually.of_forall fun n => Eventually.of_forall (bound n)) hg
      (Eventually.of_forall pointwise))

/-- The energy outside radii tending to infinity converges to zero. -/
theorem fourier_tail_tendsto_zero (f : SchwartzMap V ℂ) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => ∫ ξ in {η : V | R n ≤ ‖η‖}, ‖𝓕 (f : V → ℂ) ξ‖^2)
      atTop (𝓝 0) := by
  let outside (n : ℕ) : Set V := {ξ | R n ≤ ‖ξ‖}
  have measurable (n : ℕ) : MeasurableSet (outside n) :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have escapes (ξ : V) : ∀ᶠ n in atTop, ξ ∉ outside n := by
    filter_upwards [hR.eventually (Ioi_mem_atTop ‖ξ‖)] with n hn
    exact not_le.mpr hn
  simpa only [integral_indicator (measurable _)] using
    integral_indicator_norm_sq_tendsto_zero (fourier_norm_sq_integrable f) measurable escapes

end AnalysisFormalization.Fourier
