module

public import AnalysisFormalization.Analysis.AllScaleTransfer.FiniteRatioIntegral

@[expose] public section

/-! # Differentiating a ratio average with regularity on the half-open interval -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Analysis.LowRatio

open Filter MeasureTheory Set
open scoped ContDiff Topology

theorem timeAverage_contDiffOn_and_jets_of_Ioc {D : Set Point} (hD : IsOpen D) (n : ℕ)
    (u : ℝ → Point → ℂ) (bound : ℕ → ℝ)
    (smooth : ∀ t ∈ Ioc (0 : ℝ) 1, ContDiffOn ℝ n (u t) D)
    (meas : ∀ j ≤ n, ∀ z ∈ D,
      ContinuousOn (fun t => iteratedFDeriv ℝ j (u t) z) (Ioc (0 : ℝ) 1))
    (uniform : ∀ j ≤ n, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ z ∈ D,
      ‖iteratedFDeriv ℝ j (u t) z‖ ≤ bound j) :
    ContDiffOn ℝ n (timeAverage u) D ∧
      (∀ j ≤ n, ∀ z ∈ D,
        iteratedFDeriv ℝ j (timeAverage u) z = ∫ t in Ioc (0 : ℝ) 1, iteratedFDeriv ℝ j (u t) z) ∧
      ∀ j ≤ n, ∀ z ∈ D, ‖iteratedFDeriv ℝ j (timeAverage u) z‖ ≤ bound j := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let jet (z : Point) (t : ℝ) : FormalMultilinearSeries ℝ Point ℂ := fun j => iteratedFDeriv ℝ j (u t) z
  have ae_time : ∀ᵐ t ∂μ, t ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have integrable_bound (j : ℕ) : Integrable (fun _ : ℝ => bound j) μ := integrableOn_const measure_Ioc_lt_top.ne
  have integrable_jet (j : ℕ) (hj : j ≤ n) (z : Point) (hz : z ∈ D) : Integrable (fun t => jet z t j) μ :=
    (integrable_bound j).mono' ((meas j hj z hz).aestronglyMeasurable measurableSet_Ioc)
      (ae_time.mono fun t ht => uniform j hj t ht z hz)
  have pointwise_series : ∀ᵐ t ∂μ, HasFTaylorSeriesUpToOn n (u t) (fun z => jet z t) D := by
    filter_upwards [ae_time] with t ht
    refine ((smooth t ht).ftaylorSeriesWithin hD.uniqueDiffOn).congr_series fun j _ z hz => ?_
    exact iteratedFDerivWithin_of_isOpen j hD hz
  have average_eq : timeAverage u = fun z => ∫ t, u t z ∂μ := by
    funext z
    exact integral_Icc_eq_integral_Ioc
  have integrated : HasFTaylorSeriesUpToOn n (timeAverage u) (fun z j => ∫ t, jet z t j ∂μ) D := by
    rw [average_eq]
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (μ := μ) (F := fun z t => u t z)
      (p := jet) (bound := fun j _ => bound j) hD ?_ ?_ ?_ pointwise_series
    · intro z hz j hj
      exact (integrable_jet j (by exact_mod_cast hj) z hz).aestronglyMeasurable
    · filter_upwards [ae_time] with t ht z hz j hj
      exact uniform j (by exact_mod_cast hj) t ht z hz
    · intro j _
      exact integrable_bound j
  have derivative_eq (j : ℕ) (hj : j ≤ n) (z : Point) (hz : z ∈ D) :
      iteratedFDeriv ℝ j (timeAverage u) z = ∫ t in Ioc (0 : ℝ) 1, iteratedFDeriv ℝ j (u t) z := by
    rw [← iteratedFDerivWithin_of_isOpen j hD hz]
    exact (integrated.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hj) hD.uniqueDiffOn hz).symm
  refine ⟨integrated.contDiffOn, derivative_eq, fun j hj z hz => ?_⟩
  rw [derivative_eq j hj z hz]
  calc
    _ ≤ ∫ t, ‖jet z t j‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _t, bound j ∂μ :=
      integral_mono_ae (integrable_jet j hj z hz).norm (integrable_bound j)
        (ae_time.mono fun t ht => uniform j hj t ht z hz)
    _ = bound j := by simp [μ, integral_const, measureReal_def, Real.volume_Ioc]

end AnalysisFormalization.Analysis.LowRatio
