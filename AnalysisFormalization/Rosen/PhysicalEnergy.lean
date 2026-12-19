module

public import AnalysisFormalization.Rosen.Closure

@[expose] public section

/-! # Weak-star limits from the physical hypotheses -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.RosenPlaneWave

open MeasureTheory Set Filter Matrix AnalysisFormalization.RosenScreen AnalysisFormalization.RosenGeneralLSC
open AnalysisFormalization.Geometry.ConnectionDifference AdmissibleLocal
open scoped ContDiff Topology ENNReal Matrix.Norms.Elementwise

private theorem physical_screen_interval_controls {I : Set ℝ} (hI : IsOpen I)
    {γn : ℕ → ℝ → Screen} {γ : ℝ → Screen}
    {r : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace} (h : ScreenPhysicalSequence I γn γ r)
    (a b : ℝ) (hJ : Icc a b ⊆ I) :
    (∀ i j, TendstoUniformlyOn (fun n u => γn n u i j) (fun u => γ u i j) atTop (Icc a b)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n i j u, u ∈ Icc a b → ‖deriv (fun t => γn n t i j) u‖ ≤ C := by
  obtain ⟨uniform, C, nonnegative, derivative_bound⟩ := screen_local_controls_of_physical_admissible
    I hI γ γn h.limit_smooth h.sequence_smooth h.limit_positive r h.auxiliary_regular h.auxiliary_positive
    h.convergence h.derivative_bound (Icc a b) isCompact_Icc hJ
  refine ⟨tendstoUniformlyOn_screen2_iff_entries.mp uniform, C, nonnegative, fun n i j u hu => ?_⟩
  rw [Real.norm_eq_abs]
  exact (screenDerivative_entry_abs_le (γn n) u i j).trans (derivative_bound n u hu)

theorem ScreenPhysicalSequence.shear_weakStar {I : Set ℝ} (hI : IsOpen I)
    {γn : ℕ → ℝ → Screen} {γ : ℝ → Screen}
    {r : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace} (h : ScreenPhysicalSequence I γn γ r)
    {a b : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ I) :
    let μ : Measure ℝ := volume.restrict (Icc a b)
    ∃ C : ℝ, 0 ≤ C ∧ (∀ n, eLpNorm (screenShear (γn n)) ⊤ μ ≤ ENNReal.ofReal C) ∧
      eLpNorm (screenShear γ) ⊤ μ ≤ ENNReal.ofReal C ∧
      ∀ w : ℝ → ℝ, Integrable w μ → ∀ i j,
        (∀ n, Integrable (fun u => w u * screenShear (γn n) u i j) μ) ∧
        Integrable (fun u => w u * screenShear γ u i j) μ ∧
        Tendsto (fun n => ∫ u, w u * screenShear (γn n) u i j ∂μ) atTop
          (𝓝 (∫ u, w u * screenShear γ u i j ∂μ)) := by
  obtain ⟨uniform, C, nonnegative, derivative_bound⟩ := physical_screen_interval_controls hI h a b hJ
  exact screenS_deriv_LInf_weakStar_Icc hab hI hJ h.sequence_smooth h.limit_smooth
    h.sequence_positive h.limit_positive uniform nonnegative derivative_bound

theorem ScreenPhysicalSequence.energy_weakStar {I : Set ℝ} (hI : IsOpen I)
    {γn : ℕ → ℝ → Screen} {γ : ℝ → Screen}
    {r : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace} (h : ScreenPhysicalSequence I γn γ r)
    {a b : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ I) :
    let μ : Measure ℝ := volume.restrict (Icc a b)
    let E := fun (n : ℕ) u => frameEnergy (screenShear (γn n) u)
    let Q := fun u => -deriv (fun t => Matrix.trace (opticalMatrix γ t)) u
    ∃ C : ℝ, 0 ≤ C ∧ (∀ n, eLpNorm (E n) ⊤ μ ≤ ENNReal.ofReal C) ∧
      eLpNorm Q ⊤ μ ≤ ENNReal.ofReal C ∧
      ∀ w : ℝ → ℝ, Integrable w μ →
        (∀ n, Integrable (fun u => w u * E n u) μ) ∧ Integrable (fun u => w u * Q u) μ ∧
          Tendsto (fun n => ∫ u, w u * E n u ∂μ) atTop (𝓝 (∫ u, w u * Q u ∂μ)) := by
  have uniform (l b : ℝ) (_ : l ≤ b) (inside : Icc l b ⊆ I) :=
    (physical_screen_interval_controls hI h l b inside).1
  have derivative_bound (l b : ℝ) (_ : l ≤ b) (inside : Icc l b ⊆ I) :=
    (physical_screen_interval_controls hI h l b inside).2
  have trace_eq (δ : ℝ → Screen) : curveScreenTrace δ = fun t => Matrix.trace (opticalMatrix δ t) := by
    funext t
    rw [opticalMatrix_eq_screenL]
    rfl
  have vacuum_trace (n : ℕ) (u : ℝ) (hu : u ∈ I) :
      -deriv (curveScreenTrace (γn n)) u = Matrix.trace ((curveScreenShape (γn n) u) ^ 2) := by
    have trace_germ : curveScreenTrace (γn n) =ᶠ[𝓝 u]
        (fun t => Matrix.trace (screenShear (γn n) t)) := by
      rw [trace_eq]
      filter_upwards [hI.mem_nhds hu] with t ht
      exact opticalMatrix_trace_eq_shear (γn n) t (h.sequence_positive n t ht)
    rw [trace_germ.deriv_eq, ← curveScreenEnergy_eq_trace_shape_sq hI (γn n)
      (h.sequence_positive n) u hu, frameEnergy_eq_nested]
    exact screenVacuum_shearLaw (γn n) I hI (fun i j => (h.sequence_smooth n i j).of_le (by simp))
      (h.sequence_positive n) (h.vacuum n) u hu
  have energy := screenFrobeniusEnergy_LInf_weakStar_Icc hI h.sequence_smooth h.limit_smooth
    h.sequence_positive h.limit_positive uniform derivative_bound vacuum_trace hab hJ
  rw [trace_eq γ] at energy
  exact energy

end AnalysisFormalization.RosenPlaneWave
