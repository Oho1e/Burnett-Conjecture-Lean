module

public import AnalysisFormalization.Analysis.Cubic.OffNullTail
public import AnalysisFormalization.Analysis.Fourier.Cosine
public import AnalysisFormalization.Analysis.Fourier.FiniteEnergy

@[expose] public section

/-! # Vanishing off-cone energy of localized gradient modes -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.CubicOffNull

open MeasureTheory Filter CubicExplicit CubicFrequencies
open scoped Topology FourierTransform RealInnerProductSpace BigOperators

def fModeFrequency (n : ℕ) (j : Fin 4) : Space :=
  if j = 0 then (2 * Real.pi)⁻¹ • fAngularFrequency n 1 else
  if j = 1 then -((2 * Real.pi)⁻¹ • fAngularFrequency n 1) else
  if j = 2 then (2 * Real.pi)⁻¹ • fAngularFrequency n (-1) else
    -((2 * Real.pi)⁻¹ • fAngularFrequency n (-1))

def fModeCoefficient (n : ℕ) (i : Index) (j : Fin 4) : ℝ :=
  if j = 0 ∨ j = 1 then (u (basis i) + (N n)⁻¹ * v (basis i)) / 4
    else (u (basis i) - (N n)⁻¹ * v (basis i)) / 4

theorem fModeCoefficient_abs_le_one (n : ℕ) (i : Index) (j : Fin 4) :
    |fModeCoefficient n i j| ≤ 1 := by
  have invNonneg : 0 ≤ (N n)⁻¹ := inv_nonneg.mpr (N_pos n).le
  have invLeOne : (N n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (N_ge_one n)
  fin_cases i <;> fin_cases j <;>
    norm_num [fModeCoefficient, u_basis, v_basis] <;>
    apply abs_le.mpr <;> constructor <;> linarith

theorem fourier_localized_fGradient (χ : SchwartzMap Space ℂ) (n : ℕ) (i : Index) (ξ : Space) :
    𝓕 (fun x => χ x * (CubicExplicit.D i (fSequence n) x : ℂ)) ξ =
      ∑ j : Fin 4, (fModeCoefficient n i j : ℂ) *
        𝓕 (χ : Space → ℂ) (ξ - fModeFrequency n j) := by
  let a : ℝ := (u (basis i) + (N n)⁻¹ * v (basis i)) / 2
  let b : ℝ := (u (basis i) - (N n)⁻¹ * v (basis i)) / 2
  let g (s : ℝ) (x : Space) := χ x * (Real.cos ⟪fAngularFrequency n s, x⟫ : ℂ)
  have expansion :
      (fun x => χ x * (CubicExplicit.D i (fSequence n) x : ℂ)) = (a : ℂ) • g 1 + (b : ℂ) • g (-1) := by
    funext x
    rw [D_fSequence_two_cosines]
    simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
    dsimp [a, b]
    push_cast
    ring
  have integrable (s : ℝ) : Integrable (g s) := Fourier.cosine_integrable _ χ.integrable
  rw [expansion, Fourier.fourier_add ((integrable 1).smul (a : ℂ)) ((integrable (-1)).smul (b : ℂ)),
    Fourier.fourier_const_smul, Fourier.fourier_const_smul]
  simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fourier.fourier_cosine _ χ.integrable]
  simp [fModeCoefficient, fModeFrequency, Fin.sum_univ_succ, sub_neg_eq_add, a, b]
  ring

theorem fMode_offNull_energy_tendsto_zero {δ : ℝ} (hδ : 0 < δ)
    (χ : SchwartzMap Space ℂ) (j : Fin 4) :
    Tendsto (fun n => ∫ ξ in offNullRegion δ,
      ‖𝓕 (χ : Space → ℂ) (ξ - fModeFrequency n j)‖^2) atTop (𝓝 0) := by
  have mode {s ε : ℝ} (hs : s^2 = 1) (he : ε ≠ 0) :
      Tendsto (fun n => ∫ ξ in offNullRegion δ,
        ‖𝓕 (χ : Space → ℂ) (ξ - (ε / (2 * Real.pi)) • fAngularFrequency n s)‖^2) atTop (𝓝 0) := by
    simpa only [Fourier.fourier_modulate] using
      f_normalized_mode_offNull_energy_tendsto_zero hδ χ hs he
  fin_cases j
  · simpa [fModeFrequency] using mode (s := 1) (ε := 1) (by norm_num) (by norm_num)
  · simpa [fModeFrequency, neg_div, one_div, neg_smul] using
      mode (s := 1) (ε := -1) (by norm_num) (by norm_num)
  · simpa [fModeFrequency] using mode (s := -1) (ε := 1) (by norm_num) (by norm_num)
  · simpa [fModeFrequency, neg_div, one_div, neg_smul] using
      mode (s := -1) (ε := -1) (by norm_num) (by norm_num)

private theorem shiftedFourier_finite_energy_tendsto_zero {ι : Type*} [Fintype ι]
    (χ : SchwartzMap Space ℂ) (δ : ℝ) (frequency : ℕ → ι → Space) (a : ℕ → ι → ℂ)
    (hA : ∀ n j, ‖a n j‖ ≤ 1)
    (modeLimit : ∀ j, Tendsto (fun n => ∫ ξ in offNullRegion δ,
      ‖𝓕 (χ : Space → ℂ) (ξ - frequency n j)‖^2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ξ in offNullRegion δ,
      ‖∑ j, a n j * 𝓕 (χ : Space → ℂ) (ξ - frequency n j)‖^2) atTop (𝓝 0) := by
  let G (n : ℕ) (j : ι) (ξ : Space) := 𝓕 (χ : Space → ℂ) (ξ - frequency n j)
  have measurable (n : ℕ) (j : ι) :
      AEStronglyMeasurable (G n j) (volume.restrict (offNullRegion δ)) :=
    (((SchwartzMap.fourierTransformCLM ℂ χ).continuous.comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable).restrict
  have integrable (n : ℕ) (j : ι) :
      Integrable (fun ξ => ‖G n j ξ‖^2) (volume.restrict (offNullRegion δ)) := by
    have shifted := (Fourier.fourier_norm_sq_integrable χ).comp_add_right (-frequency n j)
    have full : Integrable (fun ξ => ‖G n j ξ‖^2) (volume : Measure Space) := by
      simpa only [G, sub_eq_add_neg] using shifted
    exact full.restrict
  exact Fourier.finite_energy_tendsto_zero measurable integrable hA modeLimit

theorem localized_fGradient_offNull_energy_tendsto_zero {δ : ℝ} (hδ : 0 < δ)
    (χ : SchwartzMap Space ℂ) (i : Index) :
    Tendsto (fun n => ∫ ξ in offNullRegion δ,
      ‖𝓕 (fun x => χ x * (CubicExplicit.D i (fSequence n) x : ℂ)) ξ‖^2)
      atTop (𝓝 0) := by
  have normBound (n : ℕ) (j : Fin 4) : ‖(fModeCoefficient n i j : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using fModeCoefficient_abs_le_one n i j
  simpa only [← fourier_localized_fGradient] using
    shiftedFourier_finite_energy_tendsto_zero χ δ fModeFrequency (fun n j => fModeCoefficient n i j)
      normBound (fMode_offNull_energy_tendsto_zero hδ χ)

def wModeFrequency (n : ℕ) (j : Fin 2) : Space :=
  if j = 0 then (2 * Real.pi)⁻¹ • wAngularFrequency n
    else -((2 * Real.pi)⁻¹ • wAngularFrequency n)

theorem fourier_localized_wGradient (χ : SchwartzMap Space ℂ) (n : ℕ) (i : Index) (ξ : Space) :
    𝓕 (fun x => χ x * (CubicExplicit.D i (wSequence n) x : ℂ)) ξ =
      ∑ j : Fin 2, ((v (basis i) / 2 : ℝ) : ℂ) *
        𝓕 (χ : Space → ℂ) (ξ - wModeFrequency n j) := by
  have expansion : (fun x => χ x * (CubicExplicit.D i (wSequence n) x : ℂ)) =
      (v (basis i) : ℂ) • (fun x => χ x * (Real.cos ⟪wAngularFrequency n, x⟫ : ℂ)) := by
    funext x
    rw [D_wSequence_cosine]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [expansion, Fourier.fourier_const_smul]
  simp only [Pi.smul_apply, smul_eq_mul, Fourier.fourier_cosine _ χ.integrable]
  simp [wModeFrequency, Fin.sum_univ_succ, sub_neg_eq_add]
  ring

theorem wMode_offNull_energy_tendsto_zero {δ : ℝ} (hδ : 0 < δ)
    (χ : SchwartzMap Space ℂ) (j : Fin 2) :
    Tendsto (fun n => ∫ ξ in offNullRegion δ,
      ‖𝓕 (χ : Space → ℂ) (ξ - wModeFrequency n j)‖^2) atTop (𝓝 0) := by
  fin_cases j
  · simpa [Fourier.fourier_modulate, wModeFrequency] using
      w_normalized_mode_offNull_energy_tendsto_zero hδ χ (ε := 1) (by norm_num)
  · simpa [Fourier.fourier_modulate, wModeFrequency, neg_div, one_div, neg_smul] using
      w_normalized_mode_offNull_energy_tendsto_zero hδ χ (ε := -1) (by norm_num)

theorem localized_wGradient_offNull_energy_tendsto_zero {δ : ℝ} (hδ : 0 < δ)
    (χ : SchwartzMap Space ℂ) (i : Index) :
    Tendsto (fun n => ∫ ξ in offNullRegion δ,
      ‖𝓕 (fun x => χ x * (CubicExplicit.D i (wSequence n) x : ℂ)) ξ‖^2)
      atTop (𝓝 0) := by
  have normBound : ‖((v (basis i) / 2 : ℝ) : ℂ)‖ ≤ 1 := by
    fin_cases i <;> norm_num [v_basis]
  simpa only [← fourier_localized_wGradient] using
    shiftedFourier_finite_energy_tendsto_zero χ δ wModeFrequency (fun _ _ => (v (basis i) / 2 : ℝ))
      (fun _ _ => normBound) (wMode_offNull_energy_tendsto_zero hδ χ)

end AnalysisFormalization.CubicOffNull
