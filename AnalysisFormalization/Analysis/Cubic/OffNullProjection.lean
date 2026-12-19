module

public import AnalysisFormalization.Analysis.Fourier.SharpProjection
public import AnalysisFormalization.Analysis.Cubic.OffNullCompactGradient
public import AnalysisFormalization.Analysis.Cubic.OffNullGradientBridge

@[expose] public section

/-! # Strong L² convergence for fixed off-cone Fourier multipliers -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.CubicOffNull

open MeasureTheory Filter CubicExplicit
open X02.SobolevTestJet
open scoped Topology ContDiff

def realToComplexL2 : ScalarL2 →L[ℝ] Fourier.ComplexL2 Space :=
  Complex.ofRealCLM.compLpL 2 volume

def multiplierRealInput (m : Fourier.BoundedSymbol Space) :
    ScalarL2 →L[ℝ] Fourier.ComplexL2 Space :=
  ((Fourier.fourierMultiplier m).restrictScalars ℝ).comp realToComplexL2

def localizedGradientSchwartz (χ : Cutoff) (h : Space → ℝ)
    (hh : ContDiff ℝ ∞ h) (i : Index) : SchwartzMap Space ℂ := by
  have smoothDerivative : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (by simp)
  have derivativeSmooth : ContDiff ℝ ∞ (CubicExplicit.D i h) :=
    smoothDerivative.clm_apply (contDiff_const (c := basis i))
  have compact : HasCompactSupport (fun x => (χ : Space → ℝ) x * CubicExplicit.D i h x) :=
    (test_compactSupport χ).mul_right
  exact (compact.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ((test_smooth χ).mul derivativeSmooth))

@[simp] theorem localizedGradientSchwartz_apply (χ : Cutoff) (h : Space → ℝ)
    (hh : ContDiff ℝ ∞ h) (i : Index) (x : Space) :
    localizedGradientSchwartz χ h hh i x = (((χ : Space → ℝ) x * CubicExplicit.D i h x : ℝ) : ℂ) :=
  rfl

theorem realToComplex_localizedGradientLp (χ : Cutoff) (h : Space → ℝ)
    (hh : ContDiff ℝ ∞ h) (i : Index) :
    realToComplexL2 (localizedGradientLp χ h hh i) =
      (localizedGradientSchwartz χ h hh i).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure Space))
      (localizedGradientLp χ h hh i),
    (localizedGradient_memLp χ hh i).coeFn_toLp,
    (localizedGradientSchwartz χ h hh i).coeFn_toLp 2 volume] with x coerces realValue complexValue
  change (realToComplexL2 (localizedGradientLp χ h hh i) : Space → ℂ) x = _ at coerces
  change (localizedGradientLp χ h hh i : Space → ℝ) x = _ at realValue
  rw [coerces, realValue, complexValue]
  rfl

theorem f_fixedMultiplier_localizedGradient_tendsto_zero {δ : ℝ} (hδ : 0 < δ)
    (m : Fourier.BoundedSymbol Space) (hm : ∀ ξ, ξ ∉ offNullRegion δ → m ξ = 0)
    (χ : Cutoff) (i : Index) :
    Tendsto (fun n => multiplierRealInput m
      (localizedGradientLp χ (fSequence n) (fSequence_smooth n) i)) atTop (𝓝 0) := by
  have convergence := Fourier.fourierMultiplier_schwartz_tendsto_zero m (offNullRegion_measurableSet δ)
    hm (fun n => localizedGradientSchwartz χ (fSequence n) (fSequence_smooth n) i)
    (compact_fGradient_offNull_energy_tendsto_zero hδ χ i)
  simpa only [multiplierRealInput, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', realToComplex_localizedGradientLp] using convergence

theorem w_fixedMultiplier_localizedGradient_tendsto_zero {δ : ℝ} (hδ : 0 < δ)
    (m : Fourier.BoundedSymbol Space) (hm : ∀ ξ, ξ ∉ offNullRegion δ → m ξ = 0)
    (χ : Cutoff) (i : Index) :
    Tendsto (fun n => multiplierRealInput m
      (localizedGradientLp χ (wSequence n) (wSequence_smooth n) i)) atTop (𝓝 0) := by
  have convergence := Fourier.fourierMultiplier_schwartz_tendsto_zero m (offNullRegion_measurableSet δ)
    hm (fun n => localizedGradientSchwartz χ (wSequence n) (wSequence_smooth n) i)
    (compact_wGradient_offNull_energy_tendsto_zero hδ χ i)
  simpa only [multiplierRealInput, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', realToComplex_localizedGradientLp] using convergence

theorem f_fixedMultiplier_productGradient_tendsto_zero {δ : ℝ} (hδ : 0 < δ)
    (m : Fourier.BoundedSymbol Space) (hm : ∀ ξ, ξ ∉ offNullRegion δ → m ξ = 0)
    (χ : Cutoff) (i : Index) :
    Tendsto (fun n => multiplierRealInput m
      (productGradientLp χ (fSequence n) (fSequence_smooth n) i)) atTop (𝓝 0) := by
  simpa only [sub_add_cancel, add_zero] using
    (f_productGradient_map_difference_tendsto_zero (multiplierRealInput m) χ i).add
      (f_fixedMultiplier_localizedGradient_tendsto_zero hδ m hm χ i)

theorem w_fixedMultiplier_productGradient_tendsto_zero {δ : ℝ} (hδ : 0 < δ)
    (m : Fourier.BoundedSymbol Space) (hm : ∀ ξ, ξ ∉ offNullRegion δ → m ξ = 0)
    (χ : Cutoff) (i : Index) :
    Tendsto (fun n => multiplierRealInput m
      (productGradientLp χ (wSequence n) (wSequence_smooth n) i)) atTop (𝓝 0) := by
  simpa only [sub_add_cancel, add_zero] using
    (w_productGradient_map_difference_tendsto_zero (multiplierRealInput m) χ i).add
      (w_fixedMultiplier_localizedGradient_tendsto_zero hδ m hm χ i)

def offNullSharpSymbol (δ : ℝ) : Fourier.BoundedSymbol Space :=
  Fourier.sharpSymbol (offNullRegion δ) (offNullRegion_measurableSet δ)

theorem offNullSharpSymbol_zero {δ : ℝ} {ξ : Space} (hξ : ξ ∉ offNullRegion δ) :
    offNullSharpSymbol δ ξ = 0 := Fourier.sharpSymbol_apply_notMem _ hξ

theorem fixed_offNull_sharp_localization {δ : ℝ} (hδ : 0 < δ) (χ : Cutoff) (i : Index) :
    Tendsto (fun n => multiplierRealInput (offNullSharpSymbol δ)
      (localizedGradientLp χ (fSequence n) (fSequence_smooth n) i)) atTop (𝓝 0) ∧
    Tendsto (fun n => multiplierRealInput (offNullSharpSymbol δ)
      (localizedGradientLp χ (wSequence n) (wSequence_smooth n) i)) atTop (𝓝 0) ∧
    Tendsto (fun n => multiplierRealInput (offNullSharpSymbol δ)
      (productGradientLp χ (fSequence n) (fSequence_smooth n) i)) atTop (𝓝 0) ∧
    Tendsto (fun n => multiplierRealInput (offNullSharpSymbol δ)
      (productGradientLp χ (wSequence n) (wSequence_smooth n) i)) atTop (𝓝 0) := by
  have support (ξ : Space) (outside : ξ ∉ offNullRegion δ) : offNullSharpSymbol δ ξ = 0 :=
    offNullSharpSymbol_zero outside
  exact ⟨f_fixedMultiplier_localizedGradient_tendsto_zero hδ _ support χ i,
    w_fixedMultiplier_localizedGradient_tendsto_zero hδ _ support χ i,
    f_fixedMultiplier_productGradient_tendsto_zero hδ _ support χ i,
    w_fixedMultiplier_productGradient_tendsto_zero hδ _ support χ i⟩

theorem multipliers_eq_of_eq_away_zero (m n : Fourier.BoundedSymbol Space)
    (h : ∀ ξ, ξ ≠ 0 → m ξ = n ξ) : Fourier.fourierMultiplier m = Fourier.fourierMultiplier n := by
  apply Fourier.fourierMultiplier_congr_ae m n
  have nonzero : ∀ᵐ ξ : Space ∂volume, ξ ≠ 0 := by simp [ae_iff]
  exact nonzero.mono h

def smoothAngularSymbol (a : Space → ℂ) (ha : ContDiffOn ℝ ∞ a ({0}ᶜ : Set Space))
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ ξ, ‖a ξ‖ ≤ B) : Fourier.BoundedSymbol Space where
  toFun := a
  measurable := by
    have nonzero : ∀ᵐ ξ : Space ∂volume, ξ ∈ ({0}ᶜ : Set Space) := by simp [ae_iff]
    have restriction := Measure.restrict_eq_self_of_ae_mem nonzero
    have measurable := ha.continuousOn.aestronglyMeasurable (measurableSet_singleton (0 : Space)).compl
      (μ := (volume : Measure Space))
    rwa [restriction] at measurable
  bound := B
  bound_nonneg := hB
  norm_le := hb

theorem fixed_offNull_smooth_localization {δ : ℝ} (hδ : 0 < δ)
    (a : Space → ℂ) (ha : ContDiffOn ℝ ∞ a ({0}ᶜ : Set Space))
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ ξ, ‖a ξ‖ ≤ B)
    (hs : ∀ ξ, ξ ∉ offNullRegion δ → a ξ = 0) (χ : Cutoff) (i : Index) :
    Tendsto (fun n => multiplierRealInput (smoothAngularSymbol a ha B hB hb)
      (localizedGradientLp χ (fSequence n) (fSequence_smooth n) i)) atTop (𝓝 0) ∧
    Tendsto (fun n => multiplierRealInput (smoothAngularSymbol a ha B hB hb)
      (localizedGradientLp χ (wSequence n) (wSequence_smooth n) i)) atTop (𝓝 0) ∧
    Tendsto (fun n => multiplierRealInput (smoothAngularSymbol a ha B hB hb)
      (productGradientLp χ (fSequence n) (fSequence_smooth n) i)) atTop (𝓝 0) ∧
    Tendsto (fun n => multiplierRealInput (smoothAngularSymbol a ha B hB hb)
      (productGradientLp χ (wSequence n) (wSequence_smooth n) i)) atTop (𝓝 0) :=
  ⟨f_fixedMultiplier_localizedGradient_tendsto_zero hδ _ hs χ i,
    w_fixedMultiplier_localizedGradient_tendsto_zero hδ _ hs χ i,
    f_fixedMultiplier_productGradient_tendsto_zero hδ _ hs χ i,
    w_fixedMultiplier_productGradient_tendsto_zero hδ _ hs χ i⟩

abbrev GradientL2 := PiLp 2 (fun _ : Index => Fourier.ComplexL2 Space)

def localizedGradientProjection (m : Fourier.BoundedSymbol Space) (χ : Cutoff)
    (h : Space → ℝ) (hh : ContDiff ℝ ∞ h) : GradientL2 :=
  WithLp.toLp 2 (fun i => multiplierRealInput m (localizedGradientLp χ h hh i))

def productGradientProjection (m : Fourier.BoundedSymbol Space) (χ : Cutoff)
    (h : Space → ℝ) (hh : ContDiff ℝ ∞ h) : GradientL2 :=
  WithLp.toLp 2 (fun i => multiplierRealInput m (productGradientLp χ h hh i))

theorem localizedGradientProjection_norm_sq (m : Fourier.BoundedSymbol Space) (χ : Cutoff)
    (h : Space → ℝ) (hh : ContDiff ℝ ∞ h) :
    ‖localizedGradientProjection m χ h hh‖^2 =
      ∑ i : Index, ‖multiplierRealInput m (localizedGradientLp χ h hh i)‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ _

theorem productGradientProjection_norm_sq (m : Fourier.BoundedSymbol Space) (χ : Cutoff)
    (h : Space → ℝ) (hh : ContDiff ℝ ∞ h) :
    ‖productGradientProjection m χ h hh‖^2 =
      ∑ i : Index, ‖multiplierRealInput m (productGradientLp χ h hh i)‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ _

theorem gradientL2_tendsto_zero {u : ℕ → Index → Fourier.ComplexL2 Space}
    (hu : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 0)) :
    Tendsto (fun n => WithLp.toLp 2 (u n)) atTop (𝓝 (0 : GradientL2)) := by
  have pointwise : Tendsto u atTop (𝓝 (fun _ : Index => (0 : Fourier.ComplexL2 Space))) :=
    tendsto_pi_nhds.mpr hu
  exact ((PiLp.continuous_toLp 2 (fun _ : Index => Fourier.ComplexL2 Space)).tendsto _).comp pointwise

theorem fixed_offNull_gradient_localization {δ : ℝ} (hδ : 0 < δ)
    (m : Fourier.BoundedSymbol Space) (hm : ∀ ξ, ξ ∉ offNullRegion δ → m ξ = 0)
    (χ : Cutoff) :
    Tendsto (fun n => localizedGradientProjection m χ (fSequence n) (fSequence_smooth n))
      atTop (𝓝 0) ∧
    Tendsto (fun n => localizedGradientProjection m χ (wSequence n) (wSequence_smooth n))
      atTop (𝓝 0) ∧
    Tendsto (fun n => productGradientProjection m χ (fSequence n) (fSequence_smooth n))
      atTop (𝓝 0) ∧
    Tendsto (fun n => productGradientProjection m χ (wSequence n) (wSequence_smooth n))
      atTop (𝓝 0) :=
  ⟨gradientL2_tendsto_zero (f_fixedMultiplier_localizedGradient_tendsto_zero hδ m hm χ),
    gradientL2_tendsto_zero (w_fixedMultiplier_localizedGradient_tendsto_zero hδ m hm χ),
    gradientL2_tendsto_zero (f_fixedMultiplier_productGradient_tendsto_zero hδ m hm χ),
    gradientL2_tendsto_zero (w_fixedMultiplier_productGradient_tendsto_zero hδ m hm χ)⟩

def symbolZeroAtOrigin (m : Fourier.BoundedSymbol Space) : Fourier.BoundedSymbol Space where
  toFun ξ := if ξ = 0 then 0 else m ξ
  measurable := by
    have nonzero : ∀ᵐ ξ : Space ∂volume, ξ ≠ 0 := by simp [ae_iff]
    exact m.measurable.congr (nonzero.mono (fun ξ hx => by simp [hx]))
  bound := m.bound
  bound_nonneg := m.bound_nonneg
  norm_le ξ := by
    by_cases hx : ξ = 0
    · simpa [hx] using m.bound_nonneg
    · simpa [hx] using m.norm_le ξ

theorem fixed_offNull_gradient_localization_away_zero {δ : ℝ} (hδ : 0 < δ)
    (m : Fourier.BoundedSymbol Space)
    (hm : ∀ ξ, ξ ≠ 0 → ξ ∉ offNullRegion δ → m ξ = 0) (χ : Cutoff) :
    Tendsto (fun n => localizedGradientProjection m χ (fSequence n) (fSequence_smooth n))
      atTop (𝓝 0) ∧
    Tendsto (fun n => localizedGradientProjection m χ (wSequence n) (wSequence_smooth n))
      atTop (𝓝 0) ∧
    Tendsto (fun n => productGradientProjection m χ (fSequence n) (fSequence_smooth n))
      atTop (𝓝 0) ∧
    Tendsto (fun n => productGradientProjection m χ (wSequence n) (wSequence_smooth n))
      atTop (𝓝 0) := by
  have eqMultiplier : Fourier.fourierMultiplier m = Fourier.fourierMultiplier (symbolZeroAtOrigin m) :=
    multipliers_eq_of_eq_away_zero m _ (fun ξ hx => by simp [symbolZeroAtOrigin, hx])
  have support (ξ : Space) (outside : ξ ∉ offNullRegion δ) : symbolZeroAtOrigin m ξ = 0 := by
    by_cases hx : ξ = 0
    · simp [symbolZeroAtOrigin, hx]
    · simpa [symbolZeroAtOrigin, hx] using hm ξ hx outside
  simpa only [localizedGradientProjection, productGradientProjection, multiplierRealInput, ← eqMultiplier]
    using fixed_offNull_gradient_localization hδ (symbolZeroAtOrigin m) support χ

end AnalysisFormalization.CubicOffNull
