module

public import AnalysisFormalization.Analysis.SignedFourierWindow.KernelTranslation

@[expose] public section

/-! # Translation bounds for physically scaled kernels -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Set

theorem shiftedSpatialKernel_integrable (φ : SchwartzMap Space ℂ) {s : ℝ} (hs : 0<s) (q : Space) :
    Integrable (shiftedSpatialKernel φ s q) := by
  have measure_preserving := measurePreserving_add_right (volume : Measure Space) q
  have translated : Integrable (fun z : Space => φ (z+q)) :=
    (measure_preserving.integrable_comp_emb (Homeomorph.addRight q).measurableEmbedding
      (g := (φ : Space → ℂ))).2 φ.integrable
  have dilated : Integrable (fun z : Space => φ (s⁻¹ • z+q)) := translated.comp_smul (inv_ne_zero hs.ne')
  change Integrable (fun z : Space => (s^4)⁻¹ • φ (s⁻¹ • z+q))
  exact dilated.fun_smul ((s^4)⁻¹)

private theorem translated_difference_integral (φ : SchwartzMap Space ℂ) (s : ℝ) (hs : 0<s) (q h : Space) :
    (∫ z : Space, ‖shiftedSpatialKernel φ s q (z-h) - shiftedSpatialKernel φ s q z‖) =
      ∫ z : Space, ‖φ (z - s⁻¹ • h) - φ z‖ := by
  let diff (z : Space) := ‖φ (z - s⁻¹ • h) - φ z‖
  let translated (z : Space) := diff (z+q)
  have transformed (z : Space) : ‖shiftedSpatialKernel φ s q (z-h) - shiftedSpatialKernel φ s q z‖ =
      (s^4)⁻¹ * translated (s⁻¹ • z) := by
    simp only [shiftedSpatialKernel, translated, diff, smul_sub]
    rw [sub_add_eq_add_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (pow_pos hs _))]
  calc
    _ = ∫ z, (s^4)⁻¹ * translated (s⁻¹ • z) := integral_congr_ae (Filter.Eventually.of_forall transformed)
    _ = ∫ z, translated z := by
      rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume translated hs.le,
        show Module.finrank ℝ Space = 4 from finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]
    _ = _ := (measurePreserving_add_right (volume : Measure Space) q).integral_comp
      (Homeomorph.addRight q).measurableEmbedding diff

/-- At large scales the translation loss is bounded by the displacement divided by the scale. -/
theorem large_scale_difference (φ : SchwartzMap Space ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ) (q h : Space), 0<s → ‖h‖ ≤ s →
      (∫ z : Space, ‖shiftedSpatialKernel φ s q (z-h) - shiftedSpatialKernel φ s q z‖) ≤ C*(‖h‖/s) := by
  obtain ⟨C, hC, translation⟩ := schwartz_translation_L1 φ
  refine ⟨C, hC, ?_⟩
  intro s q h hs hh
  have norm_rescaled : ‖s⁻¹ • h‖ = ‖h‖ / s := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_eq_div]
  have small_translation : ‖s⁻¹ • h‖ ≤ 1 := norm_rescaled.trans_le ((div_le_one hs).mpr hh)
  rw [translated_difference_integral φ s hs q h, ← norm_rescaled]
  exact translation _ small_translation

private theorem exterior_shift_le (K : Space → ℂ) (hK : Integrable K) (h : Space) :
    (∫ z in {z : Space | 2*‖h‖ ≤ ‖z‖}, ‖K (z-h)‖) ≤ ∫ z in {z : Space | ‖h‖ ≤ ‖z‖}, ‖K z‖ := by
  let S := {z : Space | 2*‖h‖ ≤ ‖z‖}
  let T := {z : Space | ‖h‖ ≤ ‖z‖}
  have measurableS : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  have measurableT : MeasurableSet T := (isClosed_le continuous_const continuous_norm).measurableSet
  have preserve := measurePreserving_add_right (volume : Measure Space) (-h)
  have embedding := (Homeomorph.addRight (-h)).measurableEmbedding
  have integrable_shift {f : Space → ℝ} (hf : Integrable f) : Integrable (fun z => f (z-h)) := by
    simp only [sub_eq_add_neg]
    exact (preserve.integrable_comp_emb embedding (g := f)).2 hf
  have dominated (z : Space) : S.indicator (fun z => ‖K (z-h)‖) z ≤
      T.indicator (fun z => ‖K z‖) (z-h) := by
    by_cases hz : z ∈ S
    · have triangle : ‖z‖ ≤ ‖z-h‖ + ‖h‖ := by simpa using norm_add_le (z-h) h
      have shifted : z-h ∈ T := by
        change 2*‖h‖ ≤ ‖z‖ at hz
        change ‖h‖ ≤ ‖z-h‖
        linarith
      rw [indicator_of_mem hz, indicator_of_mem shifted]
    · rw [indicator_of_notMem hz]
      exact indicator_nonneg (fun z _ => norm_nonneg _) _
  change (∫ z in S, ‖K (z-h)‖) ≤ ∫ z in T, ‖K z‖
  rw [← integral_indicator measurableS, ← integral_indicator measurableT]
  calc
    _ ≤ ∫ z, T.indicator (fun z => ‖K z‖) (z-h) := integral_mono
      ((integrable_shift hK.norm).indicator measurableS)
      (integrable_shift (hK.norm.indicator measurableT)) dominated
    _ = _ := by
      simpa only [sub_eq_add_neg] using preserve.integral_comp embedding (T.indicator fun z => ‖K z‖)

theorem exterior_difference_tail (φ : SchwartzMap Space ℂ) (s : ℝ) (hs : 0<s) (q h : Space) (hh : 0<‖h‖) :
    (∫ z in {z : Space | 2*‖h‖ ≤ ‖z‖}, ‖shiftedSpatialKernel φ s q (z-h) - shiftedSpatialKernel φ s q z‖) ≤
      2*(s/‖h‖)*((∫ z : Space, ‖z‖*‖φ z‖)+‖q‖*(∫ z : Space, ‖φ z‖)) := by
  let K := shiftedSpatialKernel φ s q
  let S := {z : Space | 2*‖h‖ ≤ ‖z‖}
  let T := {z : Space | ‖h‖ ≤ ‖z‖}
  have integrable_K : Integrable K := shiftedSpatialKernel_integrable φ hs q
  have translated : Integrable (fun z : Space => K (z-h)) := by
    simp only [sub_eq_add_neg]
    exact ((measurePreserving_add_right (volume : Measure Space) (-h)).integrable_comp_emb
      (Homeomorph.addRight (-h)).measurableEmbedding (g := K)).2 integrable_K
  have inclusion : S ⊆ T := by
    intro z hz
    change 2*‖h‖ ≤ ‖z‖ at hz
    change ‖h‖ ≤ ‖z‖
    linarith [norm_nonneg h]
  have unshifted_tail : (∫ z in S, ‖K z‖) ≤ ∫ z in T, ‖K z‖ :=
    setIntegral_mono_set integrable_K.norm.integrableOn
      (Filter.Eventually.of_forall fun z => norm_nonneg _) (Filter.Eventually.of_forall inclusion)
  have shifted_tail := exterior_shift_le K integrable_K h
  have tail : (∫ z in T, ‖K z‖) ≤
      (s/‖h‖)*((∫ z : Space, ‖z‖*‖φ z‖)+‖q‖*(∫ z : Space, ‖φ z‖)) := shifted_spatial_tail φ s hs q ‖h‖ hh
  change (∫ z in S, ‖K (z-h)-K z‖) ≤ _
  calc
    _ ≤ ∫ z in S, ‖K (z-h)‖ + ‖K z‖ := integral_mono
      (translated.sub integrable_K).norm.integrableOn (translated.norm.add integrable_K.norm).integrableOn
      (fun _ => norm_sub_le _ _)
    _ = (∫ z in S, ‖K (z-h)‖) + (∫ z in S, ‖K z‖) :=
      integral_add translated.norm.integrableOn integrable_K.norm.integrableOn
    _ ≤ (∫ z in T, ‖K z‖) + (∫ z in T, ‖K z‖) := add_le_add shifted_tail unshifted_tail
    _ ≤ _ := by linarith [tail]

end AnalysisFormalization.Analysis.SignedFourierWindow
