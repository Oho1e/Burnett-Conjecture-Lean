module

public import AnalysisFormalization.Analysis.ShiftedFourierWindow.LowPassFourier

@[expose] public section

/-! # The first-moment bound on the tail of a shifted kernel -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory

def shiftedSpatialKernel (φ : SchwartzMap Space ℂ) (s : ℝ) (q z : Space) : ℂ :=
  (s^4)⁻¹ • φ (s⁻¹ • z + q)

private theorem translated_first_moment (φ : SchwartzMap Space ℂ) (q : Space) :
    Integrable (fun z : Space => ‖z‖ * ‖φ (z+q)‖) ∧
    (∫ z : Space, ‖z‖ * ‖φ (z+q)‖) ≤
      (∫ z : Space, ‖z‖ * ‖φ z‖) + ‖q‖ * ∫ z : Space, ‖φ z‖ := by
  let shifted (z : Space) := ‖z‖ * ‖φ (z+q)‖
  let majorant : Space → ℝ := (fun z => ‖z‖ * ‖φ z‖) + (fun z => ‖q‖ * ‖φ z‖)
  have first : Integrable (fun z : Space => ‖z‖ * ‖φ z‖) := by
    simpa using φ.integrable_pow_mul volume 1
  have zeroth : Integrable (fun z : Space => ‖q‖ * ‖φ z‖) := φ.integrable.norm.const_mul _
  have integrable_majorant : Integrable majorant := first.add zeroth
  have preserve := measurePreserving_add_right (volume : Measure Space) q
  have embedding := (Homeomorph.addRight q).measurableEmbedding
  have integrable_shift : Integrable (fun z : Space => majorant (z+q)) :=
    (preserve.integrable_comp_emb embedding).2 integrable_majorant
  have le_majorant (z : Space) : shifted z ≤ majorant (z+q) := by
    have triangle : ‖z‖ ≤ ‖z+q‖ + ‖q‖ := by simpa using norm_sub_le (z+q) q
    simpa only [majorant, add_mul, Pi.add_apply] using mul_le_mul_of_nonneg_right triangle (norm_nonneg (φ (z+q)))
  have continuous_shifted : Continuous shifted :=
    continuous_norm.mul (φ.continuous.comp (continuous_id.add continuous_const)).norm
  have integrable_moment : Integrable shifted := integrable_shift.mono' continuous_shifted.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by
      have nonnegative : 0 ≤ shifted z := mul_nonneg (norm_nonneg z) (norm_nonneg (φ (z+q)))
      rw [Real.norm_of_nonneg nonnegative]
      exact le_majorant z)
  refine ⟨integrable_moment, ?_⟩
  calc
    _ ≤ ∫ z : Space, majorant (z+q) := integral_mono integrable_moment integrable_shift le_majorant
    _ = ∫ z : Space, majorant z := preserve.integral_comp embedding majorant
    _ = _ := by simp only [majorant, Pi.add_apply, integral_add first zeroth, integral_const_mul]

theorem shifted_spatial_tail (φ : SchwartzMap Space ℂ) (s : ℝ) (hs : 0<s) (q : Space) (d : ℝ) (hd : 0<d) :
    (∫ z in {z : Space | d ≤ ‖z‖}, ‖shiftedSpatialKernel φ s q z‖) ≤
      (s/d) * ((∫ z : Space, ‖z‖ * ‖φ z‖) + ‖q‖ * ∫ z : Space, ‖φ z‖) := by
  let F (z : Space) := ‖z‖ * ‖φ (z+q)‖
  let K (z : Space) := ‖shiftedSpatialKernel φ s q z‖
  let S := {z : Space | d ≤ ‖z‖}
  obtain ⟨integrable_F, translated_bound⟩ := translated_first_moment φ q
  have scale (z : Space) : ‖z‖ * K z = (s/(s^4))*F (s⁻¹ • z) := by
    simp only [F, K, shiftedSpatialKernel, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
      abs_of_pos (inv_pos.mpr (pow_pos hs 4))]
    field_simp
  have integrable_moment : Integrable (fun z : Space => ‖z‖ * K z) := by
    simp_rw [scale]
    exact (integrable_F.comp_smul (inv_ne_zero hs.ne')).const_mul _
  have integrable_K : Integrable K := by
    have preserve := measurePreserving_add_right (volume : Measure Space) q
    have integrable_norm : Integrable (fun z : Space => ‖φ z‖) := φ.integrable.norm
    have integrable_translated : Integrable (fun z : Space => ‖φ (z+q)‖) :=
      (preserve.integrable_comp_emb (Homeomorph.addRight q).measurableEmbedding
        (g := fun z : Space => ‖φ z‖)).2 integrable_norm
    have dilated : Integrable (fun z : Space => ‖φ (s⁻¹ • z+q)‖) :=
      integrable_translated.comp_smul (inv_ne_zero hs.ne')
    simp only [K, shiftedSpatialKernel, norm_smul]
    exact dilated.const_mul ‖(s^4)⁻¹‖
  have measurable : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  have shell : d*(∫ z in S, K z) ≤ ∫ z : Space, ‖z‖*K z := by
    rw [← integral_const_mul]
    calc
      _ ≤ ∫ z in S, ‖z‖*K z := setIntegral_mono_on (integrable_K.const_mul _).integrableOn
        integrable_moment.integrableOn measurable (fun z hz => mul_le_mul_of_nonneg_right hz (norm_nonneg _))
      _ ≤ _ := setIntegral_le_integral integrable_moment
        (Filter.Eventually.of_forall fun z => mul_nonneg (norm_nonneg z) (norm_nonneg _))
  have normalized : (∫ z : Space, ‖z‖*K z) = s*∫ z, F z := by
    simp_rw [scale]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume F hs.le,
      show Module.finrank ℝ Space = 4 from finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
  change (∫ z in S, K z) ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm _ d]
  exact (shell.trans_eq normalized).trans (mul_le_mul_of_nonneg_left translated_bound hs.le)

end AnalysisFormalization.Analysis.SignedFourierWindow
