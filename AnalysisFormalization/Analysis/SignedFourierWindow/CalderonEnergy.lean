module

public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonSplit

@[expose] public section

/-! # L¹ and L² bounds for the good part of the decomposition -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory
open scoped ENNReal

theorem good_energy {ι : Type*} [Countable ι] (f g : Space → ℂ) (b : ι → Space → ℂ)
    (hf : Integrable f) (hg : Measurable g) (hb : ∀ i, Integrable (b i))
    (hsplit : ∀ x, g x + ∑' i, b i x = f x)
    (mass : (∑' i, ∫⁻ x, ‖b i x‖ₑ) ≤ 2*∫⁻ x, ‖f x‖ₑ)
    (a : ℝ≥0∞) (ha : a < ⊤) (cap : ∀ᵐ x ∂volume, ‖g x‖ₑ ≤ a*256) :
    Integrable g ∧ (∫⁻ x, ‖g x‖ₑ) ≤ 3*∫⁻ x, ‖f x‖ₑ ∧
    MemLp g 2 volume ∧ (∫⁻ x, ‖g x‖ₑ^2) ≤ (a*768)*∫⁻ x, ‖f x‖ₑ := by
  let M := ∫⁻ x, ‖f x‖ₑ
  have finite_mass : M < ⊤ := hasFiniteIntegral_iff_eNorm.mp hf.hasFiniteIntegral
  have pointwise (x : Space) : ‖g x‖ₑ ≤ ‖f x‖ₑ + ∑' i, ‖b i x‖ₑ := by
    rw [eq_sub_of_add_eq (hsplit x), sub_eq_add_neg]
    refine (eNorm_add_le _ _).trans ?_
    rw [eNorm_neg]
    exact add_le_add le_rfl eNorm_tsum_le_tsum_eNorm
  have one : (∫⁻ x, ‖g x‖ₑ) ≤ 3*M := by
    apply (lintegral_mono pointwise).trans
    rw [lintegral_add_left' hf.aestronglyMeasurable.eNorm,
      lintegral_tsum (fun i => (hb i).aestronglyMeasurable.eNorm)]
    calc
      _ ≤ M + 2*M := add_le_add le_rfl mass
      _ = _ := by ring
  have two : (∫⁻ x, ‖g x‖ₑ^2) ≤ (a*768)*M := by
    calc
      _ ≤ ∫⁻ x, (a*256)*‖g x‖ₑ := lintegral_mono_ae (cap.mono fun x hx => by
        rw [pow_two]
        exact mul_le_mul_left hx _)
      _ = (a*256)*∫⁻ x, ‖g x‖ₑ := lintegral_const_mul _ hg.eNorm
      _ ≤ (a*256)*(3*M) := mul_le_mul_right one _
      _ = _ := by ring
  have finite_one := one.trans_lt (ENNReal.mul_lt_top (by norm_num) finite_mass)
  have finite_two := two.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ha (by norm_num)) finite_mass)
  have memLp : MemLp g 2 volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num : (2:ℝ≥0∞) ≠ ⊤) hg.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) finite_two.ne
  exact ⟨⟨hg.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr finite_one⟩, one, memLp, two⟩

end AnalysisFormalization.Analysis.SignedFourierWindow
