module

public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonEnergy
public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonBadSum
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

@[expose] public section

/-! # Distribution estimates for good and bad outputs -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open MeasureTheory
open scoped ENNReal

local notation "Space" => EuclideanSpace ℝ (Fin 4)

/-- Combine the exceptional set estimate with the L² and L¹ distribution bounds. -/
theorem weak_from_good_bad (F G : Space → ℂ) (hmf : Measurable F) (hmg : Measurable G)
    (V : Set Space) (a M B A : ℝ≥0∞) (ha : 0 < a) (hfin : a < ⊤)
    (exc : a * volume V ≤ 4096 * M)
    (good : eLpNorm G 2 volume ^ 2 ≤ B ^ 2 * ((a * 768) * M))
    (bad : (∫⁻ x in Vᶜ, ‖F x - G x‖ₑ) ≤ A * (2 * M)) :
    a * volume {x | 2 * a < ‖F x‖ₑ} ≤ (4096 + 768 * B ^ 2 + 2 * A) * M := by
  let H := {x : Space | a ≤ ‖G x‖ₑ}
  let J := {x : Space | a ≤ ‖F x - G x‖ₑ}
  have hJ : MeasurableSet J := measurableSet_le measurable_const (hmf.sub hmg).eNorm
  have chebyshev : a ^ 2 * volume H ≤ eLpNorm G 2 volume ^ 2 := by
    simpa only [H, ENNReal.toReal_ofNat, ENNReal.rpow_two] using
      mul_meas_ge_le_pow_eLpNorm' (volume : Measure Space) (p := 2) (by norm_num) (by norm_num) a
  have good_level : a * volume H ≤ (768 * B ^ 2) * M := by
    apply (ENNReal.mul_le_mul_iff_right ha.ne' hfin.ne).mp
    calc
      a * (a * volume H) = a ^ 2 * volume H := by ring
      _ ≤ B ^ 2 * ((a * 768) * M) := chebyshev.trans good
      _ = a * ((768 * B ^ 2) * M) := by ring
  have bad_level : a * volume (J ∩ Vᶜ) ≤ A * (2 * M) := by
    rw [← Measure.restrict_apply hJ]
    exact (mul_meas_ge_le_lintegral (μ := volume.restrict Vᶜ) (hmf.sub hmg).eNorm a).trans bad
  have cover : {x : Space | 2 * a < ‖F x‖ₑ} ⊆ (V ∪ H) ∪ (J ∩ Vᶜ) := by
    intro x hx
    by_cases hxV : x ∈ V
    · exact Or.inl (Or.inl hxV)
    by_cases hxH : x ∈ H
    · exact Or.inl (Or.inr hxH)
    refine Or.inr ⟨?_, hxV⟩
    by_contra hxJ
    have triangle : ‖F x‖ₑ ≤ ‖G x‖ₑ + ‖F x - G x‖ₑ := by
      simpa only [show G x + (F x - G x) = F x by abel] using
        eNorm_add_le (G x) (F x - G x)
    have hgood : ‖G x‖ₑ ≤ a := (not_le.mp hxH).le
    have hbad : ‖F x - G x‖ₑ ≤ a := (not_le.mp hxJ).le
    rw [two_mul] at hx
    exact (not_lt_of_ge (triangle.trans (add_le_add hgood hbad))) hx
  have hvolume : volume {x : Space | 2 * a < ‖F x‖ₑ} ≤
      volume V + volume H + volume (J ∩ Vᶜ) := by
    calc
      _ ≤ volume ((V ∪ H) ∪ (J ∩ Vᶜ)) := measure_mono cover
      _ ≤ volume (V ∪ H) + volume (J ∩ Vᶜ) := measure_union_le _ _
      _ ≤ _ := add_le_add (measure_union_le V H) le_rfl
  calc
    _ ≤ a * (volume V + volume H + volume (J ∩ Vᶜ)) := mul_le_mul_right hvolume _
    _ = a * volume V + a * volume H + a * volume (J ∩ Vᶜ) := by ring
    _ ≤ 4096 * M + (768 * B ^ 2) * M + A * (2 * M) :=
      add_le_add (add_le_add exc good_level) bad_level
    _ = _ := by ring

/-- An L² operator bound transfers the integral energy bound of a measurable input. -/
theorem good_output_energy (g G : Space → ℂ) (a M B : ℝ≥0∞)
    (hg : AEStronglyMeasurable g volume)
    (h : eLpNorm G 2 volume ≤ B * eLpNorm g 2 volume)
    (e : (∫⁻ x, ‖g x‖ₑ ^ 2) ≤ (a * 768) * M) :
    eLpNorm G 2 volume ^ 2 ≤ B ^ 2 * ((a * 768) * M) := by
  have hg_square : eLpNorm g 2 volume ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hg
  calc
    _ ≤ (B * eLpNorm g 2 volume) ^ 2 := pow_le_pow_left' h _
    _ = B ^ 2 * (∫⁻ x, ‖g x‖ₑ ^ 2) := by rw [mul_pow, hg_square]
    _ ≤ _ := mul_le_mul_right e _

end AnalysisFormalization.Analysis.SignedFourierWindow
