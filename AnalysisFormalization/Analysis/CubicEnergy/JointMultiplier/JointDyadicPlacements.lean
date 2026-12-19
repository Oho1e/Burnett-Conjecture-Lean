module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.JointDyadicWindows
public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.JointKernelSummation
public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.JointSlotExpansion

@[expose] public section

/-! # Dyadic bounds for the three placements of the low window -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open AnalysisFormalization.Analysis.ShiftedFourierWindow
open AnalysisFormalization.Analysis.SignedFourierWindow
open MeasureTheory Finset
open scoped ENNReal ContDiff

def shiftWeight (c : ℝ) (j : ℕ) (y : E) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + ‖(-c⁻¹) • y‖) ^ j)

def sumWindowEnorm (f g h a b c : SchwartzMap E ℂ) (u v w t : ℝ) (n : ℕ) (y : Joint) : ℝ≥0∞ :=
  ∫⁻ x : E, ∑ i : Fin n, ‖translatedEntry (dyadicScale t i)
    (windowTest a f (u * dyadicScale t i)) (windowTest b g (v * dyadicScale t i))
    (windowTest c h (w * dyadicScale t i)) y x‖ₑ

private theorem sumWindowEnorm_eq (f g h a b c : SchwartzMap E ℂ) (u v w t : ℝ) (n : ℕ) (y : Joint) :
    sumWindowEnorm f g h a b c u v w t n y =
      ∫⁻ x : E, ∑ i : Fin n, ‖shiftedTest a f u t i y.1 x *
        shiftedTest b g v t i y.2 x * shiftedTest c h w t i 0 x‖ₑ := by
  simp only [sumWindowEnorm, translatedEntry, shiftedTest, smul_zero, sub_zero]

/-- The low window contributes the fifth power of the weight only when
placed at a translated input. -/
theorem dyadic_three_placements (a d : SchwartzMap E ℂ)
    (hc : HasCompactSupport (a : E → ℂ)) (cut : ∀ ξ, a ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2)
    (p s z : ℝ) (hp : 1 < p) (hs : 1 < s) (hz : 1 < z) (bal : triBalance p s z) :
    ∃ C₁ C₂ C₃ : ℝ≥0∞, C₁ < ⊤ ∧ C₂ < ⊤ ∧ C₃ < ⊤ ∧
      ∀ (u v w t : ℝ), 0 < u → 0 < v → 0 < w → 0 < t →
        ∀ (n : ℕ) (f g h : SchwartzMap E ℂ) (y : Joint),
      (sumWindowEnorm f g h a a d u v w t n y ≤
        C₁ * shiftWeight u 1 y.1 * shiftWeight v 1 y.2 * triLpMass f g h p s z) ∧
      (sumWindowEnorm f g h d a a u v w t n y ≤
        C₂ * shiftWeight u 5 y.1 * shiftWeight v 1 y.2 * triLpMass f g h p s z) ∧
      (sumWindowEnorm f g h a d a u v w t n y ≤
        C₃ * shiftWeight u 1 y.1 * shiftWeight v 5 y.2 * triLpMass f g h p s z) := by
  have balance₁ : triBalance s z p := by
    simpa only [triBalance, add_assoc, add_left_comm, add_comm] using bal
  have balance₂ : triBalance p z s := by
    simpa only [triBalance, add_assoc, add_left_comm, add_comm] using bal
  obtain ⟨C₁, finite₁, last⟩ := dyadic_two_high_one_low a a d hc hc cut cut p s z hp hs hz bal
  obtain ⟨C₂, finite₂, first⟩ := dyadic_two_high_one_low a a d hc hc cut cut s z p hs hz hp balance₁
  obtain ⟨C₃, finite₃, middle⟩ := dyadic_two_high_one_low a a d hc hc cut cut p z s hp hz hs balance₂
  refine ⟨C₁, C₂, C₃, finite₁, finite₂, finite₃, ?_⟩
  intro u v w t hu hv hw ht n f g h y
  have mass₁ : triLpMass g h f s z p = triLpMass f g h p s z := by
    unfold triLpMass
    ac_rfl
  have mass₂ : triLpMass f h g p z s = triLpMass f g h p s z := by
    unfold triLpMass
    ac_rfl
  have move_first (x : E) (i : Fin n) :
      shiftedTest d f u t i y.1 x * shiftedTest a g v t i y.2 x * shiftedTest a h w t i 0 x =
        shiftedTest a g v t i y.2 x * shiftedTest a h w t i 0 x * shiftedTest d f u t i y.1 x := by
    ac_rfl
  have move_middle (x : E) (i : Fin n) :
      shiftedTest a f u t i y.1 x * shiftedTest d g v t i y.2 x * shiftedTest a h w t i 0 x =
        shiftedTest a f u t i y.1 x * shiftedTest a h w t i 0 x * shiftedTest d g v t i y.2 x := by
    ac_rfl
  simp only [sumWindowEnorm_eq, move_first, move_middle, shiftWeight, pow_one]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [smul_zero, norm_zero, add_zero, one_pow, ENNReal.ofReal_one, mul_one] using
      last u v w t hu hv hw ht y.1 y.2 0 n f g h
  · have estimate := first v w u t hv hw hu ht y.2 0 y.1 n g h f
    simp only [smul_zero, norm_zero, add_zero, ENNReal.ofReal_one, mul_one, mass₁] at estimate
    exact estimate.trans_eq (by ac_rfl)
  · simpa only [smul_zero, norm_zero, add_zero, ENNReal.ofReal_one, mul_one, mass₂] using
      middle u w v t hu hw hv ht y.1 0 y.2 n f h g

end AnalysisFormalization.A02.FrequencySplit
