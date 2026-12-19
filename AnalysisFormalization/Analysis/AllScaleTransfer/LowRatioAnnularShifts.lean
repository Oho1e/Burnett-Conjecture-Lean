module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Bounds on relative dyadic indices in a positive ratio interval -/

set_option autoImplicit false

namespace AnalysisFormalization.Analysis.LowRatio

theorem exists_uniform_annular_shift_bound (ratioLo ratioHi annLo annHi : ℝ)
    (hRatioLo : 0 < ratioLo) (hRatioHi : 0 ≤ ratioHi) (hAnnLo : 0 < annLo) :
    ∃ N : ℕ, ∀ (i j : ℤ) (u v : ℝ),
      annLo * (2 : ℝ) ^ i ≤ u → u ≤ annHi * (2 : ℝ) ^ i →
      annLo * (2 : ℝ) ^ j ≤ v → v ≤ annHi * (2 : ℝ) ^ j →
      ratioLo ≤ u / v → u / v ≤ ratioHi →
      -(N : ℤ) ≤ i - j ∧ i - j ≤ N := by
  let upper := ratioHi * annHi / annLo
  let lower := annHi / (ratioLo * annLo)
  have two_gt_one : (1 : ℝ) < 2 := by norm_num
  have two_positive : (0 : ℝ) < 2 := by norm_num
  obtain ⟨N, hn⟩ := pow_unbounded_of_one_lt (max upper lower) two_gt_one
  refine ⟨N, fun i j u v u_low u_high v_low v_high ratio_low ratio_high => ?_⟩
  have positive_i : 0 < (2 : ℝ) ^ i := zpow_pos two_positive _
  have positive_j : 0 < (2 : ℝ) ^ j := zpow_pos two_positive _
  have positive_v : 0 < v := (mul_pos hAnnLo positive_j).trans_le v_low
  have u_bound := (div_le_iff₀ positive_v).mp ratio_high
  have v_bound := (le_div_iff₀ positive_v).mp ratio_low
  have upper_power : (2 : ℝ) ^ (i - j) ≤ upper := by
    rw [zpow_sub₀ two_positive.ne']
    apply (div_le_iff₀ positive_j).mpr
    calc
      _ ≤ (ratioHi * (annHi * (2 : ℝ) ^ j)) / annLo := by
        apply (le_div_iff₀ hAnnLo).mpr
        rw [mul_comm]
        exact u_low.trans (u_bound.trans (mul_le_mul_of_nonneg_left v_high hRatioHi))
      _ = _ := by dsimp only [upper]; ring
  have lower_power : (2 : ℝ) ^ (j - i) ≤ lower := by
    rw [zpow_sub₀ two_positive.ne']
    apply (div_le_iff₀ positive_i).mpr
    calc
      _ ≤ (annHi * (2 : ℝ) ^ i) / (ratioLo * annLo) := by
        apply (le_div_iff₀ (mul_pos hRatioLo hAnnLo)).mpr
        rw [mul_comm, mul_assoc]
        exact (mul_le_mul_of_nonneg_left v_low hRatioLo.le).trans (v_bound.trans u_high)
      _ = _ := by dsimp only [lower]; ring
  have upper_index : i - j ≤ (N : ℤ) := (zpow_le_zpow_iff_right₀ two_gt_one).mp (by
    simpa only [zpow_natCast] using upper_power.trans ((le_max_left _ _).trans hn.le))
  have lower_index : j - i ≤ (N : ℤ) := (zpow_le_zpow_iff_right₀ two_gt_one).mp (by
    simpa only [zpow_natCast] using lower_power.trans ((le_max_right _ _).trans hn.le))
  exact ⟨by omega, upper_index⟩

end AnalysisFormalization.Analysis.LowRatio
