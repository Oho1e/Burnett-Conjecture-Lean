module

public import AnalysisFormalization.Analysis.CenteredMaximal.MaximalLayerBound

@[expose] public section

/-! # The strong power bound for bounded inputs -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.CenteredMaximal

open MeasureTheory Filter
open scoped ENNReal

def maximalConstant (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2:ℝ)^p*p) * 256 * ENNReal.ofReal (p-1)⁻¹

theorem maximalConstant_finite (p : ℝ) : maximalConstant p < ⊤ := by
  unfold maximalConstant
  finiteness

theorem centeredMax_moment_bounded (g : Space → ℝ) (hg : Measurable g) (hn : ∀ x,0≤g x)
    (H : ℝ) (hH : ∀ x, g x ≤ H) (p : ℝ) (hp : 1<p) :
    (∫⁻ x, (centeredMax (fun y => ENNReal.ofReal (g y)) x)^p) ≤
      maximalConstant p * ∫⁻ x, (ENNReal.ofReal (g x))^p := by
  let G (y : Space) := ENNReal.ofReal (g y)
  let M := centeredMax G
  let c : ℝ := (2:ℝ)^p*p
  have positive : 0 < p := by linarith
  have twop : 0 < (2:ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
  have scale_pos : 0 < c := mul_pos twop positive
  have finite (x : Space) : M x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (centeredMax_le_const G (ENNReal.ofReal H) (fun y => ENNReal.ofReal_le_ofReal (hH y)) x)
  have height_factor (x : Space) : (M x)^p =
      ENNReal.ofReal c * ENNReal.ofReal (((M x).toReal / 2)^p / p) := by
    rw [← ENNReal.ofReal_mul scale_pos.le]
    calc
      _ = ENNReal.ofReal ((M x).toReal ^ p) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg positive.le,
          ENNReal.ofReal_toReal (finite x)]
      _ = _ := by
        congr 1
        rw [Real.div_rpow ENNReal.toReal_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        dsimp only [c]
        field_simp [positive.ne', twop.ne']
  have input_factor (x : Space) : ENNReal.ofReal (g x) * ENNReal.ofReal ((g x)^(p-1)/(p-1)) =
      ENNReal.ofReal (p-1)⁻¹ * (G x)^p := by
    have pow : (g x)^p = (g x)^(p-1) * g x := by
      have add_one := Real.rpow_add_one' (x := g x) (y := p-1) (hn x) (by linarith)
      rwa [sub_add_cancel] at add_one
    rw [← ENNReal.ofReal_mul (hn x)]
    change _ = _ * (ENNReal.ofReal (g x))^p
    rw [ENNReal.ofReal_rpow_of_nonneg (hn x) positive.le,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hp.le))]
    congr 1
    rw [pow, div_eq_mul_inv]
    ring
  change (∫⁻ x, (M x)^p) ≤ maximalConstant p * ∫⁻ x, (G x)^p
  simp_rw [height_factor]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have layer := maximal_layer_bound g hg hn H hH p hp
  simp_rw [input_factor] at layer
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at layer
  exact (mul_le_mul_right layer (ENNReal.ofReal c)).trans_eq (by simp only [maximalConstant, c, mul_assoc])

end AnalysisFormalization.Analysis.CenteredMaximal
