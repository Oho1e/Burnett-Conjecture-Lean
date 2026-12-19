module

public import AnalysisFormalization.Analysis.SignedFourierWindow.KernelDualPairing
public import AnalysisFormalization.Analysis.SignedFourierWindow.KernelDualPower

@[expose] public section

/-! # Convolution bounds by duality with the reflected kernel -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory
open scoped ENNReal

theorem kernelLp_of_reflected_conjugate (K : Space → ℂ) (hK : Continuous K) (hi : Integrable K)
    (D : ℝ) (hD : ∀ z, ‖K z‖ ≤ D) (p : ℝ) (hp : 2<p) (B : ℝ≥0∞)
    (bound : ∀ h : Space → ℂ, MemLp h (ENNReal.ofReal (p/(p-1))) volume →
      eLpNorm (kernelApply (fun z => K (-z)) h) (ENNReal.ofReal (p/(p-1))) volume ≤
        B * eLpNorm h (ENNReal.ofReal (p/(p-1))) volume)
    (f : Space → ℂ) (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (kernelApply K f) (ENNReal.ofReal p) volume ≤ B * eLpNorm f (ENNReal.ofReal p) volume := by
  apply kernelLp_exhaustion K hK hi D hD p (by linarith) B _ f hf
  intro g measurable_g integrable_g
  let u := kernelApply K g
  let h := kernelDualPower p u
  let P := ENNReal.ofReal p
  let Q := ENNReal.ofReal (p/(p-1))
  let N := eLpNorm u P volume
  let R := kernelApply (fun z => K (-z)) h
  have exponent : 0 < p-1 := by linarith
  have measurable_u : Measurable u := measurable_kernelApply K g hK measurable_g
  obtain ⟨integrable_u, uniform_u⟩ := kernelApply_L1_bounded K hi D hD g integrable_g
  obtain ⟨measurable_h, integrable_h, mem_u, mem_h, norm_h, pairing_h⟩ :=
    kernelDualPower_norms p hp u measurable_u integrable_u _ uniform_u
  have measurable_R : Measurable R := measurable_kernelApply _ h (hK.comp continuous_neg) measurable_h
  have holder : p.HolderConjugate (p/(p-1)) := Real.HolderConjugate.conjExponent (by linarith)
  let _ : ENNReal.HolderConjugate P Q := holder.ennrealOfReal
  have reflect : (∫ x, u x*h x) = ∫ y, g y*R y :=
    kernelApply_bilinear_reflection K hK D hD g h measurable_g measurable_h integrable_g integrable_h
  have holder_bound : eLpNorm (g • R) 1 volume ≤ eLpNorm g P volume * eLpNorm R Q volume :=
    eLpNorm_smul_le_mul_eLpNorm measurable_g.aestronglyMeasurable measurable_R.aestronglyMeasurable
  have product_measurable : AEStronglyMeasurable (g • R) (volume : Measure Space) :=
    measurable_g.aestronglyMeasurable.smul measurable_R.aestronglyMeasurable
  have moment : N^p ≤ (B * eLpNorm g P volume)*N^(p-1) := by
    calc
      _ = ‖∫ y, g y*R y‖ₑ := pairing_h.symm.trans (congrArg (fun z : ℂ => ‖z‖ₑ) reflect)
      _ ≤ ∫⁻ y, ‖g y*R y‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ = eLpNorm (g • R) 1 volume := (eLpNorm_one_eq_lintegral_eNorm product_measurable).symm
      _ ≤ eLpNorm g P volume * eLpNorm R Q volume := holder_bound
      _ ≤ eLpNorm g P volume * (B * eLpNorm h Q volume) := mul_le_mul_right (bound h mem_h) _
      _ = _ := by rw [norm_h]; ring
  change N ≤ B * eLpNorm g P volume
  by_cases zero : N=0
  · rw [zero]
    exact zero_le
  have power_pos : 0 < N^(p-1) := ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr zero) exponent.le
  have power_finite : N^(p-1) < ⊤ := ENNReal.rpow_lt_top_of_nonneg exponent.le mem_u.eLpNorm_lt_top.ne
  have split : N * N^(p-1) = N^p := by
    have sum := ENNReal.rpow_add_of_nonneg (x := N) 1 (p-1) (by norm_num) exponent.le
    rw [ENNReal.rpow_one, show 1+(p-1)=p by ring] at sum
    exact sum.symm
  exact (ENNReal.mul_le_mul_iff_left power_pos.ne' power_finite.ne).mp (split.le.trans moment)

end AnalysisFormalization.Analysis.SignedFourierWindow
