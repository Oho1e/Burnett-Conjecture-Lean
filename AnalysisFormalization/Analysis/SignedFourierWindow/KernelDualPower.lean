module

public import AnalysisFormalization.Analysis.SignedFourierWindow.KernelLpExhaustion

@[expose] public section

/-! # The dual power of a bounded integrable convolution output -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate

def kernelDualPower (p : ℝ) (u : Space → ℂ) (x : Space) : ℂ :=
  conj (u x) * (‖u x‖ ^ (p-2) : ℝ)

theorem kernelDualPower_norm (p : ℝ) (hp : 2<p) (u : Space → ℂ) (x : Space) :
    ‖kernelDualPower p u x‖ = ‖u x‖ ^ (p-1) := by
  rw [kernelDualPower, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_comm,
    ← Real.rpow_add_one' (norm_nonneg _) (show p-2+1 ≠ 0 by linarith)]
  congr 1
  ring

theorem kernelDualPower_product (p : ℝ) (hp : 2<p) (u : Space → ℂ) (x : Space) :
    u x * kernelDualPower p u x = ((‖u x‖ ^ p : ℝ) : ℂ) := by
  rw [kernelDualPower, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
  have exponent := Real.rpow_add_of_nonneg (norm_nonneg (u x)) (by norm_num : (0:ℝ)≤2) (show 0≤p-2 by linarith)
  rw [Real.rpow_two, show 2+(p-2)=p by ring] at exponent
  exact congrArg Complex.ofReal exponent.symm

theorem bounded_L1_norm_power {u : Space → ℂ} (hu : Integrable u) (M : ℝ) (hM : ∀ x, ‖u x‖ ≤ M)
    (s : ℝ) (hs : 1≤s) : Integrable (fun x => ‖u x‖ ^ s) := by
  have measurable := (hu.aestronglyMeasurable.norm.aemeasurable.pow_const s).aestronglyMeasurable
  refine (hu.norm.const_mul (M^(s-1))).mono' measurable ?_
  filter_upwards with x
  change ‖‖u x‖^s‖ ≤ M^(s-1) * ‖u x‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc
    _ = ‖u x‖^(s-1)*‖u x‖ := by
      simpa only [sub_add_cancel] using Real.rpow_add_one' (x := ‖u x‖) (y := s-1) (norm_nonneg _) (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (hM x) (sub_nonneg.mpr hs)) (norm_nonneg _)

theorem kernelDualPower_norms (p : ℝ) (hp : 2<p) (u : Space → ℂ) (hm : Measurable u)
    (hi : Integrable u) (M : ℝ) (hM : ∀ x, ‖u x‖ ≤ M) :
    let P := ENNReal.ofReal p
    let Q := ENNReal.ofReal (p/(p-1))
    let h := kernelDualPower p u
    Measurable h ∧ Integrable h ∧ MemLp u P volume ∧ MemLp h Q volume ∧
      eLpNorm h Q volume = (eLpNorm u P volume)^(p-1) ∧
      ‖∫ x, u x*h x‖ₑ = (eLpNorm u P volume)^p := by
  intro P Q h
  have positive : 0<p := by linarith
  have positive_power : 0<p-1 := by linarith
  have qpos := div_pos positive positive_power
  have p_ne_zero := (ENNReal.ofReal_pos.mpr positive).ne'
  have measurable_h : Measurable h := by
    change Measurable (fun x => conj (u x) * ((‖u x‖ ^ (p-2) : ℝ) : ℂ))
    fun_prop
  have measurable_power : Measurable (fun x => ‖u x‖^(p-1)) := by fun_prop
  have integrable_p := bounded_L1_norm_power hi M hM p (by linarith)
  have mem_u : MemLp u P volume := by
    apply (integrable_norm_rpow_iff hm.aestronglyMeasurable p_ne_zero ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal positive.le] using integrable_p
  have integrable_h : Integrable h := by
    apply (bounded_L1_norm_power hi M hM (p-1) (by linarith)).mono' measurable_h.aestronglyMeasurable
    exact Eventually.of_forall fun x => (kernelDualPower_norm p hp u x).le
  have conjugate_exponent : Q * ENNReal.ofReal (p-1) = P := by
    rw [← ENNReal.ofReal_mul qpos.le, div_mul_cancel₀ _ positive_power.ne']
  have dual_norm : eLpNorm h Q volume = (eLpNorm u P volume)^(p-1) := by
    calc
      _ = eLpNorm (fun x => ‖u x‖^(p-1)) Q volume := eLpNorm_congr_norm_ae
        measurable_h.aestronglyMeasurable measurable_power.aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact kernelDualPower_norm p hp u x)
      _ = _ := by rw [eLpNorm_norm_rpow u hm.aestronglyMeasurable positive_power, conjugate_exponent]
  have mem_h : MemLp h Q volume := by
    rw [memLp_iff, dual_norm]
    exact ENNReal.rpow_lt_top_of_nonneg positive_power.le mem_u.eLpNorm_lt_top.ne
  refine ⟨measurable_h, integrable_h, mem_u, mem_h, dual_norm, ?_⟩
  have integral_eq : (∫ x, u x*h x) = ((∫ x, ‖u x‖^p : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun x => kernelDualPower_product p hp u x)
  have nonnegative (x : Space) : 0 ≤ ‖u x‖^p := Real.rpow_nonneg (norm_nonneg _) _
  rw [integral_eq, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg nonnegative),
    ofReal_integral_eq_lintegral_ofReal integrable_p (Eventually.of_forall nonnegative)]
  have density (x : Space) : ENNReal.ofReal (‖u x‖^p) = ‖u x‖ₑ ^ p := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (u x)) positive.le, ofReal_norm]
  simp_rw [density]
  rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' positive, eLpNorm_eq_eLpNorm' p_ne_zero ENNReal.ofReal_ne_top
    hm.aestronglyMeasurable, ENNReal.toReal_ofReal positive.le]

end AnalysisFormalization.Analysis.SignedFourierWindow
