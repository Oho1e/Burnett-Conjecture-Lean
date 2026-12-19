module

public import AnalysisFormalization.Analysis.CubicEnergy.FourierPairing
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Group.Prod

@[expose] public section

/-! # Uniform Hölder bounds for translated trilinear kernels -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open MeasureTheory
open scoped ENNReal

private theorem translated_norm (f : SchwartzMap E ℂ) (y : E) (p : ℝ≥0∞) :
    eLpNorm (fun x => f (x-y)) p volume = eLpNorm (f : E → ℂ) p volume := by
  have preserve := measurePreserving_add_right (volume : Measure E) (-y)
  simpa only [Function.comp_def, sub_eq_add_neg] using eLpNorm_comp_measurePreserving (p := p)
    (f.continuous.aestronglyMeasurable (μ := (volume : Measure E))) preserve

private theorem product_bound {p s r : ℝ≥0∞} [ENNReal.HolderTriple p s r] (f g : E → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    eLpNorm (fun x => f x * g x) r volume ≤ eLpNorm f p volume * eLpNorm g s volume :=
  eLpNorm_smul_le_mul_eLpNorm (φ := f) (f := g) (p := p) (q := s) (r := r)
    hf.aestronglyMeasurable hg.aestronglyMeasurable

theorem translated_triple_bound {p s r t : ℝ≥0∞} [ENNReal.HolderTriple p s r]
    [ENNReal.HolderTriple r t 1] (f v w : SchwartzMap E ℂ) (y z : E) :
    (∫⁻ x, ‖f (x-y) * v (x-z) * w x‖ₑ) ≤
      eLpNorm (f : E → ℂ) p volume * eLpNorm (v : E → ℂ) s volume * eLpNorm (w : E → ℂ) t volume := by
  let F (x : E) := f (x-y)
  let V (x : E) := v (x-z)
  have hF : Continuous F := f.continuous.comp (continuous_id.sub continuous_const)
  have hV : Continuous V := v.continuous.comp (continuous_id.sub continuous_const)
  have hFV := hF.mul hV
  have measurable : AEStronglyMeasurable (fun x : E => F x * V x * w x) (volume : Measure E) :=
    (hFV.mul w.continuous).aestronglyMeasurable
  change (∫⁻ x, ‖F x * V x * w x‖ₑ) ≤ _
  rw [← eLpNorm_one_eq_lintegral_eNorm measurable]
  refine (product_bound (p := r) (s := t) (fun x => F x * V x) w hFV w.continuous).trans ?_
  have pair := product_bound (p := p) (s := s) (r := r) F V hF hV
  rw [show F = fun x : E => f (x-y) from rfl, show V = fun x : E => v (x-z) from rfl, translated_norm, translated_norm] at pair
  exact mul_le_mul_left pair _

theorem dilated_kernel_trilinear_bound {p s r t : ℝ≥0∞} [ENNReal.HolderTriple p s r]
    [ENNReal.HolderTriple r t 1] (K : Joint → ℂ) (hK : Measurable K)
    (f v w : SchwartzMap E ℂ) (scale : ℝ) :
    (∫⁻ y : Joint, ∫⁻ x, ‖K y * (f (x-scale • y.1) * v (x-scale • y.2) * w x)‖ₑ) ≤
      (∫⁻ y, ‖K y‖ₑ) * (eLpNorm (f : E → ℂ) p volume * eLpNorm (v : E → ℂ) s volume *
        eLpNorm (w : E → ℂ) t volume) := by
  rw [← lintegral_mul_const'' _ hK.eNorm.aemeasurable]
  refine lintegral_mono fun y => ?_
  simp only [eNorm_mul]
  rw [lintegral_const_mul' _ _ eNorm_ne_top]
  simp_rw [← eNorm_mul]
  exact mul_le_mul_right (translated_triple_bound (p := p) (s := s) (r := r) (t := t) f v w _ _) _

end AnalysisFormalization.A02.FrequencySplit
