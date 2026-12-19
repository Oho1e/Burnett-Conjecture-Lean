module

public import AnalysisFormalization.Analysis.AngularCaps.LinearFourierChange

@[expose] public section

/-! # Linear pullback on complex Lp spaces -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Analysis.CapFourier

open Filter MeasureTheory
open scoped ENNReal

abbrev ComplexLp (p : ℝ≥0∞) := Lp ℂ p (volume : Measure Space)

def pullbackNormFactor (A : Space ≃L[ℝ] Space) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (linearJacobian A)⁻¹ ^ (1 / p).toReal

theorem pullbackNormFactor_symm_mul (A : Space ≃L[ℝ] Space) (p : ℝ≥0∞) :
    (pullbackNormFactor A p).toReal * (pullbackNormFactor A.symm p).toReal = 1 := by
  rw [← ENNReal.toReal_mul]
  have reciprocal : ENNReal.ofReal (linearJacobian A)⁻¹ * ENNReal.ofReal (linearJacobian A) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (linearJacobian_pos A).le),
      inv_mul_cancel₀ (linearJacobian_pos A).ne', ENNReal.ofReal_one]
  rw [pullbackNormFactor, pullbackNormFactor, linearJacobian_symm, inv_inv,
    ← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, reciprocal, ENNReal.one_rpow, ENNReal.toReal_one]

theorem quasiMeasurePreserving_linear (A : Space ≃L[ℝ] Space) :
    QuasiMeasurePreserving A (volume : Measure Space) volume := by
  have measurable : Measurable A := A.continuous.measurable
  refine ⟨measurable.aemeasurable, ?_⟩
  rw [map_linear_volume]
  exact Measure.smul_absolutelyContinuous

theorem memLp_comp_linearEquiv {p : ℝ≥0∞} {f : Space → ℂ}
    (A : Space ≃L[ℝ] Space) (hf : MemLp f p volume) : MemLp (f ∘ A) p volume := by
  have scaled : MemLp f p (Measure.map A volume) := by
    rw [map_linear_volume]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact scaled.comp_of_map A.continuous.measurable.aemeasurable

theorem eLpNorm_comp_linearEquiv {p : ℝ≥0∞} (hp : p ≠ ∞) {f : Space → ℂ}
    (A : Space ≃L[ℝ] Space) (hf : AEStronglyMeasurable f volume) :
    eLpNorm (f ∘ A) p volume = pullbackNormFactor A p * eLpNorm f p volume := by
  have mapped : AEStronglyMeasurable f (Measure.map A volume) :=
    hf.mono_ac (quasiMeasurePreserving_linear A).absolutelyContinuous
  rw [← eLpNorm_map_measure mapped A.continuous.measurable.aemeasurable, map_linear_volume,
    eLpNorm_smul_measure_of_ne_top hp f _ hf, pullbackNormFactor, smul_eq_mul]

def LinearLpPullbackAux.pullbackRep {p : ℝ≥0∞} (A : Space ≃L[ℝ] Space) (f : ComplexLp p) : ComplexLp p :=
  (memLp_comp_linearEquiv A (Lp.memLp f)).toLp (f ∘ A)

open LinearLpPullbackAux

theorem LinearLpPullbackAux.pullbackRep_ae {p : ℝ≥0∞} (A : Space ≃L[ℝ] Space) (f : ComplexLp p) :
    (pullbackRep A f : Space → ℂ) =ᵐ[volume] f ∘ A :=
  (memLp_comp_linearEquiv A (Lp.memLp f)).coeFn_toLp

theorem LinearLpPullbackAux.pullbackRep_norm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (A : Space ≃L[ℝ] Space) (f : ComplexLp p) : ‖pullbackRep A f‖ = (pullbackNormFactor A p).toReal * ‖f‖ := by
  rw [Lp.norm_def (pullbackRep A f), eLpNorm_congr_ae (pullbackRep_ae A f),
    eLpNorm_comp_linearEquiv hp A (Lp.aestronglyMeasurable f), ENNReal.toReal_mul, ← Lp.norm_def f]

def LinearLpPullbackAux.pullbackLinear {p : ℝ≥0∞} (A : Space ≃L[ℝ] Space) : ComplexLp p →ₗ[ℂ] ComplexLp p where
  toFun := pullbackRep A
  map_add' := by
    intro f g
    apply Lp.ext
    filter_upwards [pullbackRep_ae A (f + g), pullbackRep_ae A f, pullbackRep_ae A g,
      (quasiMeasurePreserving_linear A).ae_eq_comp (Lp.coeFn_add f g),
      Lp.coeFn_add (pullbackRep A f) (pullbackRep A g)] with x sum_repr left_repr right_repr sum_at_image sum_after_pullback
    simp only [Function.comp_apply, Pi.add_apply] at *
    exact sum_repr.trans (sum_at_image.trans (by rw [sum_after_pullback, left_repr, right_repr]))
  map_smul' := by
    intro c f
    apply Lp.ext
    filter_upwards [pullbackRep_ae A (c • f), pullbackRep_ae A f,
      (quasiMeasurePreserving_linear A).ae_eq_comp (Lp.coeFn_smul c f),
      Lp.coeFn_smul c (pullbackRep A f)] with x scaled_repr represented scale_at_image scale_after_pullback
    simp only [Function.comp_apply, Pi.smul_apply, RingHom.id_apply] at *
    exact scaled_repr.trans (scale_at_image.trans (by rw [scale_after_pullback, represented]))

def linearLpPullback {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (A : Space ≃L[ℝ] Space) :
    ComplexLp p →L[ℂ] ComplexLp p := by
  apply (pullbackLinear (p := p) A).mkContinuous (pullbackNormFactor A p).toReal
  intro f
  change ‖pullbackRep A f‖ ≤ (pullbackNormFactor A p).toReal * ‖f‖
  exact (pullbackRep_norm hp A f).le

theorem linearLpPullback_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (A : Space ≃L[ℝ] Space) (f : ComplexLp p) :
    (linearLpPullback hp A f : Space → ℂ) =ᵐ[volume] f ∘ A := pullbackRep_ae A f

theorem linearLpPullback_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (A : Space ≃L[ℝ] Space) {f : Space → ℂ} (hf : MemLp f p volume) :
    linearLpPullback hp A (hf.toLp f) = (memLp_comp_linearEquiv A hf).toLp (f ∘ A) := by
  apply Lp.ext
  have represented := (quasiMeasurePreserving_linear A).ae_eq_comp hf.coeFn_toLp
  exact (linearLpPullback_ae hp A (hf.toLp f)).trans
    (represented.trans (memLp_comp_linearEquiv A hf).coeFn_toLp.symm)

theorem linearLpPullback_norm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (A : Space ≃L[ℝ] Space) (f : ComplexLp p) :
    ‖linearLpPullback hp A f‖ = (pullbackNormFactor A p).toReal * ‖f‖ := pullbackRep_norm hp A f

end AnalysisFormalization.Analysis.CapFourier
