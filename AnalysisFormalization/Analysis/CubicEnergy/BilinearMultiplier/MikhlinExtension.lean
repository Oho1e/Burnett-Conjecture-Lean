module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.MikhlinPartition
public import AnalysisFormalization.Analysis.Fourier.SchwartzDensity
public import Mathlib.Analysis.Normed.Operator.Completeness

@[expose] public section

/-! # Extending an L² multiplier from its intersection with Lᵖ -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open Set MeasureTheory Metric AnalysisFormalization.Fourier
open scoped ENNReal

abbrev MikhlinExtensionAux.ELp (p : ℝ≥0∞) := Lp ℂ p (volume : Measure E)

open MikhlinExtensionAux

private def common (p q : ℝ≥0∞) : Submodule ℂ (ELp p) where
  carrier := {x | MemLp (x : E → ℂ) q volume}
  zero_mem' := MemLp.zero.ae_eq (Lp.coeFn_zero ℂ p (volume : Measure E)).symm
  add_mem' {x y} hx hy := (hx.add hy).ae_eq (Lp.coeFn_add x y).symm
  smul_mem' c x hx := (hx.const_smul c).ae_eq (Lp.coeFn_smul c x).symm

private def changeExponent (p q : ℝ≥0∞) : common p q →ₗ[ℂ] ELp q where
  toFun x := x.property.toLp ((x : ELp p) : E → ℂ)
  map_add' x y := by
    apply Lp.ext
    filter_upwards [(x + y).property.coeFn_toLp, x.property.coeFn_toLp, y.property.coeFn_toLp,
      Lp.coeFn_add (x : ELp p) (y : ELp p), Lp.coeFn_add (x.property.toLp _) (y.property.toLp _)]
      with ξ hsum hx hy hp hq
    exact (hsum.trans hp).trans (hq.trans (congrArg₂ (· + ·) hx hy)).symm
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [(c • x).property.coeFn_toLp, x.property.coeFn_toLp,
      Lp.coeFn_smul c (x : ELp p), Lp.coeFn_smul c (x.property.toLp _)] with ξ hsmul hx hp hq
    exact (hsmul.trans hp).trans (hq.trans (congrArg (fun z : ℂ => c • z) hx)).symm

private theorem common_dense (p : ℝ≥0∞) (hp : p ≠ ⊤) [Fact (1 ≤ p)] :
    Dense (common p 2 : Set (ELp p)) := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have positive : 0 < ε / 2 := by positivity
  obtain ⟨g, hg, approximation, compact, hgp⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le hp
    (ENNReal.ofReal_ne_zero_iff.mpr positive)
  refine ⟨hgp.toLp g, (compact.memLp_of_hasCompactSupport (p := 2) hg).ae_eq hgp.coeFn_toLp.symm, ?_⟩
  rw [dist_eq_norm, ← Lp.toLp_coeFn f (Lp.memLp f), ← MemLp.toLp_sub, Lp.norm_toLp]
  have finite := ((Lp.memLp f).sub hgp).eLpNorm_lt_top.ne
  exact ((ENNReal.toReal_le_toReal finite ENNReal.ofReal_ne_top).mpr approximation).trans_lt
    (by simpa only [ENNReal.toReal_ofReal positive.le] using half_lt_self hε)

theorem mikhlin_extend_from_intersection (p : ℝ≥0∞) (hp : p ≠ ⊤) [Fact (1 ≤ p)]
    (T : ComplexL2 E →L[ℂ] ComplexL2 E) (C : ℝ≥0∞) (hc : C < ⊤)
    (bound : ∀ (f : E → ℂ) (h₂ : MemLp f 2 volume), MemLp f p volume →
      eLpNorm (T (h₂.toLp f) : E → ℂ) p volume ≤ C * eLpNorm f p volume) :
    ∃ S : ELp p →L[ℂ] ELp p, (∀ f, ‖S f‖ ≤ C.toReal * ‖f‖) ∧
      ∀ (f : E → ℂ) (h₂ : MemLp f 2 volume) (hₚ : MemLp f p volume),
        (S (hₚ.toLp f) : E → ℂ) =ᵐ[volume] (T (h₂.toLp f) : E → ℂ) := by
  let U := common p 2
  let A := T.toLinearMap.comp (changeExponent p 2)
  have image (x : U) : A x ∈ common 2 p := by
    change MemLp (A x : E → ℂ) p volume
    apply memLp_iff.mpr
    exact (bound _ x.property (Lp.memLp (x : ELp p))).trans_lt
      (ENNReal.mul_lt_top hc (Lp.memLp (x : ELp p)).eLpNorm_lt_top)
  let B := (changeExponent 2 p).comp (A.codRestrict (common 2 p) image)
  have representative (x : U) : (B x : E → ℂ) =ᵐ[volume] (A x : E → ℂ) := (image x).coeFn_toLp
  have bounded (x : U) : ‖B x‖ ≤ C.toReal * ‖x‖ := by
    have hx := bound _ x.property (Lp.memLp (x : ELp p))
    change eLpNorm (A x : E → ℂ) p volume ≤ _ at hx
    rw [← eLpNorm_congr_ae (representative x), ← Lp.eNorm_def, ← Lp.eNorm_def] at hx
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hc.ne eNorm_ne_top) hx
    simpa only [ENNReal.toReal_mul, toReal_eNorm, Submodule.norm_coe] using h
  let Bc := B.mkContinuous C.toReal bounded
  have dense := common_dense p hp
  let embedding := U.subtypeₗᵢ.isometry.isUniformInducing
  let S := Bc.extend U.subtypeL
  have agree (x : U) : S x = B x :=
    ContinuousLinearMap.extend_eq Bc (e := U.subtypeL) dense.denseRange_val embedding x
  refine ⟨S, ?_, ?_⟩
  · intro f
    apply dense.denseRange_val.induction_on (p := fun y => ‖S y‖ ≤ C.toReal * ‖y‖) f
    · exact isClosed_le S.continuous.norm (continuous_const.mul continuous_norm)
    · intro x
      rw [agree]
      exact bounded x
  · intro f h₂ hₚ
    let x : U := ⟨hₚ.toLp f, h₂.ae_eq hₚ.coeFn_toLp.symm⟩
    change (S (x : ELp p) : E → ℂ) =ᵐ[volume] _
    rw [agree]
    have hx : changeExponent p 2 x = h₂.toLp f := MemLp.toLp_congr x.property h₂ hₚ.coeFn_toLp
    have hAx : A x = T (h₂.toLp f) := congrArg T hx
    simpa only [hAx] using representative x

end AnalysisFormalization.A02.FrequencySplit
