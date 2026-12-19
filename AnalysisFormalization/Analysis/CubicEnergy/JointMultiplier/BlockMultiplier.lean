module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.BilinearKernel
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-! # The symbol of a dilated joint convolution kernel -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open MeasureTheory FourierTransform
open scoped FourierTransform RealInnerProductSpace ContDiff

theorem splitFreq_inner (u v : Freq8) :
    inner ℝ u v = inner ℝ (splitFreq u).1 (splitFreq v).1 + inner ℝ (splitFreq u).2 (splitFreq v).2 := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type]
  rfl

theorem blockKernel_multiplier (a : Joint → ℂ) (ha : HasCompactSupport a) (hs : ContDiff ℝ ∞ a)
    (s : ℝ) (z : Joint) :
    (∫ y : Joint, Complex.exp ((↑(-2*Real.pi*(inner ℝ (s • y.1) z.1 + inner ℝ (s • y.2) z.2)) : ℂ)*Complex.I) *
      blockKernel a y) = a (s • z) := by
  let symbol : SchwartzMap Freq8 ℂ :=
    (ha.comp_homeomorph splitFreq.toHomeomorph).toSchwartzMap (hs.comp splitFreq.contDiff)
  let transform := fourierCLE ℂ (SchwartzMap Freq8 ℂ)
  let kernel := transform.symm symbol
  have inverse : ((kernel : SchwartzMap Freq8 ℂ) : Freq8 → ℂ) = 𝓕⁻ (fun ξ : Freq8 => a (splitFreq ξ)) :=
    SchwartzMap.fourierInv_coe symbol
  have recovered : 𝓕 (kernel : Freq8 → ℂ) (splitFreq.symm (s • z)) = a (s • z) := by
    have coefficient := congrArg (fun g : SchwartzMap Freq8 ℂ => g (splitFreq.symm (s • z)))
      (transform.apply_symm_apply symbol)
    change 𝓕 (kernel : Freq8 → ℂ) _ = a (splitFreq (splitFreq.symm (s • z))) at coefficient
    rwa [ContinuousLinearEquiv.apply_symm_apply] at coefficient
  let integrand (y : Joint) := Complex.exp ((↑(-2*Real.pi*(inner ℝ (s • y.1) z.1 + inner ℝ (s • y.2) z.2)) : ℂ)*Complex.I) * blockKernel a y
  change (∫ y, integrand y) = _
  rw [← recovered, Real.fourier_eq', ← splitFreq_preserves_volume.integral_comp splitFreq.toHomeomorph.measurableEmbedding integrand]
  apply integral_congr_ae
  filter_upwards with u
  simp only [integrand, blockKernel, ContinuousLinearEquiv.symm_apply_apply, inverse, smul_eq_mul,
    splitFreq_inner u (splitFreq.symm (s • z)), ContinuousLinearEquiv.apply_symm_apply,
    Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, real_inner_smul_right]

end AnalysisFormalization.A02.FrequencySplit
