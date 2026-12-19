module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.KernelHolder
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-! # The inverse Fourier kernel of a compactly supported joint symbol -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open MeasureTheory FourierTransform
open scoped ENNReal FourierTransform ContDiff

abbrev Freq8 := EuclideanSpace ℝ (Fin 4 ⊕ Fin 4)

def splitFreq : Freq8 ≃L[ℝ] Joint :=
  ((WithLp.linearEquiv 2 ℝ ((Fin 4 ⊕ Fin 4) → ℝ)).trans
    ((LinearEquiv.sumPiEquivProdPi ℝ (Fin 4) (Fin 4) (fun _ => ℝ)).trans
     (LinearEquiv.prodCongr (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm
       (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm))).toContinuousLinearEquiv

theorem splitFreq_preserves_volume : MeasurePreserving splitFreq volume volume := by
  have toLp := PiLp.volume_preserving_toLp (Fin 4)
  have split := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 4 ⊕ Fin 4 => ℝ)
  exact (toLp.prod toLp).comp (split.comp (PiLp.volume_preserving_ofLp _))

def blockKernel (a : Joint → ℂ) (y : Joint) : ℂ :=
  𝓕⁻ (fun ξ : Freq8 => a (splitFreq ξ)) (splitFreq.symm y)

theorem blockKernel_integrable (a : Joint → ℂ) (ha : HasCompactSupport a) (hs : ContDiff ℝ ∞ a) :
    Integrable (blockKernel a) ∧ Continuous (blockKernel a) := by
  let symbol : SchwartzMap Freq8 ℂ :=
    (ha.comp_homeomorph splitFreq.toHomeomorph).toSchwartzMap (hs.comp splitFreq.contDiff)
  let kernel := (fourierCLE ℂ (SchwartzMap Freq8 ℂ)).symm symbol
  have coe_kernel : (kernel : Freq8 → ℂ) = 𝓕⁻ (fun ξ : Freq8 => a (splitFreq ξ)) :=
    SchwartzMap.fourierInv_coe symbol
  have same : blockKernel a = (kernel : Freq8 → ℂ) ∘ splitFreq.symm := by
    funext y
    exact (congrFun coe_kernel (splitFreq.symm y)).symm
  rw [same]
  have preserves := splitFreq_preserves_volume.symm splitFreq.toHomeomorph.toMeasurableEquiv
  exact ⟨preserves.integrable_comp_of_integrable kernel.integrable, kernel.continuous.comp splitFreq.symm.continuous⟩

theorem blockKernel_uniform_pairing (a : Joint → ℂ) (ha : HasCompactSupport a) (hs : ContDiff ℝ ∞ a) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {p s r t : ℝ≥0∞} [ENNReal.HolderTriple p s r]
      [ENNReal.HolderTriple r t 1] (f v w : SchwartzMap E ℂ) (scale : ℝ),
      (∫⁻ y : Joint, ∫⁻ x, ‖blockKernel a y * (f (x-scale • y.1)*v (x-scale • y.2)*w x)‖ₑ) ≤
        C * (eLpNorm (f : E → ℂ) p volume * eLpNorm (v : E → ℂ) s volume * eLpNorm (w : E → ℂ) t volume) := by
  obtain ⟨integrable, continuous⟩ := blockKernel_integrable a ha hs
  refine ⟨∫⁻ y, ‖blockKernel a y‖ₑ, hasFiniteIntegral_iff_eNorm.mp integrable.hasFiniteIntegral, ?_⟩
  intro p s r t _ _ f v w scale
  exact dilated_kernel_trilinear_bound (p := p) (s := s) (r := r) (t := t) _ continuous.measurable f v w scale

end AnalysisFormalization.A02.FrequencySplit
