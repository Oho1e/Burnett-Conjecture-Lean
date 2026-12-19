module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.JointWindowTest

@[expose] public section

/-! # Physical and frequency pairings of the filtered Schwartz tests -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open FourierTransform MeasureTheory
open scoped ContDiff FourierTransform RealInnerProductSpace

/-- The frequency density pairs the third transform at the negative sum frequency. -/
def triDensity (a : Joint → ℂ) (s : ℝ) (f g h : SchwartzMap E ℂ) (p : Joint) : ℂ :=
  a (s • p) * (𝓕 (f : E → ℂ) p.1 * 𝓕 (g : E → ℂ) p.2) * 𝓕 (h : E → ℂ) (-(p.1 + p.2))

theorem integrable_triDensity (a : Joint → ℂ) (ha : HasCompactSupport a) (hs : ContDiff ℝ ∞ a)
    (s : ℝ) (f g h : SchwartzMap E ℂ) : Integrable (triDensity a s f g h) := by
  let F := fourierCLE ℂ (SchwartzMap E ℂ) f
  let G := fourierCLE ℂ (SchwartzMap E ℂ) g
  let H := fourierCLE ℂ (SchwartzMap E ℂ) h
  obtain ⟨C, supremum_bound⟩ := hs.continuous.norm.exists_forall_ge_of_hasCompactSupport ha.norm
  have base : Integrable (fun p : Joint => F p.1 * G p.2) := F.integrable.mul_prod G.integrable
  have continuous_symbol : Continuous (fun p : Joint => a (s • p)) :=
    hs.continuous.comp (show Continuous (fun p : Joint => s • p) by fun_prop)
  have weighted : Integrable (fun p : Joint => a (s • p) * (F p.1 * G p.2)) :=
    base.bdd_mul continuous_symbol.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => supremum_bound (s • p))
  have third_continuous : Continuous (fun p : Joint => H (-(p.1 + p.2))) :=
    H.continuous.comp (continuous_fst.add continuous_snd).neg
  have with_third := weighted.bdd_mul third_continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => H.norm_le_seminorm ℂ (-(p.1 + p.2)))
  exact with_third.congr (Filter.Eventually.of_forall fun p => mul_comm _ _)

def testedBlock (a : Joint → ℂ) (s : ℝ) (f g h : SchwartzMap E ℂ) : ℂ :=
  ∫ x, (∫ y : Joint, blockKernel a y * (f (x-s • y.1) * g (x-s • y.2))) * h x

theorem testedBlock_density (a : Joint → ℂ) (ha : HasCompactSupport a) (hs : ContDiff ℝ ∞ a)
    (s : ℝ) (f g h : SchwartzMap E ℂ) : testedBlock a s f g h = ∫ p, triDensity a s f g h p :=
  block_trilinear_fourier a ha hs s f g h

theorem windowed_density (a : Joint → ℂ) (s : ℝ) (f g h u v w : SchwartzMap E ℂ)
    (t r z : ℝ) (p : Joint) :
    triDensity a s (windowTest u f t) (windowTest v g r) (windowTest w h z) p =
    triDensity a s f g h p * (u (t • p.1) * v (r • p.2) * w (z • (-(p.1 + p.2)))) := by
  simp only [triDensity, windowTest_fourier]
  ring

end AnalysisFormalization.A02.FrequencySplit
