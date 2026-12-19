module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.BandPartition
public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.BlockOperator

@[expose] public section

/-! # Pointwise convergence of finite dyadic multiplier sums -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open Filter MeasureTheory
open scoped BigOperators ContDiff FourierTransform RealInnerProductSpace Topology

def partialSymbol (m : Joint → ℝ) (N : ℕ) (p : Joint) : ℂ :=
  ∑ k ∈ Finset.range (N + N), symbolBlock m (bandFactor N k • p)

private theorem partialWindow (m : Joint → ℝ) (homogeneous : ∀ t : ℝ, 0 < t → ∀ p, m (t • p) = m p)
    (p : Joint) (N length : ℕ) :
    (∑ k ∈ Finset.range length, symbolBlock m (bandFactor N k • p)) =
    ((ballWindow (bandFactor N 0 • splitFreq.symm p) -
      ballWindow (bandFactor N length • splitFreq.symm p) : ℝ) : ℂ) * (m p : ℂ) := by
  induction length with
  | zero => simp
  | succ length window =>
    have positive : 0 < bandFactor N length := by unfold bandFactor; positivity
    have next : 2 * bandFactor N length = bandFactor N (length + 1) := by
      simp only [bandFactor, pow_succ']
      ring
    rw [Finset.sum_range_succ, window, symbolBlock, map_smul, homogeneous _ positive,
      annularWindow, smul_smul, next]
    push_cast
    ring

theorem partialSymbol_norm_le (m : Joint → ℝ) (homogeneous : ∀ t : ℝ, 0 < t → ∀ p, m (t • p) = m p)
    (p : Joint) (N : ℕ) : ‖partialSymbol m N p‖ ≤ ‖m p‖ := by
  rw [partialSymbol, partialWindow m homogeneous, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_of_le_one_left (norm_nonneg _)
  let u := bandFactor N 0 • splitFreq.symm p
  let v := bandFactor N (N + N) • splitFreq.symm p
  exact abs_le.mpr ⟨by linarith [ballWindow.nonneg (x := u), ballWindow.le_one (x := v)],
    by linarith [ballWindow.le_one (x := u), ballWindow.nonneg (x := v)]⟩

def testCarrier (f v : SchwartzMap E ℂ) (x : E) (p : Joint) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * (inner ℝ p.1 x + inner ℝ p.2 x)) : ℂ) * Complex.I) *
    (𝓕 (f : E → ℂ) p.1 * 𝓕 (v : E → ℂ) p.2)

theorem testCarrier_integrable (f v : SchwartzMap E ℂ) (x : E) : Integrable (testCarrier f v x) := by
  let F : SchwartzMap E ℂ := 𝓕 f
  let V : SchwartzMap E ℂ := 𝓕 v
  have spectra : Integrable (fun p : Joint => F p.1 * V p.2) := F.integrable.mul_prod V.integrable
  have phase_continuous : Continuous (fun p : Joint =>
      Complex.exp ((↑(2 * Real.pi * (inner ℝ p.1 x + inner ℝ p.2 x)) : ℂ) * Complex.I)) := by fun_prop
  have carrier_continuous : Continuous (testCarrier f v x) := by
    convert phase_continuous.mul ((F.continuous.comp continuous_fst).mul (V.continuous.comp continuous_snd)) using 1
    funext p
    simp only [testCarrier, Pi.mul_apply, Function.comp_apply, F, V, SchwartzMap.fourier_coe]
  refine spectra.norm.mono' carrier_continuous.aestronglyMeasurable (.of_forall fun p => ?_)
  simp [testCarrier, F, V, SchwartzMap.fourier_coe, Complex.norm_exp]

theorem partialSymbol_integrals_tendsto (m : Joint → ℝ) (hs : ContDiffOn ℝ ∞ m {p | p ≠ 0})
    (homogeneous : ∀ t : ℝ, 0 < t → ∀ p, m (t • p) = m p)
    (C : ℝ) (bounded : ∀ p, ‖m p‖ ≤ C) (f v : SchwartzMap E ℂ) (x : E) :
    Tendsto (fun N => ∫ p, partialSymbol m N p * testCarrier f v x p)
      atTop (𝓝 (∫ p, (m p : ℂ) * testCarrier f v x p)) := by
  have block_continuous := (symbolBlock_regular m hs).2.continuous
  have partial_continuous (N : ℕ) : Continuous (partialSymbol m N) := by
    apply continuous_finsetSum
    intro k _
    have dilation : Continuous (fun p : Joint => bandFactor N k • p) := by fun_prop
    exact block_continuous.comp dilation
  have carrier := testCarrier_integrable f v x
  refine tendsto_integral_of_dominated_convergence (fun p => C * ‖testCarrier f v x p‖)
    (fun N => (partial_continuous N).aestronglyMeasurable.mul carrier.aestronglyMeasurable)
    (carrier.norm.const_mul C) ?_ ?_
  · intro N
    filter_upwards with p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((partialSymbol_norm_le m homogeneous p N).trans (bounded p)) (norm_nonneg _)
  · have : NullSingletonClass (volume : Measure Joint) := by rw [Measure.volume_eq_prod E E]; infer_instance
    filter_upwards [(Set.countable_singleton (0 : Joint)).ae_notMem volume] with p nonzero
    apply tendsto_const_nhds.congr'
    filter_upwards [annular_partition_symbol m homogeneous p nonzero] with N partition
    simp only [partialSymbol, partition]

end AnalysisFormalization.A02.FrequencySplit
