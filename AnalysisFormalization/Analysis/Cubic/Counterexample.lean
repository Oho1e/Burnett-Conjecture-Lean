module

public import AnalysisFormalization.Analysis.Cubic.Distribution
public import AnalysisFormalization.Analysis.Cubic.LocalHminus
public import AnalysisFormalization.Analysis.Sobolev.NonzeroTest

@[expose] public section

/-! # A cubic product with a nonzero distributional limit -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped ContDiff Topology

namespace AnalysisFormalization.CubicCounterexample

open CubicExplicit

abbrev Test := X02.SobolevTestJet.D
abbrev Hminus1 := X02.GraphDual.Graph X02.SobolevTestJet.J →L[ℝ] ℝ

/-- Each localized source acts on the completed first-jet space by a sequence
of continuous linear functionals that tend to zero in operator norm. -/
def StrongHminusLocalZero (T : ℕ → Space → ℝ) : Prop :=
  (∀ n, LocallyIntegrable (T n) (volume : Measure Space)) ∧
  ∀ χ : Test, ∃ L : ℕ → Hminus1, Tendsto L atTop (𝓝 0) ∧
    ∀ (n : ℕ) (φ : Test),
      L n (X02.GraphDual.testMap X02.SobolevTestJet.J φ) =
        ∫ x : Space, (χ : Space → ℝ) x * T n x * (φ : Space → ℝ) x

theorem f_wave_strongHminusLocalZero :
    StrongHminusLocalZero (fun n => waveOperator (fSequence n)) := by
  refine ⟨fun n => (X02.LocalHminus.waveSource_continuous n).locallyIntegrable, fun χ => ?_⟩
  exact ⟨X02.LocalHminus.sourceFunctional χ,
    X02.LocalHminus.sourceFunctional_tendsto_zero χ,
    X02.LocalHminus.sourceFunctional_test χ⟩

theorem w_wave_strongHminusLocalZero :
    StrongHminusLocalZero (fun n => waveOperator (wSequence n)) := by
  have zeroWave (n : ℕ) : waveOperator (wSequence n) = (fun _ => 0) :=
    funext (waveOperator_waveW (N n) (N_ne_zero n))
  constructor
  · intro n
    change LocallyIntegrable (waveOperator (wSequence n)) (volume : Measure Space)
    rw [zeroWave]
    exact continuous_const.locallyIntegrable
  · refine fun χ => ⟨fun _ => 0, tendsto_const_nhds, fun n φ => ?_⟩
    simp [zeroWave]

theorem auxiliary_trilinear_counterexample :
    ∃ f w : ℕ → Space → ℝ,
      (∀ n, ContDiff ℝ ∞ (f n) ∧ ContDiff ℝ ∞ (w n)) ∧
      TendstoUniformly f (fun _ => 0) atTop ∧
      TendstoUniformly w (fun _ => 0) atTop ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (i : Fin 4) (x : Space),
        |D i (f n) x| ≤ C ∧ |D i (w n) x| ≤ C) ∧
      StrongHminusLocalZero (fun n => waveOperator (f n)) ∧
      StrongHminusLocalZero (fun n => waveOperator (w n)) ∧
      (∀ (φ : Test) (n : ℕ), Integrable (fun x : Space => (φ : Space → ℝ) x *
        (nullForm (f n) (w n) x * D 0 (f n) x))) ∧
      (∀ φ : Test, Tendsto (fun n => ∫ x : Space, (φ : Space → ℝ) x *
        (nullForm (f n) (w n) x * D 0 (f n) x)) atTop
        (𝓝 ((-(1 / 4) : ℝ) * (∫ x : Space, (φ : Space → ℝ) x)))) := by
  have gradients : ∀ (n : ℕ) (i : Fin 4) (x : Space),
      |D i (fSequence n) x| ≤ 2 ∧ |D i (wSequence n) x| ≤ 2 :=
    fun n i x => ⟨D_fSequence_abs_le_two n i x,
      (D_wSequence_abs_le_one n i x).trans (by norm_num)⟩
  exact ⟨fSequence, wSequence, fun n => ⟨fSequence_smooth n, wSequence_smooth n⟩,
    CubicFrequencies.tendstoUniformly_fSequence, CubicFrequencies.tendstoUniformly_wSequence,
    ⟨2, by norm_num, gradients⟩, f_wave_strongHminusLocalZero, w_wave_strongHminusLocalZero,
    CubicDistribution.cubic_integrable, CubicDistribution.cubic_integral_tendsto⟩

theorem cubic_unitTest_tendsto_neg_quarter :
    Tendsto (fun n => ∫ x : Space, (X02.NonzeroTest.unitTest : Space → ℝ) x *
      (nullForm (fSequence n) (wSequence n) x * D 0 (fSequence n) x))
      atTop (𝓝 (-(1 / 4) : ℝ)) := by
  simpa only [X02.NonzeroTest.unitTest_integral, mul_one] using
    CubicDistribution.cubic_integral_tendsto X02.NonzeroTest.unitTest

theorem cubic_unitTest_not_tendsto_zero :
    ¬ Tendsto (fun n => ∫ x : Space, (X02.NonzeroTest.unitTest : Space → ℝ) x *
      (nullForm (fSequence n) (wSequence n) x * D 0 (fSequence n) x))
      atTop (𝓝 (0 : ℝ)) := by
  intro zeroLimit
  have sameLimit := tendsto_nhds_unique zeroLimit cubic_unitTest_tendsto_neg_quarter
  norm_num at sameLimit

end AnalysisFormalization.CubicCounterexample
