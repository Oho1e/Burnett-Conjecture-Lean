module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.JointFiniteTrilinear

@[expose] public section

/-! # The full-scale joint trilinear form on Schwartz inputs -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open AnalysisFormalization.Analysis.ShiftedFourierWindow
open AnalysisFormalization.Analysis.SignedFourierWindow
open MeasureTheory Filter Finset FourierTransform
open scoped ENNReal FourierTransform ContDiff Topology

def jointTestFactor (f g h : SchwartzMap E ℂ) (p : Joint) : ℂ :=
  𝓕 (f : E → ℂ) p.1 * 𝓕 (g : E → ℂ) p.2 * 𝓕 (h : E → ℂ) (-(p.1 + p.2))

def jointTrilinear (m : Joint → ℝ) (f g h : SchwartzMap E ℂ) : ℂ :=
  ∫ p : Joint, (m p : ℂ) * jointTestFactor f g h p

theorem integrable_jointTestFactor (f g h : SchwartzMap E ℂ) :
    Integrable (jointTestFactor f g h) := by
  let F := fourierCLE ℂ (SchwartzMap E ℂ) f
  let G := fourierCLE ℂ (SchwartzMap E ℂ) g
  let H := fourierCLE ℂ (SchwartzMap E ℂ) h
  have product : Integrable (fun p : Joint => F p.1 * G p.2) :=
    F.integrable.mul_prod G.integrable
  have continuous_H : Continuous (fun p : Joint => H (-(p.1 + p.2))) :=
    H.continuous.comp (continuous_fst.add continuous_snd).neg
  exact product.mul_bdd continuous_H.aestronglyMeasurable
    (Eventually.of_forall fun p => H.norm_le_seminorm ℂ (-(p.1 + p.2)))

theorem joint_symbol_bounded (m : Joint → ℝ) (hs : ContDiffOn ℝ ∞ m {p | p ≠ 0})
    (hhom : ∀ t : ℝ, 0 < t → ∀ z, m (t • z) = m z) : ∃ C : ℝ, ∀ p, ‖m p‖ ≤ C := by
  obtain ⟨C, _, away_from_zero⟩ := degreeZero_derivative_bounds m hs hhom 0
  refine ⟨max C ‖m 0‖, fun p => ?_⟩
  by_cases hp : p = 0
  · exact hp ▸ le_max_right C ‖m 0‖
  · have bound : ‖m p‖ ≤ C := by simpa using away_from_zero p hp
    exact bound.trans (le_max_left _ _)

theorem joint_tested_sums_converge (m : Joint → ℝ) (hs : ContDiffOn ℝ ∞ m {p | p ≠ 0})
    (hhom : ∀ t : ℝ, 0 < t → ∀ z, m (t • z) = m z) (f g h : SchwartzMap E ℂ) :
    Tendsto (fun N => ∑ i : Fin (N + N), testedBlock (symbolBlock m) (bandFactor N (i : ℕ)) f g h)
      atTop (𝓝 (jointTrilinear m f g h)) := by
  obtain ⟨C, bounded⟩ := joint_symbol_bounded m hs hhom
  obtain ⟨compact, smooth⟩ := symbolBlock_regular m hs
  let H := jointTestFactor f g h
  have integrable_H := integrable_jointTestFactor f g h
  have continuous_partial (N : ℕ) : Continuous (partialSymbol m N) := by
    apply continuous_finsetSum
    intro k _
    exact smooth.continuous.comp (show Continuous (fun p : Joint => bandFactor N k • p) by fun_prop)
  have convergence : Tendsto (fun N => ∫ p : Joint, partialSymbol m N p * H p) atTop
      (𝓝 (jointTrilinear m f g h)) := by
    unfold jointTrilinear
    refine tendsto_integral_of_dominated_convergence (fun p => C * ‖H p‖)
      (fun N => (continuous_partial N).aestronglyMeasurable.mul integrable_H.aestronglyMeasurable)
      (integrable_H.norm.const_mul C) ?_ ?_
    · intro N
      filter_upwards with p
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((partialSymbol_norm_le m hhom p N).trans (bounded p)) (norm_nonneg _)
    · have : NullSingletonClass (volume : Measure Joint) := by
        rw [Measure.volume_eq_prod E E]
        infer_instance
      filter_upwards [(Set.countable_singleton (0 : Joint)).ae_notMem volume] with p nonzero
      apply tendsto_const_nhds.congr'
      filter_upwards [annular_partition_symbol m hhom p nonzero] with N partition
      simp only [partialSymbol, partition, H]
  refine convergence.congr fun N => ?_
  have density (t : ℝ) :
      triDensity (symbolBlock m) t f g h = fun p => symbolBlock m (t • p) * H p := by
    funext p
    simp only [triDensity, H, jointTestFactor, mul_assoc]
  have integrable_band (k : ℕ) : Integrable (fun p : Joint => symbolBlock m (bandFactor N k • p) * H p) :=
    density (bandFactor N k) ▸ integrable_triDensity (symbolBlock m) compact smooth _ f g h
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => testedBlock (symbolBlock m) (bandFactor N k) f g h)]
  simp_rw [testedBlock_density (symbolBlock m) compact smooth, density]
  rw [← integral_finsetSum _ (fun k _ => integrable_band k)]
  exact integral_congr_ae (Eventually.of_forall fun p => by simp only [partialSymbol, Finset.sum_mul])

theorem joint_trilinear_weighted (p s z : ℝ) (hp : 1 < p) (hs : 1 < s) (hz : 1 < z)
    (bal : triBalance p s z) :
    ∃ B₁ B₂ B₃ : ℝ≥0∞, B₁ < ⊤ ∧ B₂ < ⊤ ∧ B₃ < ⊤ ∧
      ∀ (m : Joint → ℝ), ContDiffOn ℝ ∞ m {y | y ≠ 0} →
      (∀ t : ℝ, 0 < t → ∀ y, m (t • y) = m y) → ∀ (f g h : SchwartzMap E ℂ),
      ‖jointTrilinear m f g h‖ₑ ≤
        (B₁ * kernelMoment (symbolBlock m) 1 1 + B₂ * kernelMoment (symbolBlock m) 5 1 +
          B₃ * kernelMoment (symbolBlock m) 1 5) * triLpMass f g h p s z := by
  obtain ⟨B₁, B₂, B₃, finite₁, finite₂, finite₃, bound⟩ := joint_finite_trilinear p s z hp hs hz bal
  refine ⟨B₁, B₂, B₃, finite₁, finite₂, finite₃, fun m hm homogeneous f g h => ?_⟩
  have sums := joint_tested_sums_converge m hm homogeneous f g h
  exact le_of_tendsto ((continuous_eNorm.tendsto _).comp sums)
    (Eventually.of_forall fun N => bound m hm (((2 : ℝ)^N)⁻¹) (by positivity) (N + N) f g h)

theorem joint_trilinear_bound (p s z : ℝ) (hp : 1 < p) (hs : 1 < s) (hz : 1 < z)
    (bal : triBalance p s z) (m : Joint → ℝ) (hm : ContDiffOn ℝ ∞ m {y | y ≠ 0})
    (hh : ∀ t : ℝ, 0 < t → ∀ y, m (t • y) = m y) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f g h : SchwartzMap E ℂ,
      ‖jointTrilinear m f g h‖ₑ ≤ C * triLpMass f g h p s z := by
  obtain ⟨B₁, B₂, B₃, finite₁, finite₂, finite₃, bound⟩ := joint_trilinear_weighted p s z hp hs hz bal
  obtain ⟨compact, smooth⟩ := symbolBlock_regular m hm
  have moment (j k : ℕ) := kernelMoment_lt_top (symbolBlock m) compact smooth j k
  refine ⟨_, ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩, bound m hm hh⟩
  · exact ENNReal.mul_lt_top finite₁ (moment 1 1)
  · exact ENNReal.mul_lt_top finite₂ (moment 5 1)
  · exact ENNReal.mul_lt_top finite₃ (moment 1 5)

end AnalysisFormalization.A02.FrequencySplit
