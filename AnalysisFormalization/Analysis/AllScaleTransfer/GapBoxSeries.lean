module

public import AnalysisFormalization.Analysis.AllScaleTransfer.JointCubeReconstruction
public import AnalysisFormalization.Analysis.AllScaleTransfer.JointModeDecay
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! # Separated Fourier series for localized frequency profiles -/

set_option autoImplicit false
set_option maxHeartbeats 3600000

noncomputable section

namespace AnalysisFormalization.A05.BoxFourier

open MeasureTheory Set Metric Filter AnalysisFormalization.A03
open scoped ContDiff Topology

private theorem cutoff_forty_jets (χ : BoxSpace → ℝ) (hχ : ContDiff ℝ ∞ χ) (P : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n ≤ 40, ∀ z ∈ closedBall (0 : BoxSpace) P,
      ‖iteratedFDeriv ℝ n χ z‖ ≤ K := by
  have orderBound (j : Fin 41) :
      ∃ B : ℝ, ∀ z ∈ closedBall (0 : BoxSpace) P, ‖iteratedFDeriv ℝ j.val χ z‖ ≤ B := by
    have continuous : Continuous (iteratedFDeriv ℝ j.val χ) :=
      hχ.continuous_iteratedFDeriv (by exact_mod_cast (show j.val ≤ (⊤ : ℕ∞) from le_top))
    obtain ⟨B, bound⟩ := (isCompact_closedBall (0 : BoxSpace) P).bddAbove_image
      continuous.norm.continuousOn
    exact ⟨B, fun z hz => bound (mem_image_of_mem _ hz)⟩
  choose B hB using orderBound
  refine ⟨∑ j : Fin 41, max (B j) 0, Finset.sum_nonneg fun j _ => le_max_right _ _, ?_⟩
  intro n hn z hz
  let i : Fin 41 := ⟨n, Nat.lt_succ_of_le hn⟩
  calc
    ‖iteratedFDeriv ℝ n χ z‖ ≤ B i := hB i z hz
    _ ≤ max (B i) 0 := le_max_left _ _
    _ ≤ ∑ j : Fin 41, max (B j) 0 :=
      Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => le_max_right (B j) 0) (Finset.mem_univ i)

private theorem cutoff_profile_forty_jets (P : ℝ) (χ : BoxSpace → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχSupport : tsupport χ ⊆ ball (0 : BoxSpace) P)
    (g : BoxSpace → ℂ) (hg : ContDiffOn ℝ 40 g (ball (0 : BoxSpace) P))
    (K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (cutoffBound : ∀ n ≤ 40, ∀ z ∈ closedBall (0 : BoxSpace) P, ‖iteratedFDeriv ℝ n χ z‖ ≤ K)
    (profileBound : ∀ n ≤ 40, ∀ z ∈ ball (0 : BoxSpace) P, ‖iteratedFDeriv ℝ n g z‖ ≤ M) :
    ContDiff ℝ 40 (fun z => χ z • g z) ∧
      ∀ n ≤ 40, ∀ z : BoxSpace, ‖iteratedFDeriv ℝ n (fun w => χ w • g w) z‖ ≤ (2 : ℝ)^40 * K * M := by
  let U := ball (0 : BoxSpace) P
  let f (z : BoxSpace) := χ z • g z
  have hχ40 : ContDiffOn ℝ 40 χ U := (hχ.of_le (by norm_num)).contDiffOn
  have smoothOn : ContDiffOn ℝ 40 f U := hχ40.smul hg
  have zeroNear (z : BoxSpace) (hz : z ∉ U) : f =ᶠ[𝓝 z] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hχSupport h))] with x hx
    change χ x = 0 at hx
    simp [f, hx]
  refine ⟨contDiff_iff_contDiffAt.mpr (fun z => ?_), ?_⟩
  · by_cases hz : z ∈ U
    · exact smoothOn.contDiffAt (isOpen_ball.mem_nhds hz)
    · exact contDiffAt_const.congr_of_eventuallyEq (zeroNear z hz)
  intro n hn z
  by_cases hz : z ∈ U
  · have finiteOrder : (n : WithTop ℕ∞) ≤ 40 := by exact_mod_cast hn
    have within (p : BoxSpace → ℂ) (j : ℕ) :
        iteratedFDerivWithin ℝ j p U z = iteratedFDeriv ℝ j p z :=
      iteratedFDerivWithin_of_isOpen j isOpen_ball hz
    rw [← within f n]
    refine (norm_iteratedFDerivWithin_smul_le hχ40 hg isOpen_ball.uniqueDiffOn hz finiteOrder).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * K * M := by
        apply Finset.sum_le_sum
        intro j hj
        have jLe : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hz, within g (n - j)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (cutoffBound j (jLe.trans hn) z
            (ball_subset_closedBall hz)) (by positivity))
          (profileBound (n - j) ((Nat.sub_le n j).trans hn) z hz) (norm_nonneg _) (by positivity)
      _ = (2 : ℝ)^n * K * M := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        norm_cast
        rw [Nat.sum_range_choose]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hK) hM
  · have outside : z ∉ tsupport f := notMem_tsupport_iff_eventuallyEq.mpr (zeroNear z hz)
    have zeroJet : iteratedFDeriv ℝ n f z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => outside (tsupport_iteratedFDeriv_subset n h))
    change ‖iteratedFDeriv ℝ n f z‖ ≤ _
    rw [zeroJet, norm_zero]
    positivity

theorem one_le_modePairLoss (ab : FourierModePair) : 1 ≤ modePairLoss ab := by
  unfold modePairLoss spatialLatticeWeight
  exact one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg (spatialLatticeVector ab.1))))
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg (spatialLatticeVector ab.2))))

theorem exists_normalized_gap_box_series (S P : ℝ) (hS : 0 < S) (hSP : S < P) :
    ∃ (χ : BoxSpace → ℝ) (C : ℝ),
      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ ball (0 : BoxSpace) P ∧
      (∀ z ∈ closedBall (0 : BoxSpace) S, χ z = 1) ∧ 0 ≤ C ∧
      ∀ (g : ℕ → BoxSpace → ℂ) (A : ℝ), 0 ≤ A →
      (∀ s, ContDiffOn ℝ 99 (g s) (ball (0 : BoxSpace) P)) →
      (∀ s n, n ≤ 40 → ∀ z ∈ ball (0 : BoxSpace) P,
        ‖iteratedFDeriv ℝ n (g s) z‖ ≤ A * radialGapDecay s) →
      ∀ s,
        let c (ab : FourierModePair) :=
          boxCubeFourierCoefficient P (modeIndex ab) (fun z => χ z • g s z)
        (∀ ab, ‖c ab‖ ≤ (C * A) * radialGapDecay s * modePairDecay ab) ∧
        ∀ z ∈ closedBall (0 : BoxSpace) S,
          Summable (fun ab => ‖c ab * separatedBoxMode P ab z‖) ∧
          HasSum (fun ab => c ab * separatedBoxMode P ab z) (g s z) := by
  let R := (S + P) / 2
  have hSR : S < R := by dsimp [R]; linarith
  have hRP : R < P := by dsimp [R]; linarith
  have positiveP : 0 < P := hS.trans hSP
  let bump : ContDiffBump (0 : BoxSpace) := ⟨S, R, hS, hSR⟩
  let χ : BoxSpace → ℝ := bump
  have smoothCutoff : ContDiff ℝ ∞ χ := bump.contDiff
  have supportClosed : tsupport χ ⊆ closedBall (0 : BoxSpace) R := by rw [bump.tsupport_eq]
  have supportOpen := supportClosed.trans (closedBall_subset_ball hRP)
  have cutoffOne : ∀ z ∈ closedBall (0 : BoxSpace) S, χ z = 1 :=
    fun _ hz => bump.one_of_mem_closedBall hz
  obtain ⟨K, hK, cutoffBound⟩ := cutoff_forty_jets χ smoothCutoff P
  let C := boxDecayConstant P * ((2 : ℝ)^40 * K)
  have nonnegC : 0 ≤ C := by dsimp [C, boxDecayConstant]; positivity
  refine ⟨χ, C, smoothCutoff, supportOpen, cutoffOne, nonnegC, ?_⟩
  intro g A hA hg bg s c
  let f (z : BoxSpace) := χ z • g s z
  let M := A * radialGapDecay s
  have nonnegM : 0 ≤ M := by dsimp [M, radialGapDecay]; positivity
  obtain ⟨smooth, derivativeBound⟩ := cutoff_profile_forty_jets P χ smoothCutoff supportOpen (g s)
    ((hg s).of_le (by norm_num)) K M hK nonnegM cutoffBound (bg s)
  have support : tsupport f ⊆ closedBall (0 : BoxSpace) R :=
    (tsupport_smul_subset_left _ _).trans supportClosed
  have compact : HasCompactSupport f :=
    (isCompact_closedBall (0 : BoxSpace) R).of_isClosed_subset isClosed_closure support
  have coefficientBound (ab : FourierModePair) :
      ‖c ab‖ ≤ (C * A) * radialGapDecay s * modePairDecay ab := by
    have bound := joint_cube_coefficient_pair_decay P positiveP f smooth compact
      (support.trans (closed_ball_subset_box_fourier_cube R P hRP.le)) _ (by positivity)
      (fun n hn z _ => derivativeBound n hn z) ab
    convert bound using 1
    dsimp [C, M]
    ring
  have weighted := (weighted_fourier_modes_at_gap c (C * A) (by positivity) s coefficientBound).1
  have summableNorm : Summable (fun ab => ‖c ab‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun ab => by simpa only [weightedModeCoefficient, mul_one] using
        mul_le_mul_of_nonneg_left (one_le_modePairLoss ab) (norm_nonneg (c ab))) weighted
  have indexedNorm : Summable ((fun k => ‖boxCubeFourierCoefficient P k f‖) ∘ modeIndex) :=
    summableNorm
  have summableCoefficients := (modeIndex.summable_iff.mp indexedNorm).of_norm
  refine ⟨coefficientBound, fun z hz => ?_⟩
  have series := modeIndex.hasSum_iff.mpr (hasSum_box_cube_fourier_series P R positiveP hRP
    f smooth.continuous support summableCoefficients z (closed_ball_subset_box_fourier_cube S P hSP.le hz))
  have value : f z = g s z := by simp [f, cutoffOne z hz]
  rw [value] at series
  refine ⟨?_, series.congr_fun ?_⟩
  · simpa only [norm_mul, norm_separatedBoxMode, mul_one] using summableNorm
  · intro ab
    exact congrArg (fun w => c ab * w) (box_phase_exp_eq_separated P ab z).symm

end AnalysisFormalization.A05.BoxFourier
