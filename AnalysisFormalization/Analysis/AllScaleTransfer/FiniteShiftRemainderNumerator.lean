module

public import AnalysisFormalization.Analysis.AllScaleTransfer.PositiveRatioTrace
public import AnalysisFormalization.Analysis.AllScaleTransfer.FixedAnnularCutoff

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 5000000

noncomputable section

namespace AnalysisFormalization.A05.BoxFourier

open Set Metric Filter Nat AnalysisFormalization.Analysis
open scoped ContDiff Topology

theorem fixedShift_norm_smul_jet_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Set E} (hV : IsOpen V)
    {f : E → ℝ} {g : E → F}
    (hf : ContDiffOn ℝ 100 f V) (hg : ContDiffOn ℝ 100 g V)
    {z : E} (hz : z ∈ V) {n : ℕ} (hn : n ≤ 40) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (bf : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f z‖ ≤ B)
    (bg : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g z‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun x => f x • g x) z‖ ≤ (2 : ℝ)^40 * B * C := by
  have order : (n : WithTop ℕ∞) ≤ 100 := by exact_mod_cast (hn.trans (by decide : 40 ≤ 100))
  rw [← iteratedFDerivWithin_of_isOpen n hV hz]
  refine (norm_iteratedFDerivWithin_smul_le hf hg hV.uniqueDiffOn hz order).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B * C := by
      apply Finset.sum_le_sum
      intro i hi
      have i_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [iteratedFDerivWithin_of_isOpen i hV hz, iteratedFDerivWithin_of_isOpen (n - i) hV hz]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (bf i i_le) (by positivity))
        (bg (n - i) (Nat.sub_le n i)) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ)^n * B * C := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      norm_cast
      rw [Nat.sum_range_choose]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hB) hC

private theorem snd_cutoff_jet {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (z : LowRatio.Point) :
    ‖iteratedFDeriv ℝ n (fun x : LowRatio.Point => f x.2) z‖ ≤ ‖iteratedFDeriv ℝ n f z.2‖ := by
  let projection := ContinuousLinearMap.snd ℝ LowRatio.Angles ℝ
  have contraction : ‖projection‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
      rw [one_mul]
      exact norm_snd_le p
  change ‖iteratedFDeriv ℝ n (f ∘ projection) z‖ ≤ ‖iteratedFDeriv ℝ n f (projection z)‖
  rw [projection.iteratedFDeriv_comp_right hf z (WithTop.coe_le_coe.mpr le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) contraction)

/-- Cut off the undivided remainder at the upper end of the ratio window. -/
def cutoffRemainderNumerator (M : LowRatio.Point → ℂ) (χ η : ℝ → ℝ)
    (z : LowRatio.Point) : ℂ :=
  η z.2 • (M z - χ z.2 • M (z.1, 0))

theorem exists_cutoffRemainderNumerator_jets {U : Set LowRatio.Angles} (hU : IsOpen U)
    {u b : ℝ} (hu : 0 < u) (hub : u < b) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    ∃ (η : ℝ → ℝ) (C : ℝ), ContDiff ℝ ∞ η ∧ 0 ≤ C ∧
      (∀ r ∈ Icc 0 u, η r = 1) ∧ (∀ r, b ≤ r → η r = 0) ∧
      ∀ (M : LowRatio.Point → ℂ) (A : ℝ), 0 ≤ A →
        ContDiffOn ℝ 100 M (U ×ˢ Ico 0 b) →
        (∀ n ≤ 100, ∀ z ∈ U ×ˢ Ico 0 b,
          ‖iteratedFDerivWithin ℝ n M (U ×ˢ Ico 0 b) z‖ ≤ A) →
        ContDiffOn ℝ 100 (cutoffRemainderNumerator M χ η) (U ×ˢ Ioi 0) ∧
        ∀ n ≤ 40, ∀ z ∈ U ×ˢ Ioi 0,
          ‖iteratedFDeriv ℝ n (cutoffRemainderNumerator M χ η) z‖ ≤ C * A := by
  let outer := (u + b) / 2
  have u_lt_outer : u < outer := by dsimp [outer]; linarith
  have outer_lt_b : outer < b := by dsimp [outer]; linarith
  let η : ContDiffBump (0 : ℝ) := ⟨u, outer, hu, u_lt_outer⟩
  have smoothη : ContDiff ℝ ∞ (η : ℝ → ℝ) := η.contDiff
  have zeroη (r : ℝ) (hr : outer ≤ r) : η r = 0 := by
    apply η.zero_of_le_dist
    rwa [dist_zero_right, Real.norm_of_nonneg ((hu.trans u_lt_outer).le.trans hr)]
  have oneη (r : ℝ) (hr : r ∈ Icc 0 u) : η r = 1 := by
    apply η.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg hr.1]
    exact hr.2
  obtain ⟨Jχ, Jχ_nonneg, jetsχ⟩ := exists_compact_contDiffOn_jet_bound
    (K := Icc 0 b) isCompact_Icc isOpen_univ (subset_univ _) hχ.contDiffOn 40
  obtain ⟨Jη, Jη_nonneg, jetsη⟩ := exists_compact_contDiffOn_jet_bound
    (K := Icc 0 b) isCompact_Icc isOpen_univ (subset_univ _) smoothη.contDiffOn 40
  let C := (2 : ℝ)^40 * Jη * (1 + (2 : ℝ)^40 * Jχ)
  have C_nonneg : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨η, C, smoothη, C_nonneg, oneη, fun r hr => zeroη r (outer_lt_b.le.trans hr), ?_⟩
  intro M A A_nonneg smoothM jetsM
  let W := LowRatio.Window U 0 b
  let S := U ×ˢ Ico 0 b
  have openW : IsOpen W := hU.prod isOpen_Ioo
  have window_subset : W ⊆ S := fun _ hz => ⟨hz.1,hz.2.1.le,hz.2.2⟩
  let f := cutoffRemainderNumerator M χ η
  let q : LowRatio.Point → ℂ := fun z => χ z.2 • LowRatio.zeroRatioTraceExtension M z
  let N := M - q
  have smoothMW : ContDiffOn ℝ 100 M W := smoothM.mono window_subset
  have jetsMW (n : ℕ) (hn : n ≤ 40) (z : LowRatio.Point) (hz : z ∈ W) :
      ‖iteratedFDeriv ℝ n M z‖ ≤ A := by
    have bound := jetsM n (hn.trans (by decide : 40 ≤ 100)) z (window_subset hz)
    rw [← iteratedFDerivWithin_inter_open openW hz, inter_eq_right.mpr window_subset,
      iteratedFDerivWithin_of_isOpen n openW hz] at bound
    exact bound
  obtain ⟨smoothTrace, jetsTrace⟩ := LowRatio.zeroRatioTraceExtension_jets_of_oneSidedC100
    hU (hu.trans hub) 0 b M A A_nonneg smoothM jetsM
  have maxOrder : (100 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have smoothχW : ContDiffOn ℝ 100 (fun z : LowRatio.Point => χ z.2) W :=
    ((hχ.of_le maxOrder).comp contDiff_snd).contDiffOn
  have smoothηW : ContDiffOn ℝ 100 (fun z : LowRatio.Point => η z.2) W :=
    ((smoothη.of_le maxOrder).comp contDiff_snd).contDiffOn
  have smoothq : ContDiffOn ℝ 100 q W := smoothχW.smul smoothTrace
  have smoothN : ContDiffOn ℝ 100 N W := smoothMW.sub smoothq
  have smoothf : ContDiffOn ℝ 100 f W := smoothηW.smul smoothN
  have vanishes_near (z : LowRatio.Point) (hz : b ≤ z.2) : f =ᶠ[𝓝 z] 0 := by
    have open_set : IsOpen {z : LowRatio.Point | outer < z.2} := isOpen_lt continuous_const continuous_snd
    filter_upwards [open_set.mem_nhds (outer_lt_b.trans_le hz)] with y hy
    change outer < y.2 at hy
    simp only [f, cutoffRemainderNumerator, zeroη _ hy.le, zero_smul, Pi.zero_apply]
  refine ⟨?_, ?_⟩
  · intro z hz
    by_cases before : z.2 < b
    · exact (smoothf.contDiffAt (openW.mem_nhds ⟨hz.1, hz.2, before⟩)).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (vanishes_near z (le_of_not_gt before))).contDiffWithinAt
  · intro n hn z hz
    by_cases before : z.2 < b
    · have inW : z ∈ W := ⟨hz.1, hz.2, before⟩
      have inI : z.2 ∈ Icc 0 b := ⟨hz.2.le, before.le⟩
      have jetsq (i : ℕ) (hi : i ≤ 40) : ‖iteratedFDeriv ℝ i q z‖ ≤ (2 : ℝ)^40 * Jχ * A :=
        fixedShift_norm_smul_jet_le openW smoothχW smoothTrace inW hi Jχ_nonneg A_nonneg
          (fun j hj => (snd_cutoff_jet hχ j z).trans (jetsχ j (hj.trans hi) _ inI))
          (fun j hj => jetsTrace j (hj.trans (hi.trans (by decide : 40 ≤ 100))) z inW)
      have jetsN (i : ℕ) (hi : i ≤ 40) :
          ‖iteratedFDeriv ℝ i N z‖ ≤ (1 + (2 : ℝ)^40 * Jχ) * A := by
        have i_order : (i : WithTop ℕ∞) ≤ 100 := by exact_mod_cast (hi.trans (by decide : 40 ≤ 100))
        have neighborhood := openW.mem_nhds inW
        have smoothAtM := (smoothMW.contDiffAt neighborhood).of_le i_order
        have smoothAtNegq : ContDiffAt ℝ i (-q) z :=
          ((smoothq.contDiffAt neighborhood).of_le i_order).neg
        change ‖iteratedFDeriv ℝ i (M + -q) z‖ ≤ _
        rw [iteratedFDeriv_add_apply smoothAtM smoothAtNegq, iteratedFDeriv_neg_apply]
        calc
          _ ≤ ‖iteratedFDeriv ℝ i M z‖ + ‖iteratedFDeriv ℝ i q z‖ := by
            simpa only [norm_neg] using
              (norm_add_le (iteratedFDeriv ℝ i M z) (-iteratedFDeriv ℝ i q z))
          _ ≤ A + (2 : ℝ)^40 * Jχ * A := add_le_add (jetsMW i hi z inW) (jetsq i hi)
          _ = _ := by ring
      change ‖iteratedFDeriv ℝ n (fun y : LowRatio.Point => η y.2 • N y) z‖ ≤ C * A
      exact (fixedShift_norm_smul_jet_le openW smoothηW smoothN inW hn Jη_nonneg
        (show 0 ≤ (1 + (2 : ℝ)^40 * Jχ) * A by positivity)
        (fun i hi => (snd_cutoff_jet smoothη i z).trans (jetsη i (hi.trans hn) _ inI))
        (fun i hi => jetsN i (hi.trans hn))).trans_eq (by dsimp [C]; ring)
    · have outside : z ∉ tsupport f :=
        notMem_tsupport_iff_eventuallyEq.mpr (vanishes_near z (le_of_not_gt before))
      have zero_jet : iteratedFDeriv ℝ n f z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun member => outside (tsupport_iteratedFDeriv_subset n member))
      rw [zero_jet, norm_zero]
      exact mul_nonneg C_nonneg A_nonneg

end AnalysisFormalization.A05.BoxFourier
