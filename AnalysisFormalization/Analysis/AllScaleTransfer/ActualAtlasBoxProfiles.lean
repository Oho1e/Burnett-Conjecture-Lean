module

public import AnalysisFormalization.Analysis.AllScaleTransfer.GapBoxSeries
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-! # Smooth chart weights and derivatives of local frequency profiles -/

set_option autoImplicit false
set_option maxHeartbeats 3400000

noncomputable section

namespace AnalysisFormalization.A05.BoxFourier

open Set Metric
open scoped ContDiff Manifold

theorem exists_box_chart_weights {ι : Type*} [Fintype ι] {K : Set BoxSpace}
    (hK : IsCompact K) (V : ι → Set BoxSpace) (hV : ∀ i, IsOpen (V i))
    (hCover : K ⊆ ⋃ i, V i) (P : ℝ) :
    ∃ (ρ : ι → BoxSpace → ℝ) (D : ℝ), 0 ≤ D ∧
      (∀ i, ContDiff ℝ ∞ (ρ i)) ∧ (∀ i, tsupport (ρ i) ⊆ V i) ∧
      (∀ z ∈ K, ∑ i, ρ i z = 1) ∧
      ∀ i n, n ≤ 40 → ∀ z ∈ closedBall (0 : BoxSpace) P, ‖iteratedFDeriv ℝ n (ρ i) z‖ ≤ D := by
  obtain ⟨partition, subordinate⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, BoxSpace) hK.isClosed V hV hCover
  have smooth (i : ι) : ContDiff ℝ ∞ (partition i) :=
    contMDiff_iff_contDiff.mp (partition i).contMDiff
  have unitSum (z : BoxSpace) (hz : z ∈ K) : ∑ i, partition i z = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using partition.sum_eq_one hz
  have continuous (i : ι × Fin 41) :
      Continuous (fun z => ‖iteratedFDeriv ℝ i.2.val (partition i.1) z‖) :=
    ((smooth i.1).continuous_iteratedFDeriv
      (by exact_mod_cast (show i.2.val ≤ (⊤ : ℕ∞) from le_top))).norm
  have bounds (i : ι × Fin 41) : ∃ B : ℝ, ∀ z ∈ closedBall (0 : BoxSpace) P,
      ‖iteratedFDeriv ℝ i.2.val (partition i.1) z‖ ≤ B := by
    obtain ⟨B, upper⟩ := (isCompact_closedBall (0 : BoxSpace) P).bddAbove_image (continuous i).continuousOn
    exact ⟨B, fun z hz => upper (mem_image_of_mem _ hz)⟩
  choose B hB using bounds
  let D := ∑ i : ι × Fin 41, max (B i) 0
  have nonneg (i : ι × Fin 41) : 0 ≤ max (B i) 0 := le_max_right _ _
  refine ⟨fun i => partition i, D, Finset.sum_nonneg (fun i _ => nonneg i),
    smooth, subordinate, unitSum, fun i n hn z hz => ?_⟩
  let k : ι × Fin 41 := (i, ⟨n, Nat.lt_succ_of_le hn⟩)
  calc
    _ ≤ B k := hB k z hz
    _ ≤ max (B k) 0 := le_max_left _ _
    _ ≤ D := Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ k)

theorem weighted_atlas_box_profiles_sum {ι : Type*} [Fintype ι]
    (K : Set BoxSpace) (P : ℝ) (cutoff : ℕ) (ρ : ι → BoxSpace → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hOne : ∀ z ∈ K, ∑ i, ρ i z = 1)
    (hρJet : ∀ i n, n ≤ 40 → ∀ z ∈ closedBall (0 : BoxSpace) P, ‖iteratedFDeriv ℝ n (ρ i) z‖ ≤ D)
    (G : ι → ℕ → BoxSpace → ℂ) (A : ι → ℝ) (hA : ∀ i, 0 ≤ A i)
    (hG : ∀ i s, ContDiff ℝ 99 (G i s))
    (hGJet : ∀ i s n, n ≤ 40 → ∀ z ∈ closedBall (0 : BoxSpace) P,
      ‖iteratedFDeriv ℝ n (G i s) z‖ ≤ A i * radialGapDecay s)
    (original : ℕ → BoxSpace → ℂ)
    (hEq : ∀ i s, cutoff ≤ s → ∀ z ∈ K, ρ i z ≠ 0 → G i s z = original s z) :
    let profile (s : ℕ) (z : BoxSpace) := ∑ i, ρ i z • G i s z
    (∀ s, ContDiff ℝ 99 (profile s)) ∧
    (∀ s n, n ≤ 40 → ∀ z ∈ closedBall (0 : BoxSpace) P, ‖iteratedFDeriv ℝ n (profile s) z‖ ≤
      ((2 : ℝ)^40 * D * ∑ i, A i) * radialGapDecay s) ∧
    ∀ s, cutoff ≤ s → ∀ z ∈ K, profile s z = original s z := by
  intro profile
  have weightSmooth (i : ι) : ContDiff ℝ 99 (ρ i) :=
    (hρ i).of_le (by decide : (99 : WithTop ℕ∞) ≤ ∞)
  have smooth (i : ι) (s : ℕ) : ContDiff ℝ 99 (fun z => ρ i z • G i s z) :=
    (weightSmooth i).smul (hG i s)
  refine ⟨fun s => ContDiff.sum (fun i _ => smooth i s), ?_, ?_⟩
  · intro s n hn z hz
    have order : (n : WithTop ℕ∞) ≤ 99 := by exact_mod_cast hn.trans (by decide : (40 : ℕ) ≤ 99)
    have nonnegGap : 0 ≤ radialGapDecay s := by unfold radialGapDecay; positivity
    have term (i : ι) : ‖iteratedFDeriv ℝ n (fun z => ρ i z • G i s z) z‖ ≤
        (2 : ℝ)^40 * D * A i * radialGapDecay s := by
      refine (norm_iteratedFDeriv_smul_le (weightSmooth i) (hG i s) z order).trans ?_
      calc
        _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * D * (A i * radialGapDecay s) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have leOrder := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (hρJet i j (leOrder.trans hn) z hz) (by positivity))
            (hGJet i s (n-j) ((Nat.sub_le n j).trans hn) z hz)
            (norm_nonneg _) (by positivity)
        _ = (2 : ℝ)^n * D * (A i * radialGapDecay s) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          norm_cast
          rw [Nat.sum_range_choose]
        _ ≤ (2 : ℝ)^40 * D * (A i * radialGapDecay s) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hD)
            (mul_nonneg (hA i) nonnegGap)
        _ = _ := by ring
    change ‖iteratedFDeriv ℝ n (fun z => ∑ i, ρ i z • G i s z) z‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply (u := (Finset.univ : Finset ι)) (f := fun i z => ρ i z • G i s z)
      (fun i _ => ((smooth i s).of_le order).contDiffAt)]
    calc
      _ ≤ ∑ i, (2 : ℝ)^40 * D * A i * radialGapDecay s := norm_sum_le_of_le _ (fun i _ => term i)
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
  · intro s hs z hz
    calc
      profile s z = ∑ i, ρ i z • original s z := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : ρ i z = 0
        · simp only [h, zero_smul]
        · rw [hEq i s hs z hz h]
      _ = (∑ i, ρ i z) • original s z := by rw [Finset.sum_smul]
      _ = _ := by rw [hOne z hz, one_smul]

end AnalysisFormalization.A05.BoxFourier
