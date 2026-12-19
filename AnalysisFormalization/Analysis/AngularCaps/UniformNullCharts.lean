module

public import AnalysisFormalization.Analysis.AngularCaps.ProjectiveNullGeometry
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # Uniform transversality on projective null charts for compact families -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Metric Set
open scoped BigOperators

theorem chartBox_isCompact (i : Index) : IsCompact (chartBox i) := by
  have closed : IsClosed (chartBox i) := by
    have as_intersection : chartBox i = {x : Vec | x i = 1} ∩ ⋂ j : Index, {x : Vec | |x j| ≤ 1} := by
      ext x
      simp only [chartBox, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [as_intersection]
    exact (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Index => ℝ) i) continuous_const).inter
      (isClosed_iInter fun j => isClosed_le (PiLp.continuous_apply 2 (fun _ : Index => ℝ) j).abs continuous_const)
  refine (isCompact_closedBall (0 : Vec) 2).of_isClosed_subset closed fun x hx => ?_
  rw [mem_closedBall, dist_zero_right]
  simpa only [mul_one] using norm_le_twice_of_coordinates x 1 zero_le_one hx.2

private theorem row_continuous (j : Index) : Continuous (fun p : Form × Vec => rowValue p.1 p.2 j) := by
  unfold rowValue
  apply continuous_finsetSum
  intro i _
  have coefficient : Continuous (fun p : Form × Vec => p.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  exact coefficient.mul ((PiLp.continuous_apply 2 (fun _ : Index => ℝ) i).comp continuous_snd)

private theorem quadratic_continuous : Continuous (fun p : Form × Vec => quadratic p.1 p.2) := by
  unfold quadratic pairing
  exact continuous_finsetSum _ fun j _ =>
    (row_continuous j).mul ((PiLp.continuous_apply 2 (fun _ : Index => ℝ) j).comp continuous_snd)

private def nullChart (K : Set Form) (i : Index) : Set (Form × Vec) := (K ×ˢ chartBox i) ∩ {p | quadratic p.1 p.2 = 0}

private theorem nullChart_compact {K : Set Form} (hK : IsCompact K) (i : Index) : IsCompact (nullChart K i) :=
  (hK.prod (chartBox_isCompact i)).inter_right (isClosed_eq quadratic_continuous continuous_const)

private def transverseSum (i : Index) (p : Form × Vec) : ℝ := ∑ j ∈ Finset.univ.erase i, |rowValue p.1 p.2 j|

private theorem transverseSum_pos {K : Set Form} (hND : ∀ m ∈ K, Nondegenerate m) {i : Index} {p : Form × Vec}
    (hp : p ∈ nullChart K i) : 0 < transverseSum i p := by
  have in_chart : p.2 ∈ chartBox i := hp.1.2
  by_contra! nonpositive
  have transverse_zero (j : Index) (hj : j ≠ i) : rowValue p.1 p.2 j = 0 := by
    apply abs_nonpos_iff.mp
    exact (Finset.single_le_sum (fun k _ => abs_nonneg (rowValue p.1 p.2 k))
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).trans nonpositive
  have coordinate_zero : rowValue p.1 p.2 i = 0 := by
    have null : quadratic p.1 p.2 = 0 := hp.2
    unfold quadratic pairing at null
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [transverse_zero j hj, zero_mul])
      (fun h => (h (Finset.mem_univ i)).elim), in_chart.1, mul_one] at null
    exact null
  have zero : p.2 = 0 := hND p.1 hp.1.1 p.2 (fun j => by
    by_cases hj : j = i
    · simpa only [hj] using coordinate_zero
    · exact transverse_zero j hj)
  exact one_ne_zero (in_chart.1.symm.trans (congrArg (fun x : Vec => x i) zero))

private theorem transverseSum_uniform_positive {K : Set Form} (hK : IsCompact K)
    (hND : ∀ m ∈ K, Nondegenerate m) (i : Index) :
    ∃ a : ℝ, 0 < a ∧ ∀ p ∈ nullChart K i, a ≤ transverseSum i p := by
  by_cases nonempty : (nullChart K i).Nonempty
  · have continuous_sum : Continuous (transverseSum i) := continuous_finsetSum _ fun j _ => (row_continuous j).abs
    obtain ⟨p, hp, minimal⟩ := (nullChart_compact hK i).exists_isMinOn nonempty continuous_sum.continuousOn
    exact ⟨transverseSum i p, transverseSum_pos hND hp, isMinOn_iff.mp minimal⟩
  · exact ⟨1, zero_lt_one, fun p hp => (nonempty ⟨p, hp⟩).elim⟩

theorem exists_uniform_transverse_axis {K : Set Form} (hK : IsCompact K) (hND : ∀ m ∈ K, Nondegenerate m) :
    ∃ a : ℝ, 0 < a ∧ ∀ m ∈ K, ∀ i (x : Vec), x ∈ chartBox i → quadratic m x = 0 →
      ∃ j : Index, j ≠ i ∧ a ≤ |rowValue m x j| := by
  choose scale positive minimum using transverseSum_uniform_positive hK hND
  obtain ⟨i₀, _, least⟩ := Finset.exists_min_image Finset.univ scale Finset.univ_nonempty
  let a := scale i₀ / 4
  refine ⟨a, div_pos (positive i₀) (by norm_num), fun m hm i x hx null => ?_⟩
  have lower : scale i₀ ≤ transverseSum i (m, x) :=
    (least i (Finset.mem_univ i)).trans (minimum i (m, x) ⟨⟨hm, hx⟩, null⟩)
  by_contra! smaller
  have upper : transverseSum i (m, x) ≤ 3 * a := calc
    _ ≤ ∑ _ ∈ (Finset.univ.erase i), a := Finset.sum_le_sum fun j hj => (smaller j (Finset.mem_erase.mp hj).1).le
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.reduceSub, Nat.cast_ofNat]
  have contradictory := lower.trans upper
  dsimp only [a] at contradictory
  linarith only [contradictory, positive i₀]

theorem exists_uniform_row_bound {K : Set Form} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ m ∈ K, ∀ x : Vec, ‖x‖ ≤ 2 → ∀ j, |rowValue m x j| ≤ B := by
  let domain := K ×ˢ closedBall (0 : Vec) 2
  have compact : IsCompact domain := hK.prod (isCompact_closedBall _ _)
  choose M bounds using fun j : Index => (compact.image (row_continuous j)).isBounded.exists_norm_le
  let B := 1 + ∑ j, max (M j) 0
  have positive : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun j _ => le_max_right _ _))
  refine ⟨B, positive, fun m hm x hx j => ?_⟩
  have in_domain : (m, x) ∈ domain := ⟨hm, by simpa only [mem_closedBall, dist_zero_right] using hx⟩
  have bound := bounds j (rowValue m x j) ⟨(m, x), in_domain, rfl⟩
  rw [Real.norm_eq_abs] at bound
  calc
    _ ≤ M j := bound
    _ ≤ max (M j) 0 := le_max_left _ _
    _ ≤ ∑ j, max (M j) 0 := Finset.single_le_sum (fun k _ => le_max_right (M k) 0) (Finset.mem_univ j)
    _ ≤ B := le_add_of_nonneg_left zero_le_one

end AnalysisFormalization.Analysis.ProjectiveNullCaps
