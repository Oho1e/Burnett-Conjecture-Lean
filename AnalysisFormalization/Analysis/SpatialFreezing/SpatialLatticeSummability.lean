module

public import AnalysisFormalization.Analysis.SpatialFreezing.FixedCubeFourier
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

/-! # Summable spatial Fourier weights and uniform truncation bounds -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A03

open AnalysisFormalization.Geometry.ConnectionDifference AnalysisFormalization.RicciSymbol
open scoped BigOperators

def spatialLatticeWeight (k : Index → ℤ) : ℝ := 1 + ‖spatialLatticeVector k‖

private def coordinateWeight (j : ℤ) : ℝ := (1 + |(j : ℝ)|) ^ (-3 / 2 : ℝ)

private theorem coordinateWeight_nonneg (j : ℤ) : 0 ≤ coordinateWeight j := by
  unfold coordinateWeight
  positivity

private theorem summable_coordinateWeight : Summable coordinateWeight := by
  have pseries : Summable (fun j : ℕ => (j : ℝ) ^ (-3 / 2 : ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  have shifted : Summable (fun j : ℕ => (1 + (j : ℝ)) ^ (-3 / 2 : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)] using (summable_nat_add_iff 1).2 pseries
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa only [coordinateWeight, Int.cast_natCast, Nat.abs_cast] using shifted
  · simpa only [coordinateWeight, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] using shifted

private theorem summable_product (m : ℕ) : Summable (fun k : Fin m → ℤ => ∏ j : Fin m, coordinateWeight (k j)) := by
  induction m with
  | zero => exact (hasSum_fintype _).summable
  | succ m ih =>
    let cons := Fin.consEquiv (fun _ : Fin (m + 1) => ℤ)
    apply cons.summable_iff.mp
    have product := summable_coordinateWeight.mul_of_nonneg ih coordinateWeight_nonneg
      (fun _ => Finset.prod_nonneg (fun _ _ => coordinateWeight_nonneg _))
    refine product.congr fun p => ?_
    simp only [Function.comp_apply, Fin.prod_univ_succ, cons, Fin.consEquiv,
      Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]

private theorem inverse_sixth_le_product (k : Index → ℤ) :
    (spatialLatticeWeight k ^ 6)⁻¹ ≤ ∏ j : Index, coordinateWeight (k j) := by
  let w := spatialLatticeWeight k
  have positive : 0 < w := by dsimp only [w, spatialLatticeWeight]; positivity
  have coordinate_le (j : Index) : 1 + |(k j : ℝ)| ≤ w := by
    have component : |(k j : ℝ)| ≤ ‖spatialLatticeVector k‖ := by
      simpa only [spatialLatticeVector, Real.norm_eq_abs] using PiLp.norm_apply_le (spatialLatticeVector k) j
    change 1 + |(k j : ℝ)| ≤ 1 + ‖spatialLatticeVector k‖
    linarith only [component]
  have as_product : (w ^ 6)⁻¹ = ∏ _ : Index, w ^ (-3 / 2 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ]
    change (w ^ 6)⁻¹ = (w ^ (-3 / 2 : ℝ)) ^ (4 : ℕ)
    rw [← Real.rpow_natCast (w ^ (-3 / 2 : ℝ)), ← Real.rpow_mul positive.le,
      show (-3 / 2 : ℝ) * ((4 : ℕ) : ℝ) = -(6 : ℝ) by norm_num, Real.rpow_neg positive.le]
    norm_num
  change (w ^ 6)⁻¹ ≤ _
  rw [as_product]
  exact Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg positive.le _)
    (fun j _ => Real.rpow_le_rpow_of_nonpos (by positivity) (coordinate_le j) (by norm_num))

private theorem summable_inverse_sixth : Summable (fun k : Index → ℤ => (spatialLatticeWeight k ^ 6)⁻¹) :=
  Summable.of_nonneg_of_le (fun _ => by unfold spatialLatticeWeight; positivity)
    inverse_sixth_le_product (summable_product 4)

theorem summable_spatial_lattice_weighted_decay (L r : ℕ) (hL : 7 < L) (hr : r ≤ 2) :
    Summable (fun k : Index → ℤ => spatialLatticeWeight k ^ r / spatialLatticeWeight k ^ L) := by
  refine Summable.of_nonneg_of_le (fun _ => by unfold spatialLatticeWeight; positivity) ?_ summable_inverse_sixth
  intro k
  let w := spatialLatticeWeight k
  have ge_one : 1 ≤ w := le_add_of_nonneg_right (norm_nonneg _)
  have positive : 0 < w := zero_lt_one.trans_le ge_one
  have factor : w ^ L = w ^ r * w ^ (L - r) := by rw [← pow_add, Nat.add_sub_of_le (by omega : r ≤ L)]
  change w ^ r / w ^ L ≤ (w ^ 6)⁻¹
  rw [factor, div_mul_eq_div_div, div_self (pow_ne_zero _ positive.ne'), one_div]
  exact inv_anti₀ (pow_pos positive _) (pow_le_pow_right₀ ge_one (by omega))

theorem exists_spatial_lattice_weighted_truncation_bound (L : ℕ) (hL : 7 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ), r ≤ 2 → ∀ modes : Finset (Index → ℤ),
      ∑ k ∈ modes, spatialLatticeWeight k ^ r / spatialLatticeWeight k ^ L ≤ C := by
  let weight (r : ℕ) (k : Index → ℤ) := spatialLatticeWeight k ^ r / spatialLatticeWeight k ^ L
  have nonnegative (r : ℕ) (k : Index → ℤ) : 0 ≤ weight r k := by
    dsimp only [weight, spatialLatticeWeight]
    positivity
  refine ⟨∑ r ∈ Finset.range 3, ∑' k, weight r k, Finset.sum_nonneg (fun r _ => tsum_nonneg (nonnegative r)), ?_⟩
  intro r hr modes
  calc
    _ ≤ ∑' k, weight r k :=
      (summable_spatial_lattice_weighted_decay L r hL hr).sum_le_tsum modes (fun k _ => nonnegative r k)
    _ ≤ _ := Finset.single_le_sum (fun s _ => tsum_nonneg (nonnegative s)) (Finset.mem_range.mpr (by omega))

end AnalysisFormalization.A03
