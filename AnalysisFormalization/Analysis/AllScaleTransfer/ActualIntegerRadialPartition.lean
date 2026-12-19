module

public import AnalysisFormalization.Analysis.AllScaleTransfer.LowEndpointWindows

@[expose] public section

/-! # Integer radial windows, finite overlap, and pointwise partition identities -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A05

open Filter Finset
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.Analysis.CapFourier
open scoped BigOperators

def integerRadialWindow (j : ℤ) (ξ : E) : ℝ :=
  radialAnnularCutoff ((2 : ℝ)^j) ξ

theorem endpointHighProfile_eq_integerRadialWindow (j : ℤ) (ξ : E) :
    endpointHighProfile ((2 : ℝ)^(-j) • ξ) = (integerRadialWindow j ξ : ℂ) := by
  rw [endpointHighProfile_properties.1, mikhlinWindow]
  unfold integerRadialWindow radialAnnularCutoff radialLowCutoff
  have ball_eq : mikhlinBall = radialBallBump := rfl
  rw [ball_eq, zpow_neg, smul_smul, inv_div, div_eq_mul_inv]

@[simp] theorem integerRadialWindow_zero (j : ℤ) : integerRadialWindow j (0 : E) = 0 := by
  simp [integerRadialWindow, radialAnnularCutoff, radialLowCutoff]

theorem exists_integer_radial_annulus_indices (r : ℝ) :
    ∃ J : Finset ℤ, J.card ≤ 3 ∧
      ∀ j : ℤ, 1 / 2 < (2 : ℝ)^(-j) * r → (2 : ℝ)^(-j) * r < 2 → j ∈ J := by
  by_cases h : ∃ j : ℤ, 1 / 2 < (2 : ℝ)^(-j) * r ∧ (2 : ℝ)^(-j) * r < 2
  · obtain ⟨k, hk⟩ := h
    have nonneg : 0 ≤ r := by
      by_contra! negative
      have nonpos := mul_nonpos_of_nonneg_of_nonpos
        (zpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (-k)) negative.le
      linarith only [nonpos, hk.1]
    have gap (i j : ℤ) (upper : (2 : ℝ)^(-i) * r < 2)
        (lower : 1 / 2 < (2 : ℝ)^(-j) * r) : j ≤ i + 1 := by
      by_contra! separated
      have exponent_le : -j + 2 ≤ -i := by omega
      have power_le : (4 : ℝ) * 2^(-j) ≤ 2^(-i) := by
        calc
          _ = (2 : ℝ)^(-j) * 2^(2 : ℤ) := by norm_num [mul_comm]
          _ = (2 : ℝ)^(-j + 2) := (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) _ _).symm
          _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) exponent_le
      have scaled := mul_le_mul_of_nonneg_right power_le nonneg
      nlinarith only [scaled, upper, lower]
    refine ⟨Finset.Icc (k - 1) (k + 1), ?_, fun j lower upper => ?_⟩
    · rw [Int.card_Icc]
      omega
    · have reverse := gap j k upper hk.1
      exact Finset.mem_Icc.mpr ⟨by omega, gap k j hk.2 lower⟩
  · exact ⟨∅, by simp, fun j lower upper => (h ⟨j, lower, upper⟩).elim⟩

theorem exists_integerRadialWindow_support_card_le_three (ξ : E) :
    ∃ J : Finset ℤ, J.card ≤ 3 ∧
      ∀ j : ℤ, j ∉ J → integerRadialWindow j ξ = 0 := by
  obtain ⟨J, count, inside⟩ := exists_integer_radial_annulus_indices ‖ξ‖
  refine ⟨J, count, fun j outside => ?_⟩
  by_contra nonzero
  have positive : 0 < (2 : ℝ)^j := by positivity
  have annulus := radialAnnularCutoff_nonzero positive nonzero
  apply outside
  apply inside j <;> rw [zpow_neg, inv_mul_eq_div]
  · exact (lt_div_iff₀ positive).mpr (by linarith only [annulus.1])
  · exact (div_lt_iff₀ positive).mpr annulus.2

theorem integerRadialWindow_block_sum (j : ℤ) (length : ℕ) (ξ : E) :
    (∑ i ∈ Finset.Icc (j + 1 - (length : ℤ)) j, integerRadialWindow i ξ) =
      radialLowCutoff ((2 : ℝ)^j) ξ - radialLowCutoff ((2 : ℝ)^(j - (length : ℤ))) ξ := by
  have profile (y : E) : endpointHighProfile y = ((mikhlinWindow y * (1 : ℝ) : ℝ) : ℂ) := by
    simpa only [mul_one] using endpointHighProfile_properties.1 y
  have ball_eq : mikhlinBall = radialBallBump := rfl
  have two_nonzero : (2 : ℝ) ≠ 0 := by norm_num
  have scaled (k : ℕ) : (2 : ℝ)^k * (2 : ℝ)^(-j) = (2 : ℝ)^(-(j - (k : ℤ))) := by
    rw [neg_sub, zpow_sub₀ two_nonzero, zpow_natCast, zpow_neg, div_eq_mul_inv]
  have telescope := mikhlin_telescope (fun _ => (1 : ℝ)) (fun _ _ _ => rfl)
    endpointHighProfile profile ((2 : ℝ)^(-j)) (by positivity) ξ length
  simp only [scaled, endpointHighProfile_eq_integerRadialWindow, Complex.ofReal_one, mul_one] at telescope
  have reindex :
      (∑ k ∈ Finset.range length, (integerRadialWindow (j - (k : ℤ)) ξ : ℂ)) =
        ∑ i ∈ Finset.Icc (j + 1 - (length : ℤ)) j, (integerRadialWindow i ξ : ℂ) := by
    refine Finset.sum_bij (fun k _ => j - (k : ℤ)) ?_ ?_ ?_ ?_
    · intro k hk
      have k_lt := Finset.mem_range.mp hk
      change j - (k : ℤ) ∈ Finset.Icc (j + 1 - (length : ℤ)) j
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k _ l _ equal
      change j - (k : ℤ) = j - (l : ℤ) at equal
      omega
    · intro i hi
      obtain ⟨lower, upper⟩ := Finset.mem_Icc.mp hi
      refine ⟨(j - i).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      omega
    · intro _ _
      rfl
  rw [reindex, ← Complex.ofReal_sum, ball_eq] at telescope
  apply Complex.ofReal_injective
  simpa only [radialLowCutoff, zpow_neg] using telescope

theorem integerRadialWindow_symmetric_sum (N : ℕ) (ξ : E) :
    (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), integerRadialWindow j ξ) =
      radialLowCutoff ((2 : ℝ)^N) ξ - radialLowCutoff (((2 : ℝ)^(N + 1))⁻¹) ξ := by
  have lower : (N : ℤ) + 1 - ((N + N + 1 : ℕ) : ℤ) = -(N : ℤ) := by omega
  have last : (N : ℤ) - ((N + N + 1 : ℕ) : ℤ) = -((N + 1 : ℕ) : ℤ) := by omega
  simpa only [lower, last, zpow_neg, zpow_natCast] using
    integerRadialWindow_block_sum (N : ℤ) (N + N + 1) ξ

private theorem eventually_radial_size (ξ : E) (hξ : ξ ≠ 0) :
    ∀ᶠ N : ℕ in atTop, ‖ξ‖ ≤ (2 : ℝ)^N ∧ ((2 : ℝ)^N)⁻¹ ≤ ‖ξ‖ := by
  have positive_norm := norm_pos_iff.mpr hξ
  have growing := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
    (eventually_ge_atTop (max ‖ξ‖ (1 / ‖ξ‖)))
  filter_upwards [growing] with N bound
  refine ⟨(le_max_left _ _).trans bound, ?_⟩
  rw [← one_div]
  apply (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)).mpr
  have small := (div_le_iff₀ positive_norm).mp ((le_max_right _ _).trans bound)
  simpa only [mul_comm] using small

private theorem integerRadialWindow_nonzero_mem_symmetric (ξ : E) {N : ℕ}
    (hLarge : ‖ξ‖ ≤ (2 : ℝ)^N) (hSmall : ((2 : ℝ)^N)⁻¹ ≤ ‖ξ‖) {j : ℤ}
    (h : integerRadialWindow j ξ ≠ 0) : j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  have one_le_two : (1 : ℝ) ≤ 2 := by norm_num
  have two_nonzero : (2 : ℝ) ≠ 0 := by norm_num
  have annulus := radialAnnularCutoff_nonzero (by positivity) h
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · by_contra! below
    have exponent_le : j + 1 ≤ -(N : ℤ) := by omega
    have power_le := zpow_le_zpow_right₀ one_le_two exponent_le
    have bound : 2 * (2 : ℝ)^j ≤ ((2 : ℝ)^N)⁻¹ := by
      simpa only [zpow_add₀ two_nonzero, zpow_one, zpow_neg, zpow_natCast, mul_comm] using power_le
    exact (not_lt_of_ge (bound.trans hSmall)) annulus.2
  · by_contra! above
    have exponent_le : (N : ℤ) ≤ j - 1 := by omega
    have power_le := zpow_le_zpow_right₀ one_le_two exponent_le
    have bound : (2 : ℝ)^N ≤ (2 : ℝ)^j / 2 := by
      simpa only [zpow_sub₀ two_nonzero, zpow_one, zpow_natCast] using power_le
    exact (not_lt_of_ge (hLarge.trans bound)) annulus.1

theorem integerRadialWindow_eventually_symmetric (ξ : E) :
    ∀ᶠ N : ℕ in atTop,
      (∀ j : ℤ, j ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) → integerRadialWindow j ξ = 0) ∧
      (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), integerRadialWindow j ξ) = if ξ = 0 then 0 else 1 := by
  classical
  by_cases hξ : ξ = 0
  · subst ξ
    exact Eventually.of_forall (fun _ => by simp)
  filter_upwards [eventually_radial_size ξ hξ] with N sizes
  refine ⟨fun j outside => ?_, ?_⟩
  · by_contra nonzero
    exact outside (integerRadialWindow_nonzero_mem_symmetric ξ sizes.1 sizes.2 nonzero)
  · have boundary : 2 * ((2 : ℝ)^(N + 1))⁻¹ = ((2 : ℝ)^N)⁻¹ := by
      rw [pow_succ, mul_inv_rev, ← mul_assoc]
      norm_num
    rw [integerRadialWindow_symmetric_sum, ite_eq_right hξ,
      radialLowCutoff_eq_one (by positivity) sizes.1,
      radialLowCutoff_eq_zero (by positivity) (boundary.trans_le sizes.2), sub_zero]

theorem integerRadialWindow_hasSum (ξ : E) :
    HasSum (fun j : ℤ => integerRadialWindow j ξ) (if ξ = 0 then 0 else 1) := by
  classical
  obtain ⟨N, outside, total⟩ := (integerRadialWindow_eventually_symmetric ξ).exists
  rw [← total]
  exact hasSum_sum_of_ne_finset_zero outside

theorem integerRadialWindow_lowPass_hasSum (j : ℤ) (ξ : E) (hξ : ξ ≠ 0) :
    HasSum (fun i : ℤ => if i ≤ j then integerRadialWindow i ξ else 0)
      (radialLowCutoff ((2 : ℝ)^j) ξ) := by
  obtain ⟨N, large, small⟩ := (eventually_radial_size ξ hξ).exists
  let length : ℕ := (j + (N : ℤ) + 1).toNat
  let I := Finset.Icc (j + 1 - (length : ℤ)) j
  let W := fun i : ℤ => if i ≤ j then integerRadialWindow i ξ else 0
  have lower : j + 1 - (length : ℤ) ≤ -(N : ℤ) := by dsimp only [length]; omega
  have outside (i : ℤ) (hi : i ∉ I) : W i = 0 := by
    by_cases below : i ≤ j
    · simp only [W, ite_eq_left below]
      by_contra nonzero
      have inside := Finset.mem_Icc.mp (integerRadialWindow_nonzero_mem_symmetric ξ large small nonzero)
      exact hi (Finset.mem_Icc.mpr ⟨lower.trans inside.1, below⟩)
    · exact ite_eq_right below
  have finite_sum : HasSum W (∑ i ∈ I, W i) := hasSum_sum_of_ne_finset_zero outside
  have unmask : (∑ i ∈ I, W i) = ∑ i ∈ I, integerRadialWindow i ξ :=
    Finset.sum_congr rfl (fun _ hi => ite_eq_left (Finset.mem_Icc.mp hi).2)
  have power_le := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (show j - (length : ℤ) + 1 ≤ -(N : ℤ) by omega)
  have cutoff : 2 * (2 : ℝ)^(j - (length : ℤ)) ≤ ‖ξ‖ := by
    have scaled : 2 * (2 : ℝ)^(j - (length : ℤ)) ≤ ((2 : ℝ)^N)⁻¹ := by
      simpa only [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_neg,
        zpow_natCast, mul_comm] using power_le
    exact scaled.trans small
  rw [unmask, integerRadialWindow_block_sum, radialLowCutoff_eq_zero (by positivity) cutoff, sub_zero]
    at finite_sum
  exact finite_sum

theorem integerRadialWindow_product_eventually_symmetric (p q : E) :
    ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), integerRadialWindow i p * integerRadialWindow j q) =
        if p = 0 ∨ q = 0 then 0 else 1 := by
  classical
  filter_upwards [integerRadialWindow_eventually_symmetric p,
    integerRadialWindow_eventually_symmetric q] with N hp hq
  simp only [← Finset.mul_sum, ← Finset.sum_mul, hp.2, hq.2]
  by_cases hp0 : p = 0 <;> by_cases hq0 : q = 0 <;> simp [hp0, hq0]

end AnalysisFormalization.A05
