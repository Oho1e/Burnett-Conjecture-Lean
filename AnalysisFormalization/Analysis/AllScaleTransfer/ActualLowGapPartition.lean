module

public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualIntegerRadialPartition

@[expose] public section

/-! # Reindexing the radial partition in the separated frequency region -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A05

open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.Analysis.CapFourier

theorem integerRadialWindow_gap_of_small_ratio (cutoff : ℕ) (i j : ℤ) (p q : E)
    (hp : integerRadialWindow i p ≠ 0) (hq : integerRadialWindow j q ≠ 0)
    (hsmall : ‖p‖ ≤ ((2 : ℝ)^(-(cutoff : ℤ)) / 4) * ‖q‖) :
    (cutoff : ℤ) ≤ j - i := by
  have low := (radialAnnularCutoff_nonzero (by positivity) hp).1
  have high := (radialAnnularCutoff_nonzero (by positivity) hq).2
  have step : (2 : ℝ)^i / 2 < (2 : ℝ)^(j - (cutoff : ℤ)) / 2 := by
    calc
      _ < ‖p‖ := low
      _ ≤ ((2 : ℝ)^(-(cutoff : ℤ)) / 4) * ‖q‖ := hsmall
      _ < ((2 : ℝ)^(-(cutoff : ℤ)) / 4) * (2 * (2 : ℝ)^j) :=
        mul_lt_mul_of_pos_left high (by positivity)
      _ = _ := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, div_eq_mul_inv]
        ring
  have power_lt : (2 : ℝ)^i < (2 : ℝ)^(j - (cutoff : ℤ)) := by linarith only [step]
  have index_lt := (zpow_lt_zpow_iff_right₀ (by norm_num : 1 < (2 : ℝ))).mp power_lt
  omega

theorem integerRadialWindow_hasSum_over_large_gaps (cutoff : ℕ) (p q : E)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hsmall : ‖p‖ ≤ ((2 : ℝ)^(-(cutoff : ℤ)) / 4) * ‖q‖) :
    HasSum (fun z : {s : ℕ // cutoff ≤ s} × ℤ =>
      integerRadialWindow (z.2 - (z.1.val : ℤ)) p * integerRadialWindow z.2 q) 1 := by
  obtain ⟨P, _, outside_p⟩ := exists_integerRadialWindow_support_card_le_three p
  obtain ⟨Q, _, outside_q⟩ := exists_integerRadialWindow_support_card_le_three q
  let F (ij : ℤ × ℤ) := integerRadialWindow ij.1 p * integerRadialWindow ij.2 q
  have finite : Summable F := by
    apply summable_of_ne_finset_zero (s := P ×ˢ Q)
    intro z hz
    by_cases inside_p : z.1 ∈ P
    · have out_q : z.2 ∉ Q := fun h => hz (Finset.mem_product.mpr ⟨inside_p, h⟩)
      simp only [F, outside_q z.2 out_q, mul_zero]
    · simp only [F, outside_p z.1 inside_p, zero_mul]
  have sum_all : HasSum F 1 := by
    simpa only [ite_eq_right hp, ite_eq_right hq, one_mul] using
      (integerRadialWindow_hasSum p).mul (integerRadialWindow_hasSum q) finite
  let e (z : {s : ℕ // cutoff ≤ s} × ℤ) : ℤ × ℤ := (z.2 - (z.1.val : ℤ), z.2)
  have injective : Function.Injective e := by
    intro x y eq
    have first : x.2 - (x.1.val : ℤ) = y.2 - (y.1.val : ℤ) := congrArg Prod.fst eq
    have second : x.2 = y.2 := congrArg (fun z : ℤ × ℤ => z.2) eq
    exact Prod.ext (Subtype.ext (by omega)) second
  have omitted (z : ℤ × ℤ) (hz : z ∉ Set.range e) : F z = 0 := by
    by_contra nonzero
    obtain ⟨low, high⟩ := mul_ne_zero_iff.mp nonzero
    have bound := integerRadialWindow_gap_of_small_ratio cutoff z.1 z.2 p q low high hsmall
    let s := (z.2 - z.1).toNat
    have signed : (s : ℤ) = z.2 - z.1 := Int.toNat_of_nonneg (by omega)
    have above : cutoff ≤ s := by omega
    exact hz ⟨(⟨s, above⟩, z.2), Prod.ext (by change z.2 - (s : ℤ) = z.1; omega) rfl⟩
  exact (injective.hasSum_iff omitted).mpr sum_all

end AnalysisFormalization.A05
