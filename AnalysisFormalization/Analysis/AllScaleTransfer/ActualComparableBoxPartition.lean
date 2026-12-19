module

public import AnalysisFormalization.Analysis.AllScaleTransfer.FixedShiftRadianBoxTransfer
public import AnalysisFormalization.Analysis.AllScaleTransfer.ComparableIntegerRadialShifts

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace AnalysisFormalization.A05

open Set Finset Metric
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.Analysis.CapFourier AnalysisFormalization.Analysis.ProjectiveNullCaps
open scoped ContDiff

theorem ActualComparableBoxPartitionAux.thirdProfile_hasCompactSupport (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    HasCompactSupport (fun z : E => (comparableThirdCutoff a b 1 z : ℂ)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (2 * b)) ?_
  intro z hz
  have active : comparableThirdCutoff a b 1 z ≠ 0 := by
    intro h
    exact hz (by simp only [h, Complex.ofReal_zero])
  have closedBand := (comparableThirdCutoff_smooth_support ha hab zero_lt_one).2 (subset_tsupport _ active)
  simpa only [mem_closedBall, dist_zero_right, mul_one] using closedBand.2

open ActualComparableBoxPartitionAux

/-- The third-slot cutoff at unit scale, as a Schwartz profile. -/
def comparableThirdSchwartzProfile (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : SchwartzMap E ℂ :=
  (thirdProfile_hasCompactSupport a b ha hab).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp
      (comparableThirdCutoff_smooth_support ha hab (by norm_num : (0 : ℝ) < 1)).1)

theorem comparableThirdSchwartzProfile_scaled (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (r : ℝ) (w : E) :
    comparableThirdSchwartzProfile a b ha hab (r⁻¹ • w) = (comparableThirdCutoff a b r w : ℂ) := by
  change (comparableThirdCutoff a b 1 (r⁻¹ • w) : ℂ) = _
  have scaled (c : ℝ) : radialLowCutoff c (r⁻¹ • w) = radialLowCutoff (c * r) w := by
    simp only [radialLowCutoff, smul_smul, mul_inv_rev, mul_comm c⁻¹ r⁻¹]
  simp only [comparableThirdCutoff, mul_one]
  rw [scaled b, scaled (a / 2), show a / 2 * r = a * r / 2 by ring]

theorem ActualComparableBoxPartitionAux.comparableLower_pos (κ L U : ℝ) (hκ : 0 < κ) (hL : 0 < L) (hU : 0 < U) :
    0 < comparableRadialLower κ L U := lt_min (by norm_num) (by positivity)

theorem ActualComparableBoxPartitionAux.comparableLower_le_upper (κ L U : ℝ) :
    comparableRadialLower κ L U ≤ comparableRadialUpper κ L U :=
  (min_le_left _ _).trans ((show (1 / 2 : ℝ) ≤ 2 by norm_num).trans (le_max_left _ _))

def comparableRadialThirdProfile (κ L U : ℝ) (hκ : 0 < κ) (hL : 0 < L) (hU : 0 < U) :
    SchwartzMap E ℂ :=
  comparableThirdSchwartzProfile (comparableRadialLower κ L U) (comparableRadialUpper κ L U)
    (comparableLower_pos κ L U hκ hL hU) (comparableLower_le_upper κ L U)

/-- On a comparable triad, the bounded shift range and the integer
reference partition reconstruct the constant one with the actual third window. -/
theorem exists_comparable_fixedShift_box_partition {ϑ : ℝ → ℝ}
    (hCut : ∀ t : ℝ, 1 ≤ t → ϑ t = 0)
    (hFlat : ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → ϑ t = 1)
    (κ L U : ℝ) (hκ : 0 < κ) (hκsmall : κ < 1/16) (hL : 0 < L) (hU : 0 < U) :
    ∃ N : ℕ, ∀ (A : E ≃L[ℝ] E) (p q : E), q ≠ 0 →
      let w := -(p+q)
      comparableSlotWeight ϑ κ (A p) (A q) (A w) ≠ 0 →
      (L*‖p‖ ≤ ‖A p‖ ∧ ‖A p‖ ≤ U*‖p‖) →
      (L*‖q‖ ≤ ‖A q‖ ∧ ‖A q‖ ≤ U*‖q‖) →
      (L*‖w‖ ≤ ‖A w‖ ∧ ‖A w‖ ≤ U*‖w‖) →
      let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
      let d := comparableRadialThirdProfile κ L U hκ hL hU
      (∑ k ∈ I, ∑' j : ℤ, radianFixedShiftBoxBlock d (fun _ => 1) k j (p,q)) = 1 := by
  obtain ⟨N, shifts⟩ := exists_comparable_integerRadialWindow_finiteShifts hCut hFlat
    κ L U hκ hκsmall hL hU
  refine ⟨N, ?_⟩
  intro A p q hq w comparable hpA hqA hwA I d
  let block (k j : ℤ) := radianFixedShiftBoxBlock d (fun _ => 1) k j (p, q)
  have factor (k j : ℤ) : block k j =
      (integerRadialWindow (j+k) p : ℂ) * (integerRadialWindow j q : ℂ) *
        d ((2 : ℝ)^(-j) • w) := by
    simp only [block, radianFixedShiftBoxBlock, w, one_mul]
  obtain ⟨Q, _, outside⟩ := exists_integerRadialWindow_support_card_le_three q
  have truncate (k : ℤ) : (∑' j : ℤ, block k j) = ∑ j ∈ Q, block k j :=
    tsum_eq_sum (fun j hj => by simp only [factor, outside j hj, Complex.ofReal_zero, mul_zero, zero_mul])
  have reference_sum (j : ℤ) : (∑ k ∈ I, block k j) = (integerRadialWindow j q : ℂ) := by
    by_cases q_zero : integerRadialWindow j q = 0
    · simp only [factor, q_zero, Complex.ofReal_zero, mul_zero, zero_mul, Finset.sum_const_zero]
    have r_pos : 0 < (2 : ℝ)^j := by positivity
    obtain ⟨qlo, qhi⟩ := radialAnnularCutoff_nonzero r_pos q_zero
    have band := comparable_normalized_triad_annulus hCut hFlat A hκ hκsmall hL hU r_pos
      ⟨qlo.le, qhi.le⟩ comparable hpA hqA hwA
    have a_pos := comparableLower_pos κ L U hκ hL hU
    have b_pos := a_pos.trans_le (comparableLower_le_upper κ L U)
    have third : d ((2 : ℝ)^(-j) • w) = 1 := by
      dsimp only [d, comparableRadialThirdProfile]
      rw [zpow_neg, comparableThirdSchwartzProfile_scaled, comparableThirdCutoff_eq_one a_pos b_pos r_pos band.2.2,
        Complex.ofReal_one]
    have first_sum : (∑ k ∈ I, integerRadialWindow (j+k) p) = 1 :=
      (shifts A p q j q_zero comparable hpA hqA hwA).2.1
    simp only [factor, third, mul_one, ← Finset.sum_mul, ← Complex.ofReal_sum, first_sum,
      Complex.ofReal_one, one_mul]
  have high_sum := (integerRadialWindow_hasSum q).tsum_eq
  rw [ite_eq_right hq, tsum_eq_sum outside] at high_sum
  change (∑ k ∈ I, ∑' j, block k j) = 1
  calc
    _ = ∑ k ∈ I, ∑ j ∈ Q, block k j := sum_congr rfl (fun k _ => truncate k)
    _ = ∑ j ∈ Q, ∑ k ∈ I, block k j := sum_comm
    _ = ∑ j ∈ Q, (integerRadialWindow j q : ℂ) := sum_congr rfl (fun j _ => reference_sum j)
    _ = _ := by rw [← Complex.ofReal_sum, high_sum, Complex.ofReal_one]

end AnalysisFormalization.A05
