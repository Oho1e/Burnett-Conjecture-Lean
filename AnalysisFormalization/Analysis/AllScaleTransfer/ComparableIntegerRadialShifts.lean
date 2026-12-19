module

public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualIntegerRadialPartition
public import AnalysisFormalization.Analysis.AllScaleTransfer.ComparableThirdAnnulus
public import AnalysisFormalization.Analysis.AllScaleTransfer.LowRatioAnnularShifts

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A05

open Set Finset
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.Analysis.CapFourier AnalysisFormalization.Analysis.ProjectiveNullCaps
  AnalysisFormalization.Analysis.LowRatio
open scoped BigOperators

private theorem finite_shift_sum (u : E) (hu : u ≠ 0) (j : ℤ) (N : ℕ)
    (hOutside : ∀ s : ℤ, s ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) →
      integerRadialWindow (j+s) u = 0) :
    (∑ s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), integerRadialWindow (j+s) u) = 1 := by
  classical
  calc
    _ = ∑' s : ℤ, integerRadialWindow (j + s) u := (tsum_eq_sum hOutside).symm
    _ = ∑' i : ℤ, integerRadialWindow i u := (Equiv.addLeft j).tsum_eq (fun i => integerRadialWindow i u)
    _ = _ := (integerRadialWindow_hasSum u).tsum_eq.trans (ite_eq_right hu)

/-- The comparable band gives a fixed finite range of signed index
differences, on which each of the first and third partitions sums to one. -/
theorem exists_comparable_integerRadialWindow_finiteShifts {ϑ : ℝ → ℝ}
    (hCut : ∀ t : ℝ, 1 ≤ t → ϑ t = 0)
    (hFlat : ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → ϑ t = 1)
    (κ L U : ℝ) (hκ : 0 < κ) (hκsmall : κ < 1/16) (hL : 0 < L) (hU : 0 < U) :
    ∃ N : ℕ, ∀ (A : E ≃L[ℝ] E) (p q : E) (j : ℤ),
      integerRadialWindow j q ≠ 0 →
      let w := -(p+q)
      comparableSlotWeight ϑ κ (A p) (A q) (A w) ≠ 0 →
      (L*‖p‖ ≤ ‖A p‖ ∧ ‖A p‖ ≤ U*‖p‖) →
      (L*‖q‖ ≤ ‖A q‖ ∧ ‖A q‖ ≤ U*‖q‖) →
      (L*‖w‖ ≤ ‖A w‖ ∧ ‖A w‖ ≤ U*‖w‖) →
      let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
      (∀ i : ℤ, i-j ∉ I → integerRadialWindow i p = 0 ∧ integerRadialWindow i w = 0) ∧
      (∑ s ∈ I, integerRadialWindow (j+s) p) = 1 ∧
      (∑ s ∈ I, integerRadialWindow (j+s) w) = 1 := by
  let a := comparableRadialLower κ L U
  let b := comparableRadialUpper κ L U
  have a_pos : 0 < a := lt_min (by norm_num) (by positivity)
  have b_nonneg : 0 ≤ b := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)
  obtain ⟨N, shifts⟩ := exists_uniform_annular_shift_bound (a / 2) (2 * b) (1 / 2) 2
    (half_pos a_pos) (mul_nonneg zero_le_two b_nonneg) (by norm_num)
  refine ⟨N, ?_⟩
  intro A p q j active w comparable hpA hqA hwA I
  let r : ℝ := (2 : ℝ)^j
  have r_pos : 0 < r := by unfold r; positivity
  obtain ⟨qlo, qhi⟩ := radialAnnularCutoff_nonzero r_pos active
  have q_pos : 0 < ‖q‖ := (half_pos r_pos).trans qlo
  obtain ⟨p_band, _, w_band⟩ := comparable_normalized_triad_annulus hCut hFlat A hκ hκsmall hL hU
    r_pos ⟨qlo.le, qhi.le⟩ comparable hpA hqA hwA
  have outside (u : E) (hu : ‖u‖ ∈ Set.Icc (a*r) (b*r)) (i : ℤ) (hi : i - j ∉ I) :
      integerRadialWindow i u = 0 := by
    by_contra nonzero
    obtain ⟨ulo, uhi⟩ := radialAnnularCutoff_nonzero (by positivity : 0 < (2 : ℝ)^i) nonzero
    have ratioLower : a / 2 ≤ ‖u‖ / ‖q‖ := by
      apply (le_div_iff₀ q_pos).mpr
      calc
        _ ≤ (a / 2) * (2 * r) := mul_le_mul_of_nonneg_left qhi.le (half_pos a_pos).le
        _ = a * r := by ring
        _ ≤ _ := hu.1
    have ratioUpper : ‖u‖ / ‖q‖ ≤ 2 * b := by
      apply (div_le_iff₀ q_pos).mpr
      calc
        _ ≤ b * r := hu.2
        _ = (2 * b) * (r / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left qlo.le (mul_nonneg zero_le_two b_nonneg)
    have half_eq (k : ℤ) : (1 / 2 : ℝ) * (2 : ℝ)^k = (2 : ℝ)^k / 2 := by ring
    exact hi (Finset.mem_Icc.mpr (shifts i j ‖u‖ ‖q‖
      (by rw [half_eq]; exact ulo.le) uhi.le (by rw [half_eq]; exact qlo.le) qhi.le ratioLower ratioUpper))
  have sums (u : E) (hu : ‖u‖ ∈ Set.Icc (a*r) (b*r)) :
      (∑ s ∈ I, integerRadialWindow (j+s) u) = 1 := by
    have u_ne := norm_pos_iff.mp ((mul_pos a_pos r_pos).trans_le hu.1)
    exact finite_shift_sum u u_ne j N (fun s hs =>
      outside u hu (j + s) (by simpa only [add_sub_cancel_left] using hs))
  exact ⟨fun i hi => ⟨outside p p_band i hi, outside w w_band i hi⟩, sums p p_band, sums w w_band⟩

end AnalysisFormalization.A05
