module

public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualGapBoxSeries
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-! # Smooth cutoffs and bounded jets on compact frequency blocks -/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

namespace AnalysisFormalization.A05.BoxFourier

open Set Metric
open scoped ContDiff

abbrev FrequencyPair := Frequency × Frequency

/-- View the Fourier box as its two frequency blocks. -/
abbrev boxToPair : BoxSpace ≃L[ℝ] FrequencyPair := EuclideanSpace.sumEquivProd

theorem boxToPair_apply (z : BoxSpace) : boxToPair z = (firstInput z, secondInput z) := rfl

@[simp] theorem boxToPair_joined (ζ υ : Frequency) : boxToPair (joinedInputs ζ υ) = (ζ, υ) := by
  rw [boxToPair_apply, firstInput_joined, secondInput_joined]

/-- A smooth plateau equal to one on the compact block, with compact support
contained in the prescribed open frequency set. -/
theorem exists_fixed_annular_cutoff {K V : Set FrequencyPair}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ β : FrequencyPair → ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
      tsupport β ⊆ V ∧ ∀ z ∈ K, β z = 1 := by
  obtain ⟨e, he, spare⟩ := hK.exists_cthickening_subset_open hV hKV
  obtain ⟨d, hd, compact_thickening⟩ := hK.exists_isCompact_cthickening
  let radius := min e d
  have radius_pos : 0 < radius := lt_min he hd
  obtain ⟨f, support_f, smooth_f, range_f⟩ :=
    (isOpen_thickening (δ := radius) (E := K)).exists_contDiff_support_eq (n := ⊤)
  obtain ⟨g, support_g, smooth_g, range_g⟩ :=
    hK.isClosed.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have nonzero_inside (z : FrequencyPair) (hz : z ∈ K) : f z ≠ 0 :=
    Function.mem_support.mp (support_f ▸ self_subset_thickening radius_pos K hz)
  have positive_sum (z : FrequencyPair) : 0 < f z + g z := by
    have f_nonneg := (range_f (mem_range_self z)).1
    have g_nonneg := (range_g (mem_range_self z)).1
    by_cases hz : z ∈ K
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne f_nonneg (nonzero_inside z hz).symm) g_nonneg
    · have g_ne : g z ≠ 0 := Function.mem_support.mp (support_g ▸ hz)
      exact add_pos_of_nonneg_of_pos f_nonneg (lt_of_le_of_ne g_nonneg g_ne.symm)
  let β (z : FrequencyPair) := f z / (f z + g z)
  have β_support : Function.support β = Function.support f := by
    ext z
    change β z ≠ 0 ↔ f z ≠ 0
    exact ⟨fun nz fz => nz (by simp [β, fz]), fun nz => div_ne_zero nz (positive_sum z).ne'⟩
  have β_in_thickening : tsupport β ⊆ cthickening radius K := by
    rw [tsupport, β_support, support_f]
    exact closure_thickening_subset_cthickening radius K
  refine ⟨β, smooth_f.div (smooth_f.add smooth_g) (fun z => (positive_sum z).ne'), ?_, ?_, ?_⟩
  · exact compact_thickening.of_isClosed_subset isClosed_closure
      (β_in_thickening.trans (cthickening_mono (min_le_right e d) K))
  · exact β_in_thickening.trans ((cthickening_mono (min_le_left e d) K).trans spare)
  · intro z hz
    have g_zero : g z = 0 := Function.notMem_support.mp (support_g ▸ not_not.mpr hz)
    simp [β, g_zero, nonzero_inside z hz]

/-- A common nonnegative norm bound for all derivatives through order `N`
on a compact subset of the open domain. -/
theorem exists_compact_contDiffOn_jet_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {K V : Set E}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) (hSmooth : ContDiffOn ℝ ∞ f V)
    (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≤ N, ∀ z ∈ K, ‖iteratedFDeriv ℝ n f z‖ ≤ C := by
  have bounded (i : Fin (N + 1)) :
      ∃ B : ℝ, ∀ z ∈ K, ‖iteratedFDeriv ℝ i.val f z‖ ≤ B := by
    have finite_le : (i.val : WithTop ℕ∞) ≤ ∞ := by
      exact_mod_cast (show (i.val : ℕ∞) ≤ ⊤ from le_top)
    have continuous_jet := hSmooth.continuousOn_iteratedFDerivWithin finite_le hV.uniqueDiffOn
    obtain ⟨B, hB⟩ := hK.bddAbove_image (continuous_jet.mono hKV).norm
    refine ⟨B, fun z hz => ?_⟩
    rw [← iteratedFDerivWithin_of_isOpen i.val hV (hKV hz)]
    exact hB (mem_image_of_mem _ hz)
  choose B hB using bounded
  let nonnegative_bound (i : Fin (N + 1)) := max (B i) 0
  have nonnegative (i : Fin (N + 1)) : 0 ≤ nonnegative_bound i := le_max_right _ _
  refine ⟨∑ i : Fin (N + 1), nonnegative_bound i, Finset.sum_nonneg (fun i _ => nonnegative i), ?_⟩
  intro n hn z hz
  let i : Fin (N + 1) := ⟨n, Nat.lt_succ_iff.mpr hn⟩
  calc
    _ ≤ B i := hB i z hz
    _ ≤ nonnegative_bound i := le_max_left _ _
    _ ≤ ∑ j, nonnegative_bound j :=
      Finset.single_le_sum (fun j _ => nonnegative j) (Finset.mem_univ i)

end AnalysisFormalization.A05.BoxFourier
