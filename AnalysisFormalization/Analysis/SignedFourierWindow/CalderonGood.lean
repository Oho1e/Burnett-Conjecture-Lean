module

public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonBlock

@[expose] public section

/-! # The good part obtained by replacing each block by its average -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Set Function Filter
open scoped ENNReal

def goodPart {ι : Type*} (f : Space → ℂ) (Q : ι → Set Space) (x : Space) : ℂ := by
  classical
  exact if hx : ∃ i, x ∈ Q i then ⨍ y in Q (Classical.choose hx), f y else f x

private theorem good_on {ι : Type*} (f : Space → ℂ) (Q : ι → Set Space)
    (hd : Pairwise (Disjoint on Q)) (i : ι) {x : Space} (hx : x ∈ Q i) :
    goodPart f Q x = ⨍ y in Q i, f y := by
  classical
  have hit : ∃ j, x ∈ Q j := ⟨i,hx⟩
  have same : Classical.choose hit = i := by
    by_contra distinct
    exact disjoint_left.mp (hd distinct) (Classical.choose_spec hit) hx
  rw [goodPart, dite_eq_left hit, same]

private theorem good_out {ι : Type*} (f : Space → ℂ) (Q : ι → Set Space) {x : Space} (hx : x ∉ ⋃ i, Q i) :
    goodPart f Q x = f x := by
  classical
  exact dite_eq_right (fun h => hx (mem_iUnion.mpr h))

theorem goodPart_measurable {ι : Type*} [Countable ι] (f : Space → ℂ) (hf : Measurable f)
    (Q : ι → Set Space) (hm : ∀ i, MeasurableSet (Q i)) (hd : Pairwise (Disjoint on Q)) :
    Measurable (goodPart f Q) := by
  classical
  intro S hS
  let U := ⋃ i, Q i
  have preimage_eq : (goodPart f Q) ⁻¹' S =
      (Uᶜ ∩ f ⁻¹' S) ∪ ⋃ i, ⋃ (_ : (⨍ y in Q i, f y) ∈ S), Q i := by
    ext x
    constructor
    · intro hx
      by_cases hxU : x ∈ U
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
        rw [mem_preimage, good_on f Q hd i hi] at hx
        exact Or.inr (mem_iUnion₂.mpr ⟨i, hx, hi⟩)
      · rw [mem_preimage, good_out f Q hxU] at hx
        exact Or.inl ⟨hxU, hx⟩
    · rintro (⟨hxU, hx⟩|hx)
      · rwa [mem_preimage, good_out f Q hxU]
      · obtain ⟨i, mean_mem, hi⟩ := mem_iUnion₂.mp hx
        rwa [mem_preimage, good_on f Q hd i hi]
  rw [preimage_eq]
  exact ((MeasurableSet.iUnion hm).compl.inter (hf hS)).union
    (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hm i)

theorem good_add_bad {ι : Type*} (f : Space → ℂ) (Q : ι → Set Space)
    (hd : Pairwise (Disjoint on Q)) (x : Space) :
    goodPart f Q x + ∑' i, badBlock f (Q i) x = f x := by
  classical
  by_cases covered : x ∈ ⋃ i, Q i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp covered
    have zero_except (j : ι) (hj : j ≠ i) : badBlock f (Q j) x = 0 :=
      indicator_of_notMem (fun h => disjoint_left.mp (hd hj) h hi) _
    rw [tsum_eq_single i zero_except, good_on f Q hd i hi, badBlock, indicator_of_mem hi]
    abel
  · have zero (i : ι) : badBlock f (Q i) x = 0 :=
      indicator_of_notMem (fun h => covered (mem_iUnion.mpr ⟨i,h⟩)) _
    simp only [good_out f Q covered, zero, tsum_zero, add_zero]

theorem good_ae_bound {ι : Type*} (f : Space → ℂ) (hf : Integrable f) (Q : ι → Set Space)
    (hd : Pairwise (Disjoint on Q)) (a : ℝ≥0∞)
    (cover : {x | a < centeredMax (fun y => ‖f y‖ₑ) x} ⊆ ⋃ i,Q i)
    (mean : ∀ i, ‖⨍ y in Q i,f y‖ₑ ≤ a*256) : ∀ᵐ x ∂volume, ‖goodPart f Q x‖ₑ ≤ a*256 := by
  filter_upwards [ae_enorm_le_centeredMax f hf] with x hx
  by_cases covered : x ∈ ⋃ i, Q i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp covered
    rw [good_on f Q hd i hi]
    exact mean i
  · have below : centeredMax (fun y => ‖f y‖ₑ) x ≤ a := le_of_not_gt (fun h => covered (cover h))
    have enlarge : a ≤ a*256 := by
      simpa only [mul_one] using mul_le_mul_right (by norm_num : (1:ℝ≥0∞) ≤ 256) a
    rw [good_out f Q covered]
    exact hx.trans (below.trans enlarge)

end AnalysisFormalization.Analysis.SignedFourierWindow
