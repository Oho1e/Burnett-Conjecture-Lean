module

public import AnalysisFormalization.Analysis.AngularCaps.NullGridCoordinates

@[expose] public section

/-! # Covering by representatives of occupied projective null cells -/

set_option autoImplicit false
set_option maxHeartbeats 5800000

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Finset Set
open scoped BigOperators

theorem exists_grid_projectiveNull_cover {m : Form} (hm : Symmetric m)
    {N : ℕ} (hN : 0 < N) {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hLower : ∀ i (x : Vec), x ∈ chartBox i → quadratic m x = 0 →
      ∃ j : Index, j ≠ i ∧ a ≤ |rowValue m x j|)
    (hUpper : ∀ x : Vec, ‖x‖ ≤ 2 → ∀ j, |rowValue m x j| ≤ B) :
    ∃ c : Finset Vec,
      (↑c : Set Vec) ⊆ unitNull m ∧ c.card ≤ 32*(2*N+1)^2 ∧
      ∀ v ∈ unitNull m, ∃ w ∈ c, projectiveDist v w ≤ (4*(1+2*B/a))*(N:ℝ)⁻¹ := by
  classical
  let occupied : Finset (GridLabel N) := Finset.univ.filter (fun l => ∃ x, inNullGridCell m a l x)
  have witness (l : ↥occupied) : ∃ x, inNullGridCell m a l.val x :=
    (Finset.mem_filter.mp l.property).2
  let representative (l : ↥occupied) := Classical.choose (witness l)
  have representativeCell (l : ↥occupied) : inNullGridCell m a l.val (representative l) :=
    Classical.choose_spec (witness l)
  let centers : Finset Vec := occupied.attach.image fun l => unitRep (representative l)
  refine ⟨centers, ?_, ?_, fun v hv => ?_⟩
  · intro y hy
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨sector, _⟩ := representativeCell l
    exact unitRep_mem_unitNull (zero_lt_one.trans_le (norm_at_least_one_of_chartBox sector.1)) sector.2.1
  · calc
      centers.card ≤ occupied.attach.card := Finset.card_image_le
      _ = occupied.card := Finset.card_attach
      _ ≤ Fintype.card (GridLabel N) := Finset.card_le_univ _
      _ ≤ _ := gridLabel_card_le N
  · obtain ⟨i, x, chart, null, sameDirection⟩ := exists_projective_chart hv
    obtain ⟨j, transverse, large⟩ := hLower i x chart null
    obtain ⟨sign, side⟩ := exists_transverseSide large
    let axes : AxisChoice := ⟨(i, j), transverse⟩
    have inSector : x ∈ nullSector m axes.1.1 axes.1.2 sign a := ⟨chart, null, side⟩
    obtain ⟨label, inCell⟩ := exists_gridLabel_of_sector N inSector
    let l : ↥occupied :=
      ⟨label, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, inCell⟩⟩⟩
    have near : projectiveDist (unitRep x) (unitRep (representative l)) ≤
        (4*(1+2*B/a))*(N:ℝ)⁻¹ :=
      (projectiveDist_le_dist _ _).trans
        (inNullGridCell_rep_dist_le hm hN ha hB hUpper inCell (representativeCell l))
    refine ⟨unitRep (representative l), Finset.mem_image.mpr ⟨l, Finset.mem_attach _ _, rfl⟩, ?_⟩
    calc
      _ ≤ projectiveDist v (unitRep x) +
          projectiveDist (unitRep x) (unitRep (representative l)) := projectiveDist_triangle _ _ _
      _ ≤ _ := by simpa only [sameDirection, zero_add] using near

theorem exists_compactFamily_gridNullCover {K : Set Form} (hK : IsCompact K)
    (hs : ∀ m ∈ K, Symmetric m) (hND : ∀ m ∈ K, Nondegenerate m) :
    ∃ C : ℝ, 0 < C ∧ ∀ m ∈ K, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ c : Finset Vec, (↑c : Set Vec) ⊆ unitNull m ∧ (c.card : ℝ) ≤ C/δ^2 ∧
        ∀ v ∈ unitNull m, ∃ w ∈ c, projectiveDist v w ≤ δ/4 := by
  obtain ⟨a, ha, lower⟩ := exists_uniform_transverse_axis hK hND
  obtain ⟨B, hB, upper⟩ := exists_uniform_row_bound hK
  let L : ℝ := 4*(1+2*B/a)
  have positiveL : 0 < L := by dsimp [L]; positivity
  let C : ℝ := 32*(8*L+3)^2
  have positiveC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, positiveC, fun m hm δ hδ small => ?_⟩
  let N := Nat.ceil (4*L/δ)
  have positiveRatio : 0 < 4*L/δ := by positivity
  have ceilLower : 4*L/δ ≤ (N : ℝ) := Nat.le_ceil _
  have nPos : (0 : ℝ) < N := positiveRatio.trans_le ceilLower
  obtain ⟨centers, inside, card, cover⟩ := exists_grid_projectiveNull_cover (hs m hm)
    (Nat.cast_pos.mp nPos) ha hB.le (lower m hm) (upper m hm)
  refine ⟨centers, inside, ?_, fun v hv => ?_⟩
  · have ceilUpper : (N : ℝ) < 4*L/δ+1 := Nat.ceil_lt_add_one positiveRatio.le
    have size : 2*(N:ℝ)+1 ≤ (8*L+3)/δ := by
      calc
        _ ≤ 2*(4*L/δ)+3 := by linarith only [ceilUpper]
        _ = 8*L/δ+3 := by ring
        _ ≤ _ := by
          rw [add_div]
          gcongr
          exact (le_div_iff₀ hδ).mpr (mul_le_of_le_one_right (by norm_num) small)
    have castCard : (centers.card : ℝ) ≤ 32*(2*(N:ℝ)+1)^2 := by exact_mod_cast card
    calc
      _ ≤ 32*(2*(N:ℝ)+1)^2 := castCard
      _ ≤ 32*((8*L+3)/δ)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) size 2) (by norm_num)
      _ = _ := by dsimp [C]; rw [div_pow, mul_div_assoc]
  · obtain ⟨w, hw, near⟩ := cover v hv
    refine ⟨w, hw, near.trans ?_⟩
    have scale : 4*L ≤ (N:ℝ)*δ := (div_le_iff₀ hδ).mp ceilLower
    change L*(N:ℝ)⁻¹ ≤ δ/4
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ nPos).mpr (by nlinarith only [scale])

end AnalysisFormalization.Analysis.ProjectiveNullCaps
