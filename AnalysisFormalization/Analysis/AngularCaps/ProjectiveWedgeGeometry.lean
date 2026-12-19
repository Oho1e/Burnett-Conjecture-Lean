module

public import AnalysisFormalization.Analysis.AngularCaps.ProjectiveNullGeometry

@[expose] public section

/-! # Exterior-product and chordal separation of projective directions -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open scoped BigOperators RealInnerProductSpace

def coordinateWedgeSq (x y : Vec) : ℝ := (∑ i : Index, ∑ j : Index, (x i * y j - x j * y i) ^ 2) / 2

def projectiveWedgeSq (x y : Vec) : ℝ := coordinateWedgeSq x y / (‖x‖ ^ 2 * ‖y‖ ^ 2)

theorem coordinateWedgeSq_eq_gram (x y : Vec) : coordinateWedgeSq x y = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 := by
  have norm_formula (u : Vec) : ‖u‖ ^ 2 = ∑ i : Index, (u i) ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  have inner_formula : ⟪x, y⟫ = ∑ i : Index, x i * y i := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have product (a b : Index → ℝ) : (∑ i, a i) * (∑ j, b j) = ∑ i, ∑ j, a i * b j := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  have expanded : (∑ i : Index, ∑ j : Index, (x i * y j - x j * y i) ^ 2) =
      ∑ i : Index, ∑ j : Index, (x i ^ 2 * y j ^ 2 + y i ^ 2 * x j ^ 2 - 2 * (x i * y i * (x j * y j))) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have cross : (∑ i : Index, ∑ j : Index, 2 * (x i * y i * (x j * y j))) =
      2 * ((∑ i : Index, x i * y i) * (∑ j : Index, x j * y j)) := by
    rw [product]
    simp only [Finset.mul_sum]
  rw [coordinateWedgeSq, expanded, norm_formula x, norm_formula y, inner_formula]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [cross, ← product (fun i => x i ^ 2) (fun j => y j ^ 2), ← product (fun i => y i ^ 2) (fun j => x j ^ 2)]
  ring

theorem norm_unitRep (x : Vec) (hx : x ≠ 0) : ‖unitRep x‖ = 1 := by
  rw [unitRep, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem projectiveWedgeSq_eq_unitRep {x y : Vec} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveWedgeSq x y = coordinateWedgeSq (unitRep x) (unitRep y) := by
  rw [projectiveWedgeSq, coordinateWedgeSq_eq_gram, coordinateWedgeSq_eq_gram,
    norm_unitRep x hx, norm_unitRep y hy]
  simp only [unitRep, real_inner_smul_left, real_inner_smul_right]
  field_simp [norm_ne_zero_iff.mpr hx, norm_ne_zero_iff.mpr hy]

theorem projectiveDist_nonneg (x y : Vec) : 0 ≤ projectiveDist x y := le_min (norm_nonneg _) (norm_nonneg _)

theorem projectiveDist_sq_eq_inner {x y : Vec} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    projectiveDist x y ^ 2 = 2 * (1 - |⟪x, y⟫|) := by
  have sub_sq : ‖x - y‖ ^ 2 = 2 * (1 - ⟪x, y⟫) := by rw [norm_sub_sq_real, hx, hy]; ring
  have add_sq : ‖x + y‖ ^ 2 = 2 * (1 + ⟪x, y⟫) := by rw [norm_add_sq_real, hx, hy]; ring
  by_cases nonnegative : 0 ≤ ⟪x, y⟫
  · have smaller : ‖x - y‖ ≤ ‖x + y‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith only [nonnegative, sub_sq, add_sq])
    rw [projectiveDist, min_eq_left smaller, abs_of_nonneg nonnegative, sub_sq]
  · have negative := lt_of_not_ge nonnegative
    have smaller : ‖x + y‖ ≤ ‖x - y‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith only [negative, sub_sq, add_sq])
    rw [projectiveDist, min_eq_right smaller, abs_of_neg negative, add_sq]
    ring

theorem coordinateWedgeSq_compare_projectiveDist {x y : Vec} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    projectiveDist x y ^ 2 / 2 ≤ coordinateWedgeSq x y ∧ coordinateWedgeSq x y ≤ projectiveDist x y ^ 2 := by
  have inner_bound : |⟪x, y⟫| ≤ 1 := by simpa only [hx, hy, mul_one] using abs_real_inner_le_norm x y
  have lower := mul_nonneg (abs_nonneg ⟪x, y⟫) (sub_nonneg.mpr inner_bound)
  have upper := sq_nonneg (1 - |⟪x, y⟫|)
  rw [coordinateWedgeSq_eq_gram, hx, hy, projectiveDist_sq_eq_inner hx hy, ← sq_abs ⟪x, y⟫]
  constructor <;> nlinarith only [lower, upper]

theorem projectiveWedgeSq_neg_left (x y : Vec) : projectiveWedgeSq (-x) y = projectiveWedgeSq x y := by
  simp [projectiveWedgeSq, coordinateWedgeSq_eq_gram]

theorem projectiveWedgeSq_neg_right (x y : Vec) : projectiveWedgeSq x (-y) = projectiveWedgeSq x y := by
  simp [projectiveWedgeSq, coordinateWedgeSq_eq_gram]

end AnalysisFormalization.Analysis.ProjectiveNullCaps
