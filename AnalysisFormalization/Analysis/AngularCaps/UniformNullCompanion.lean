module

public import AnalysisFormalization.Analysis.AngularCaps.ThinConeRowBounds
public import AnalysisFormalization.Analysis.AngularCaps.ParabolicCapAlgebra

@[expose] public section

/-! # Uniform choice of a complementary null axis -/

set_option autoImplicit false
set_option maxHeartbeats 10000000

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Set Metric Finset
open scoped BigOperators

theorem continuous_pairing_family {X : Type*} [TopologicalSpace X] {m : X → Form} {u v : X → Vec}
    (hm : Continuous m) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => pairing (m x) (u x) (v x)) := by
  have project (j : Index) : Continuous (fun x : Vec => x j) :=
    PiLp.continuous_apply 2 (fun _ : Index => ℝ) j
  unfold pairing rowValue
  apply continuous_finsetSum
  intro j _
  refine (continuous_finsetSum _ (fun i _ => ?_)).mul ((project j).comp hv)
  exact ((continuous_apply j).comp ((continuous_apply i).comp hm)).mul ((project i).comp hu)

theorem exists_uniform_pairing_norm_bound {K : Set Form} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ m ∈ K, ∀ x y : Vec, |pairing m x y| ≤ C * ‖x‖ * ‖y‖ := by
  let S : Set (Form × Vec × Vec) := K ×ˢ (sphere (0 : Vec) 1 ×ˢ sphere (0 : Vec) 1)
  have compact : IsCompact S := hK.prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
  have continuous_form : Continuous (fun z : Form × Vec × Vec => pairing z.1 z.2.1 z.2.2) :=
    continuous_pairing_family continuous_fst continuous_snd.fst continuous_snd.snd
  obtain ⟨C, hC, bound⟩ := (compact.image continuous_form).isBounded.exists_pos_norm_le
  refine ⟨C, hC, ?_⟩
  intro m hm x y
  by_cases hx : x = 0
  · simp [hx, pairing, rowValue]
  by_cases hy : y = 0
  · simp [hy, pairing]
  have recover (u : Vec) (hu : u ≠ 0) : ‖u‖ • unitRep u = u := by
    rw [unitRep, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
  have unit_mem (u : Vec) (hu : u ≠ 0) : unitRep u ∈ sphere (0 : Vec) 1 := by
    simpa only [mem_sphere, dist_zero_right] using norm_unitRep u hu
  have unit_bound : |pairing m (unitRep x) (unitRep y)| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact bound _ ⟨(m, unitRep x, unitRep y), ⟨hm, unit_mem x hx, unit_mem y hy⟩, rfl⟩
  have rescale : pairing m x y = ‖x‖ * (‖y‖ * pairing m (unitRep x) (unitRep y)) := by
    rw [← pairing_smul_right, ← pairing_smul_left, recover x hx, recover y hy]
  rw [rescale, abs_mul ‖x‖, abs_mul ‖y‖, abs_of_nonneg (norm_nonneg x), abs_of_nonneg (norm_nonneg y)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left unit_bound (norm_nonneg y))
    (norm_nonneg x)).trans_eq (by ring)

def complementaryNullAxis (m : Form) (w n : Vec) : Prop :=
  quadratic m n = 0 ∧ pairing m w n = -1 / 2

/-- Each unit null center has a complementary null axis with
pairing `-1/2` and a uniform norm bound over the compact family. -/
theorem exists_uniform_complementaryNullAxis {K : Set Form} (hK : IsCompact K)
    (hSym : ∀ m ∈ K, Symmetric m) (hND : ∀ m ∈ K, Nondegenerate m) :
    ∃ L : ℝ, 0 < L ∧ ∀ m ∈ K, ∀ w ∈ unitNull m,
      ∃ n : Vec, complementaryNullAxis m w n ∧ ‖n‖ ≤ L := by
  obtain ⟨a, ha, row_lower⟩ := exists_uniform_unit_rowLower hK hND
  obtain ⟨B, hB, axis_upper⟩ := exists_uniform_unitAxis_quadratic_upper hK
  let A : ℝ := 1 / (2 * a)
  have A_pos : 0 < A := one_div_pos.mpr (mul_pos zero_lt_two ha)
  refine ⟨A + A ^ 2 * B, add_pos_of_pos_of_nonneg A_pos (mul_nonneg (sq_nonneg _) hB.le), ?_⟩
  intro m hm w hw
  obtain ⟨j, hj⟩ := row_lower m hm w hw.1
  let b := rowValue m w j
  let r : ℝ := (-1) / (2 * b)
  let v := r • unitAxis j
  let n := v + quadratic m v • w
  have b_ne : b ≠ 0 := abs_pos.mp (ha.trans_le hj)
  have normalization : r * b = -1 / 2 := by
    dsimp only [r]
    field_simp [b_ne]
  have r_bound : |r| ≤ A := by
    change |(-1 : ℝ) / (2 * b)| ≤ 1 / (2 * a)
    rw [abs_div, abs_neg, abs_one, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 from zero_le_two)]
    exact one_div_le_one_div_of_le (mul_pos zero_lt_two ha) (mul_le_mul_of_nonneg_left hj zero_le_two)
  have pair_wv : pairing m w v = -1 / 2 := by
    change pairing m w (r • unitAxis j) = _
    rw [pairing_smul_right, pairing_unitAxis_right]
    exact normalization
  have pair_vw : pairing m v w = -1 / 2 := (pairing_symm (hSym m hm) v w).trans pair_wv
  have pair_ww : pairing m w w = 0 := hw.2
  have null_companion : complementaryNullAxis m w n := by
    constructor
    · simp only [n, quadratic_add (hSym m hm), quadratic_smul, pairing_smul_right, hw.2, pair_vw, mul_zero, add_zero]
      ring
    · simp only [n, pairing_add_right, pairing_smul_right, pair_wv, pair_ww, mul_zero, add_zero]
  have norm_v : ‖v‖ = |r| := by
    change ‖r • unitAxis j‖ = _
    rw [norm_smul, Real.norm_eq_abs, norm_unitAxis, mul_one]
  have quadratic_v : |quadratic m v| ≤ A ^ 2 * B := by
    change |quadratic m (r • unitAxis j)| ≤ _
    rw [quadratic_smul, abs_mul, abs_sq]
    have r_sq : r ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs r]
      exact pow_le_pow_left₀ (abs_nonneg _) r_bound 2
    exact mul_le_mul r_sq (axis_upper m hm j) (abs_nonneg _) (sq_nonneg A)
  refine ⟨n, null_companion, ?_⟩
  calc
    _ ≤ ‖v‖ + ‖quadratic m v • w‖ := norm_add_le _ _
    _ = |r| + |quadratic m v| := by rw [norm_v, norm_smul, Real.norm_eq_abs, hw.1, mul_one]
    _ ≤ _ := add_le_add r_bound quadratic_v

end AnalysisFormalization.Analysis.ProjectiveNullCaps
