module

public import AnalysisFormalization.Analysis.Cubic.FrequencyBounds

@[expose] public section

/-! # Frequency geometry of the explicit waves -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.CubicOffNull

open CubicExplicit CubicFrequencies Filter
open scoped Topology RealInnerProductSpace

def minkowskiQ (ξ : Space) : ℝ := -(ξ 0)^2 + (ξ 1)^2 + (ξ 2)^2 + (ξ 3)^2

def offNullRegion (δ : ℝ) : Set Space :=
  {ξ | ξ ≠ 0 ∧ δ * ‖ξ‖^2 ≤ |minkowskiQ ξ|}

def nullU : Space := basis 0 - basis 1
def nullV : Space := basis 0 + basis 1

@[simp] theorem inner_nullU (x : Space) : ⟪nullU, x⟫ = u x := by
  simp [nullU, basis, inner_sub_left, EuclideanSpace.inner_single_left, u]

@[simp] theorem inner_nullV (x : Space) : ⟪nullV, x⟫ = v x := by
  simp [nullV, basis, inner_add_left, EuclideanSpace.inner_single_left, v]

def fAngularFrequency (n : ℕ) (s : ℝ) : Space := (N n)^2 • nullU + (s * N n) • nullV

def wAngularFrequency (n : ℕ) : Space := (2 * N n) • nullV

@[simp] theorem inner_fAngularFrequency (n : ℕ) (s : ℝ) (x : Space) :
    ⟪fAngularFrequency n s, x⟫ = (N n)^2 * u x + s * N n * v x := by
  simp [fAngularFrequency, inner_add_left, real_inner_smul_left]

@[simp] theorem inner_wAngularFrequency (n : ℕ) (x : Space) :
    ⟪wAngularFrequency n, x⟫ = 2 * N n * v x := by
  simp [wAngularFrequency, real_inner_smul_left]

theorem minkowskiQ_fAngularFrequency (n : ℕ) (s : ℝ) :
    minkowskiQ (fAngularFrequency n s) = -4 * s * (N n)^3 := by
  simp [minkowskiQ, fAngularFrequency, nullU, nullV]
  ring

theorem norm_sq_fAngularFrequency (n : ℕ) (s : ℝ) :
    ‖fAngularFrequency n s‖^2 = 2 * (N n)^4 + 2 * s^2 * (N n)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [fAngularFrequency, nullU, nullV, Fin.sum_univ_succ]
  ring

@[simp] theorem minkowskiQ_wAngularFrequency (n : ℕ) :
    minkowskiQ (wAngularFrequency n) = 0 := by
  simp [minkowskiQ, wAngularFrequency, nullV]

theorem norm_sq_wAngularFrequency (n : ℕ) :
    ‖wAngularFrequency n‖^2 = 8 * (N n)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [wAngularFrequency, nullV, Fin.sum_univ_succ]
  ring

theorem minkowskiQ_neg (ξ : Space) : minkowskiQ (-ξ) = minkowskiQ ξ := by
  simp [minkowskiQ]

theorem minkowskiQ_smul (c : ℝ) (ξ : Space) :
    minkowskiQ (c • ξ) = c^2 * minkowskiQ ξ := by
  simp only [minkowskiQ, PiLp.smul_apply, smul_eq_mul]
  ring

theorem D_fSequence_two_cosines (n : ℕ) (i : Index) (x : Space) :
    D i (fSequence n) x =
      ((u (basis i) + (N n)⁻¹ * v (basis i)) / 2) *
        Real.cos ⟪fAngularFrequency n 1, x⟫ +
      ((u (basis i) - (N n)⁻¹ * v (basis i)) / 2) *
        Real.cos ⟪fAngularFrequency n (-1), x⟫ := by
  rw [fSequence, D_waveF _ _ (pow_ne_zero _ (N_ne_zero n)), N_ratio]
  simp only [inner_fAngularFrequency, one_mul, Real.cos_add,
    sub_eq_add_neg, neg_mul, Real.cos_neg, Real.sin_neg]
  ring

theorem D_wSequence_cosine (n : ℕ) (i : Index) (x : Space) :
    D i (wSequence n) x = v (basis i) * Real.cos ⟪wAngularFrequency n, x⟫ := by
  rw [wSequence, D_waveW _ (N_ne_zero n), inner_wAngularFrequency]
  ring

theorem abs_coordinate_sq_sub_le (ξ κ : Space) (i : Index) :
    |(ξ i)^2 - (κ i)^2| ≤ ‖ξ - κ‖ * (‖ξ‖ + ‖κ‖) := by
  have subBound : |ξ i - κ i| ≤ ‖ξ - κ‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (ξ - κ) i
  have addBound : |ξ i + κ i| ≤ ‖ξ‖ + ‖κ‖ :=
    (abs_add_le _ _).trans (add_le_add (PiLp.norm_apply_le ξ i) (PiLp.norm_apply_le κ i))
  calc
    _ = |(ξ i - κ i) * (ξ i + κ i)| := by congr 1; ring
    _ = |ξ i - κ i| * |ξ i + κ i| := abs_mul _ _
    _ ≤ _ := mul_le_mul subBound addBound (abs_nonneg _) (norm_nonneg _)

theorem abs_minkowskiQ_sub_le (ξ κ : Space) :
    |minkowskiQ ξ - minkowskiQ κ| ≤ 4 * ‖ξ - κ‖ * (‖ξ‖ + ‖κ‖) := by
  let q (i : Index) := (ξ i)^2 - (κ i)^2
  have expansion : minkowskiQ ξ - minkowskiQ κ = -q 0 + q 1 + q 2 + q 3 := by
    unfold minkowskiQ q
    ring
  rw [expansion]
  have h01 : |-q 0 + q 1| ≤ |q 0| + |q 1| := by
    simpa only [abs_neg] using abs_add_le (-q 0) (q 1)
  have h012 := (abs_add_le (-q 0 + q 1) (q 2)).trans (add_le_add h01 le_rfl)
  calc
    _ ≤ |q 0| + |q 1| + |q 2| + |q 3| :=
      (abs_add_le (-q 0 + q 1 + q 2) (q 3)).trans (add_le_add h012 le_rfl)
    _ ≤ _ := by
      dsimp [q]
      linarith only [abs_coordinate_sq_sub_le ξ κ 0, abs_coordinate_sq_sub_le ξ κ 1,
        abs_coordinate_sq_sub_le ξ κ 2, abs_coordinate_sq_sub_le ξ κ 3]

def separationConstant (δ : ℝ) : ℝ := min (1/2) (δ/160)

theorem separationConstant_pos {δ : ℝ} (hδ : 0 < δ) : 0 < separationConstant δ :=
  lt_min (by norm_num) (div_pos hδ (by norm_num))

theorem offNull_separation {δ : ℝ} (hδ : 0 < δ) {κ ξ : Space}
    (hκ : κ ≠ 0) (hq : |minkowskiQ κ| ≤ (δ/8) * ‖κ‖^2)
    (hξ : ξ ∈ offNullRegion δ) : separationConstant δ * ‖κ‖ ≤ ‖ξ - κ‖ := by
  by_contra! close
  have normPos : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have constantHalf : separationConstant δ ≤ 1/2 := min_le_left _ _
  have constantSmall : separationConstant δ ≤ δ/160 := min_le_right _ _
  have closeHalf : ‖ξ - κ‖ < ‖κ‖ / 2 := by
    have bound := close.trans_le (mul_le_mul_of_nonneg_right constantHalf normPos.le)
    linarith only [bound]
  have closeDelta : ‖ξ - κ‖ < (δ/160) * ‖κ‖ :=
    close.trans_le (mul_le_mul_of_nonneg_right constantSmall normPos.le)
  have lowerNorm : ‖κ‖ / 2 < ‖ξ‖ := by
    have triangle := norm_sub_norm_le κ ξ
    rw [norm_sub_rev] at triangle
    linarith only [triangle, closeHalf]
  have upperNorm : ‖ξ‖ < 3 * ‖κ‖ / 2 := by
    linarith only [norm_sub_norm_le ξ κ, closeHalf]
  have coneLower : δ * ‖κ‖^2 / 4 < δ * ‖ξ‖^2 := by
    have square := (sq_lt_sq₀ (by positivity : 0 ≤ ‖κ‖ / 2) (norm_nonneg ξ)).mpr lowerNorm
    nlinarith only [mul_lt_mul_of_pos_left square hδ]
  have coneUpper : |minkowskiQ ξ| ≤ |minkowskiQ κ| + 10 * ‖ξ - κ‖ * ‖κ‖ := by
    calc
      _ ≤ |minkowskiQ ξ - minkowskiQ κ| + |minkowskiQ κ| := by
        simpa only [sub_add_cancel] using abs_add_le (minkowskiQ ξ - minkowskiQ κ) (minkowskiQ κ)
      _ ≤ 4 * ‖ξ - κ‖ * (‖ξ‖ + ‖κ‖) + |minkowskiQ κ| :=
        add_le_add (abs_minkowskiQ_sub_le ξ κ) le_rfl
      _ ≤ _ := by
        have bound := mul_le_mul_of_nonneg_left (show ‖ξ‖ + ‖κ‖ ≤ (5/2) * ‖κ‖ by linarith)
          (show 0 ≤ 4 * ‖ξ - κ‖ by positivity)
        linarith only [bound]
  have small : 10 * ‖ξ - κ‖ * ‖κ‖ < δ * ‖κ‖^2 / 16 := by
    nlinarith only [mul_lt_mul_of_pos_right closeDelta normPos]
  have positive : 0 < δ * ‖κ‖^2 := mul_pos hδ (sq_pos_of_pos normPos)
  linarith only [coneLower, coneUpper, small, positive, hξ.2, hq]

theorem fAngularFrequency_norm_lower (n : ℕ) {s : ℝ} (hs : s^2 = 1) :
    N n ≤ ‖fAngularFrequency n s‖ := by
  apply (sq_le_sq₀ (N_pos n).le (norm_nonneg _)).mp
  rw [norm_sq_fAngularFrequency, hs]
  nlinarith only [sq_nonneg ((N n)^2), sq_nonneg (N n)]

theorem fAngularFrequency_ne_zero (n : ℕ) {s : ℝ} (hs : s^2 = 1) :
    fAngularFrequency n s ≠ 0 :=
  norm_pos_iff.mp ((N_pos n).trans_le (fAngularFrequency_norm_lower n hs))

theorem tendsto_norm_fAngularFrequency {s : ℝ} (hs : s^2 = 1) :
    Tendsto (fun n => ‖fAngularFrequency n s‖) atTop atTop :=
  tendsto_atTop_mono (fun n => fAngularFrequency_norm_lower n hs) tendsto_N_atTop

theorem fAngularFrequency_eventually_near_null {δ : ℝ} (hδ : 0 < δ)
    {s : ℝ} (hs : s^2 = 1) :
    ∀ᶠ n in atTop, |minkowskiQ (fAngularFrequency n s)| ≤
      (δ/8) * ‖fAngularFrequency n s‖^2 := by
  have signNorm : |s| = 1 := by nlinarith [sq_abs s, abs_nonneg s]
  filter_upwards [tendsto_N_atTop.eventually (Ici_mem_atTop (16/δ))] with n hn
  rw [minkowskiQ_fAngularFrequency, norm_sq_fAngularFrequency, hs]
  simp only [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), signNorm,
    mul_one, abs_of_nonneg (pow_nonneg (N_pos n).le 3)]
  have threshold : 16 ≤ δ * N n := by
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp hn
  have product := mul_le_mul_of_nonneg_right threshold (pow_nonneg (N_pos n).le 3)
  nlinarith only [product, mul_nonneg hδ.le (sq_nonneg (N n))]

private theorem wAngularFrequency_norm_lower (n : ℕ) : N n ≤ ‖wAngularFrequency n‖ := by
  apply (sq_le_sq₀ (N_pos n).le (norm_nonneg _)).mp
  rw [norm_sq_wAngularFrequency]
  nlinarith only [sq_nonneg (N n)]

theorem wAngularFrequency_ne_zero (n : ℕ) : wAngularFrequency n ≠ 0 :=
  norm_pos_iff.mp ((N_pos n).trans_le (wAngularFrequency_norm_lower n))

theorem tendsto_norm_wAngularFrequency :
    Tendsto (fun n => ‖wAngularFrequency n‖) atTop atTop :=
  tendsto_atTop_mono wAngularFrequency_norm_lower tendsto_N_atTop

theorem near_null_smul {δ c : ℝ} {κ : Space}
    (hq : |minkowskiQ κ| ≤ (δ/8) * ‖κ‖^2) :
    |minkowskiQ (c • κ)| ≤ (δ/8) * ‖c • κ‖^2 := by
  rw [minkowskiQ_smul, abs_mul, abs_of_nonneg (sq_nonneg c), norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  nlinarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg c)]

end AnalysisFormalization.CubicOffNull
