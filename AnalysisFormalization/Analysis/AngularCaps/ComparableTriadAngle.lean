module

public import AnalysisFormalization.Analysis.AngularCaps.FarAngularPhase

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

/-- Complement of the three weights that designate a low-frequency slot. -/
def comparableSlotWeight (ϑ : ℝ → ℝ) (κ : ℝ) (p q r : Vec) : ℝ :=
  1 - lowSlotWeight ϑ κ p q r - lowSlotWeight ϑ κ q r p - lowSlotWeight ϑ κ r p q

theorem lowSlotWeight_swap_high (ϑ : ℝ → ℝ) (κ : ℝ) (p q r : Vec) :
    lowSlotWeight ϑ κ p q r = lowSlotWeight ϑ κ p r q := by
  simp only [lowSlotWeight, add_comm (‖q‖^2) (‖r‖^2)]

theorem lowSlotWeight_high_adjoint (ϑ : ℝ → ℝ) (κ : ℝ) (p q r : Vec) :
    lowSlotWeight ϑ κ (-p) (-r) (-q) = lowSlotWeight ϑ κ p q r := by
  simp only [lowSlotWeight, norm_neg, add_comm (‖r‖^2) (‖q‖^2)]

theorem angularNearWeight_swap_high (ϑ : ℝ → ℝ) (δ : ℝ) (p q r : Vec) :
    angularNearWeight ϑ δ p r q = angularNearWeight ϑ δ p q r := by
  unfold angularNearWeight
  exact mul_comm _ _

theorem angularNearWeight_high_adjoint (ϑ : ℝ → ℝ) (δ : ℝ) (p q r : Vec) :
    angularNearWeight ϑ δ (-p) (-r) (-q) = angularNearWeight ϑ δ p q r := by
  simp only [angularNearWeight, projectiveWedgeSq_neg_left, projectiveWedgeSq_neg_right]
  exact mul_comm _ _

theorem comparableSlotWeight_rotate (ϑ : ℝ → ℝ) (κ : ℝ) (p q r : Vec) :
    comparableSlotWeight ϑ κ p q r = comparableSlotWeight ϑ κ q r p := by
  unfold comparableSlotWeight
  ring

theorem comparableSlotWeight_swap_first (ϑ : ℝ → ℝ) (κ : ℝ) (p q r : Vec) :
    comparableSlotWeight ϑ κ p q r = comparableSlotWeight ϑ κ q p r := by
  unfold comparableSlotWeight
  rw [lowSlotWeight_swap_high ϑ κ q p r, lowSlotWeight_swap_high ϑ κ p r q,
    lowSlotWeight_swap_high ϑ κ r q p]
  ring

private theorem triad_sum_rotate {p q r : Vec} (hSum : p+q+r = 0) : q+r+p = 0 := by
  calc
    q + r + p = p + q + r := by abel
    _ = 0 := hSum

private theorem lowSlotWeight_two_first_exclusive {ϑ : ℝ → ℝ}
    (hCut : ∀ t : ℝ, 1 ≤ t → ϑ t = 0)
    {κ : ℝ} (hκ : 0 < κ) (hκsmall : κ < 1/16)
    {p q r : Vec} (hp : p ≠ 0) (hq : q ≠ 0) (hSum : p+q+r = 0)
    (hLow : lowSlotWeight ϑ κ p q r ≠ 0) : lowSlotWeight ϑ κ q r p = 0 := by
  by_contra hqLow
  have p_small := lowSlotWeight_nonzero_small hCut hκ hκsmall hSum hq hLow
  have swapped : q + p + r = 0 := by simpa only [add_comm q p] using hSum
  have active : lowSlotWeight ϑ κ q p r ≠ 0 := by
    simpa only [lowSlotWeight_swap_high ϑ κ q p r] using hqLow
  have q_small := lowSlotWeight_nonzero_small hCut hκ hκsmall swapped hp active
  have shrink (v : Vec) (hv : v ≠ 0) : (2 * κ) * ‖v‖ < ‖v‖ := by
    have twoκ : 2 * κ < 1 := by linarith only [hκsmall]
    simpa only [one_mul] using mul_lt_mul_of_pos_right twoκ (norm_pos_iff.mpr hv)
  exact (p_small.trans_lt (shrink q hq)).not_ge (q_small.trans_lt (shrink p hp)).le

theorem lowSlotWeight_nonzero_other_two_zero {ϑ : ℝ → ℝ} (hCut : ∀ t : ℝ, 1 ≤ t → ϑ t = 0)
    {κ : ℝ} (hκ : 0 < κ) (hκsmall : κ < 1/16)
    {p q r : Vec} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hSum : p+q+r = 0)
    (hLow : lowSlotWeight ϑ κ p q r ≠ 0) :
    lowSlotWeight ϑ κ q r p = 0 ∧ lowSlotWeight ϑ κ r p q = 0 := by
  have swapped : p + r + q = 0 := by simpa only [add_right_comm] using hSum
  have active : lowSlotWeight ϑ κ p r q ≠ 0 := by rwa [← lowSlotWeight_swap_high ϑ κ p q r]
  refine ⟨lowSlotWeight_two_first_exclusive hCut hκ hκsmall hp hq hSum hLow, ?_⟩
  rw [lowSlotWeight_swap_high ϑ κ r p q]
  exact lowSlotWeight_two_first_exclusive hCut hκ hκsmall hp hr swapped active

theorem lowSlotWeight_nonzero_high_norm_ratio {ϑ : ℝ → ℝ} (hCut : ∀ t : ℝ, 1 ≤ t → ϑ t = 0)
    {κ : ℝ} (hκ : 0 < κ) (hκsmall : κ < 1/16)
    {p q r : Vec} (hq : q ≠ 0) (hSum : p+q+r = 0)
    (hLow : lowSlotWeight ϑ κ p q r ≠ 0) :
    1 - 2*κ ≤ ‖r‖ / ‖q‖ ∧ ‖r‖ / ‖q‖ ≤ 1 + 2*κ := by
  have p_small := lowSlotWeight_nonzero_small hCut hκ hκsmall hSum hq hLow
  have q_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  obtain ⟨lower, upper⟩ := high_norm_diff_of_triad hSum
  exact ⟨(le_div_iff₀ q_pos).mpr (by linarith only [lower, p_small]),
    (div_le_iff₀ q_pos).mpr (by linarith only [upper, p_small])⟩

theorem triad_cutoff_partition_nonnegative {ϑ : ℝ → ℝ}
    (hCut : ∀ t : ℝ, 1 ≤ t → ϑ t = 0) (hUnit : ∀ t : ℝ, 0 ≤ t → 0 ≤ ϑ t ∧ ϑ t ≤ 1)
    {κ : ℝ} (hκ : 0 < κ) (hκsmall : κ < 1/16)
    {p q r : Vec} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hSum : p+q+r = 0) :
    0 ≤ lowSlotWeight ϑ κ p q r ∧ 0 ≤ lowSlotWeight ϑ κ q r p ∧ 0 ≤ lowSlotWeight ϑ κ r p q ∧
      0 ≤ comparableSlotWeight ϑ κ p q r ∧
      lowSlotWeight ϑ κ p q r + lowSlotWeight ϑ κ q r p + lowSlotWeight ϑ κ r p q +
        comparableSlotWeight ϑ κ p q r = 1 := by
  have range (x y z : Vec) : 0 ≤ lowSlotWeight ϑ κ x y z ∧ lowSlotWeight ϑ κ x y z ≤ 1 :=
    hUnit _ (div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  have sum_le : lowSlotWeight ϑ κ p q r + lowSlotWeight ϑ κ q r p + lowSlotWeight ϑ κ r p q ≤ 1 := by
    by_cases p_active : lowSlotWeight ϑ κ p q r ≠ 0
    · obtain ⟨q_zero, r_zero⟩ := lowSlotWeight_nonzero_other_two_zero hCut hκ hκsmall hp hq hr hSum p_active
      simpa only [q_zero, r_zero, add_zero] using (range p q r).2
    · have p_zero := not_ne_iff.mp p_active
      by_cases q_active : lowSlotWeight ϑ κ q r p ≠ 0
      · have r_zero := (lowSlotWeight_nonzero_other_two_zero hCut hκ hκsmall hq hr hp
          (triad_sum_rotate hSum) q_active).1
        simpa only [p_zero, r_zero, zero_add, add_zero] using (range q r p).2
      · have q_zero := not_ne_iff.mp q_active
        simpa only [p_zero, q_zero, zero_add] using (range r p q).2
  refine ⟨(range p q r).1, (range q r p).1, (range r p q).1, ?_, ?_⟩
  · unfold comparableSlotWeight
    linarith only [sum_le]
  · unfold comparableSlotWeight
    ring

theorem comparableSlotWeight_nonzero_first_ratio {ϑ : ℝ → ℝ}
    (hCut : ∀ t : ℝ, 1 ≤ t → ϑ t = 0)
    (hFlat : ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → ϑ t = 1)
    {κ : ℝ} (hκ : 0 < κ) (hκsmall : κ < 1/16)
    {p q r : Vec} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hSum : p+q+r = 0)
    (hComp : comparableSlotWeight ϑ κ p q r ≠ 0) : (κ/2)*‖q‖ < ‖p‖ := by
  by_contra! tooSmall
  have denominator : 0 < κ^2 * (‖q‖^2 + ‖r‖^2) :=
    mul_pos (pow_pos hκ 2) (add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hq) 2) (sq_nonneg _))
  have quarter : ‖p‖^2 / (κ^2 * (‖q‖^2 + ‖r‖^2)) ≤ 1 / 4 := by
    apply (div_le_iff₀ denominator).mpr
    have square := pow_le_pow_left₀ (norm_nonneg p) tooSmall 2
    nlinarith only [square, mul_nonneg (sq_nonneg κ) (sq_nonneg ‖r‖)]
  have p_one : lowSlotWeight ϑ κ p q r = 1 :=
    hFlat _ (div_nonneg (sq_nonneg _) denominator.le) quarter
  have p_active : lowSlotWeight ϑ κ p q r ≠ 0 := by rw [p_one]; exact one_ne_zero
  obtain ⟨q_zero, r_zero⟩ := lowSlotWeight_nonzero_other_two_zero hCut hκ hκsmall hp hq hr hSum p_active
  exact hComp (by simp [comparableSlotWeight, p_one, q_zero, r_zero])

private theorem comparable_triad_pairing_ratio_bound {m : Form} (hm : Symmetric m) {κ ε : ℝ}
    (hκ : 0 < κ) (hε : 0 ≤ ε) {p q r : Vec} (hp : p ≠ 0) (hq : q ≠ 0)
    (hSum : p+q+r = 0) (hPQ : (κ/2)*‖p‖ ≤ ‖q‖) (hQP : (κ/2)*‖q‖ ≤ ‖p‖)
    (hpC : InRelativeCone m ε p) (hqC : InRelativeCone m ε q) (hrC : InRelativeCone m ε r) :
    |pairing m p q| / (‖p‖ * ‖q‖) ≤ 6 * ε / κ := by
  have expansion : quadratic m r = quadratic m p + quadratic m q + 2 * pairing m p q := by
    rw [triad_third_eq_neg_add hSum, quadratic_neg, quadratic_add hm]
  have mixed : quadratic m r - quadratic m p - quadratic m q = 2 * pairing m p q := by
    linarith only [expansion]
  have abs1 : |quadratic m r - quadratic m p| ≤ |quadratic m r| + |quadratic m p| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (quadratic m r) (-quadratic m p)
  have abs2 : |quadratic m r - quadratic m p - quadratic m q| ≤
      |quadratic m r - quadratic m p| + |quadratic m q| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (quadratic m r - quadratic m p) (-quadratic m q)
  have mixed_abs : 2 * |pairing m p q| ≤ |quadratic m r| + |quadratic m p| + |quadratic m q| := by
    rw [mixed, abs_mul (2 : ℝ), abs_of_nonneg (show (0 : ℝ) ≤ 2 from zero_le_two)] at abs2
    linarith only [abs1, abs2]
  have error := mixed_abs.trans (add_le_add (add_le_add hrC hpC) hqC)
  have r_sq : ‖r‖^2 ≤ 2 * (‖p‖^2 + ‖q‖^2) := by
    have h := pow_le_pow_left₀ (norm_nonneg r) (high_norm_diff_of_triad hSum).2 2
    nlinarith only [h, sq_nonneg (‖p‖ - ‖q‖)]
  have scaled_r := mul_le_mul_of_nonneg_left r_sq hε
  have mixed_error : 2 * |pairing m p q| ≤ 3 * ε * (‖p‖^2 + ‖q‖^2) := by
    linarith only [error, scaled_r]
  have scaled_p := mul_le_mul_of_nonneg_right hPQ (norm_nonneg p)
  have scaled_q := mul_le_mul_of_nonneg_right hQP (norm_nonneg q)
  have comparable : κ * (‖p‖^2 + ‖q‖^2) ≤ 4 * (‖p‖ * ‖q‖) := by
    linarith only [scaled_p, scaled_q]
  have scaled_error := mul_le_mul_of_nonneg_left mixed_error hκ.le
  have scaled_comparable := mul_le_mul_of_nonneg_left comparable
    (show 0 ≤ 3 * ε from mul_nonneg (by norm_num) hε)
  apply (div_le_iff₀ (mul_pos (norm_pos_iff.mpr hp) (norm_pos_iff.mpr hq))).mpr
  apply (mul_le_mul_iff_of_pos_left hκ).mp
  calc
    _ ≤ 6 * ε * (‖p‖ * ‖q‖) := by linarith only [scaled_error, scaled_comparable]
    _ = _ := by field_simp [hκ.ne']

/-- Each pair of a comparable triad has squared projective separation
bounded by the relative cone width divided by `κ`. -/
theorem exists_uniform_comparable_nearNull_wedge {K : Set Form} (hK : IsCompact K)
    (hFrame : ∀ m ∈ K, Nonempty (AnalysisFormalization.RicciSymbol.TensorFrame.LorentzFrame m)) :
    ∃ B : ℝ, 0 < B ∧ ∀ m ∈ K, ∀ κ : ℝ, 0 < κ → κ < 1/16 →
      ∀ ε : ℝ, 0 ≤ ε → ∀ ϑ : ℝ → ℝ,
      (∀ t : ℝ, 1 ≤ t → ϑ t = 0) → (∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → ϑ t = 1) →
      ∀ p q r : Vec, p+q+r = 0 → p ≠ 0 → q ≠ 0 → r ≠ 0 →
        InRelativeCone m ε p → InRelativeCone m ε q → InRelativeCone m ε r →
        comparableSlotWeight ϑ κ p q r ≠ 0 →
        projectiveWedgeSq p q ≤ B*ε/κ ∧
          projectiveWedgeSq q r ≤ B*ε/κ ∧ projectiveWedgeSq r p ≤ B*ε/κ := by
  obtain ⟨A, A_pos, wedgeBound⟩ := exists_uniform_projectiveWedgeSq_le_nearNullPairing hK hFrame
  refine ⟨7 * A, mul_pos (by norm_num) A_pos, ?_⟩
  intro m hm κ hκ κ_small ε ε_nonneg ϑ hCut hFlat
  have κ_le : κ ≤ 1 := by linarith only [κ_small]
  have ε_le : ε ≤ ε / κ :=
    (le_div_iff₀ hκ).mpr (mul_le_of_le_one_right ε_nonneg κ_le)
  have pair (p q r : Vec) (sum : p + q + r = 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
      (hpC : InRelativeCone m ε p) (hqC : InRelativeCone m ε q) (hrC : InRelativeCone m ε r)
      (active : comparableSlotWeight ϑ κ p q r ≠ 0) :
      projectiveWedgeSq p q ≤ (7 * A) * ε / κ := by
    have p_lower := comparableSlotWeight_nonzero_first_ratio hCut hFlat hκ κ_small hp hq hr sum active
    have q_lower := comparableSlotWeight_nonzero_first_ratio hCut hFlat hκ κ_small hq hp hr
      (by simpa only [add_comm q p] using sum)
      (by rwa [comparableSlotWeight_swap_first ϑ κ q p r])
    have mixed := comparable_triad_pairing_ratio_bound ((hFrame m hm).elim lorentzFrame_symm)
      hκ ε_nonneg hp hq sum q_lower.le p_lower.le hpC hqC hrC
    have combined : ε + |pairing m p q| / (‖p‖ * ‖q‖) ≤ 7 * ε / κ := by
      calc
        _ ≤ ε / κ + 6 * ε / κ := add_le_add ε_le mixed
        _ = _ := by ring
    exact (wedgeBound m hm p q hp hq ε hpC hqC).trans
      ((mul_le_mul_of_nonneg_left combined A_pos.le).trans_eq (by ring))
  intro p q r sum hp hq hr hpC hqC hrC active
  have active_rot : comparableSlotWeight ϑ κ q r p ≠ 0 := by
    rwa [← comparableSlotWeight_rotate ϑ κ p q r]
  have active_rot2 : comparableSlotWeight ϑ κ r p q ≠ 0 := by
    rwa [← comparableSlotWeight_rotate ϑ κ q r p]
  exact ⟨pair p q r sum hp hq hr hpC hqC hrC active,
    pair q r p (triad_sum_rotate sum) hq hr hp hqC hrC hpC active_rot,
    pair r p q (triad_sum_rotate (triad_sum_rotate sum)) hr hp hq hrC hpC hqC active_rot2⟩

end AnalysisFormalization.Analysis.ProjectiveNullCaps
