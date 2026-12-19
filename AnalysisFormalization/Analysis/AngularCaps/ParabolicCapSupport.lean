module

public import AnalysisFormalization.Analysis.AngularCaps.ParabolicCapAlgebra

@[expose] public section

/-! # Coordinate bounds on a parabolically rescaled cap -/

set_option autoImplicit false
set_option maxHeartbeats 9500000

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

private theorem vector_eq_norm_smul_unitRep {x : Vec} (hx : x ≠ 0) :
    ‖x‖ • unitRep x = x := by
  rw [unitRep, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

private theorem choose_close_signed_center {x w : Vec} (hx : x ≠ 0) (hw : ‖w‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) (h : projectiveWedgeSq x w ≤ r ^ 2) :
    ∃ a : ℝ, |a| = 1 ∧ ‖unitRep x - a • w‖ ≤ 2 * r := by
  have center_ne : w ≠ 0 := fun zero_w => by simp [zero_w] at hw
  have representative : unitRep w = w := by simp [unitRep, hw]
  have near := projectiveDist_unitRep_le_of_wedgeSq_le hx center_ne hr h
  rw [representative] at near
  rcases min_le_iff.mp near with positive_center | negative_center
  · exact ⟨1, abs_one, by simpa only [one_smul] using positive_center⟩
  · exact ⟨-1, by norm_num, by simpa only [neg_one_smul, sub_neg_eq_add] using negative_center⟩

private theorem unit_coordinate_screen_bound {m : Form} {w x : Vec} (F : NullCapChart m w)
    {B r : ℝ} (hB : ‖F.toFrequency.symm.toContinuousLinearMap‖ ≤ B) (hr : 0 ≤ r)
    (hSmall : 4 * B * r ≤ 1) (hw : ‖w‖ = 1) (hx : x ≠ 0) (hW : projectiveWedgeSq x w ≤ r ^ 2) :
    1 / 2 ≤ |(F.toFrequency.symm (unitRep x)).1| ∧
      ‖(F.toFrequency.symm (unitRep x)).2.2‖ ≤ 2 * B * r := by
  obtain ⟨sign, abs_sign, signed_distance⟩ := choose_close_signed_center hx hw hr hW
  let u := F.toFrequency.symm (unitRep x)
  have axis : F.toFrequency.symm w = nullAxis :=
    (congrArg F.toFrequency.symm F.center_eq.symm).trans (F.toFrequency.symm_apply_apply nullAxis)
  have diff : F.toFrequency.symm (unitRep x - sign • w) = u - sign • nullAxis := by
    rw [map_sub, map_smul, axis]
  have coord_near : ‖u - sign • nullAxis‖ ≤ 2 * B * r := by
    calc
      _ = ‖F.toFrequency.symm (unitRep x - sign • w)‖ := by rw [diff]
      _ ≤ ‖F.toFrequency.symm.toContinuousLinearMap‖ * ‖unitRep x - sign • w‖ :=
        F.toFrequency.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ B * (2 * r) := mul_le_mul hB signed_distance (norm_nonneg _) ((norm_nonneg _).trans hB)
      _ = _ := by ring
  have radial_near : |u.1 - sign| ≤ 2 * B * r := by
    calc
      _ = ‖(u - sign • nullAxis).1‖ := by simp [nullAxis, Real.norm_eq_abs]
      _ ≤ ‖u - sign • nullAxis‖ := norm_fst_le _
      _ ≤ _ := coord_near
  have radial_lower : 1 ≤ |u.1 - sign| + |u.1| := by
    simpa only [sub_zero, abs_sign, abs_sub_comm sign u.1] using abs_sub_le sign u.1 0
  refine ⟨by linarith only [radial_near, radial_lower, hSmall], ?_⟩
  calc
    _ = ‖(u - sign • nullAxis).2.2‖ := by simp [u, nullAxis]
    _ ≤ ‖(u - sign • nullAxis).2‖ := norm_snd_le _
    _ ≤ ‖u - sign • nullAxis‖ := norm_snd_le _
    _ ≤ _ := coord_near

/-- On a thin cap the radial coordinate controls the Euclidean norm,
the screen has scale `δ` and the other null coordinate has scale `δ²`. -/
theorem parabolic_cap_coordinate_bounds {m : Form} {w x : Vec} (F : NullCapChart m w)
    {B R δ ε : ℝ} (hB : ‖F.toFrequency.symm.toContinuousLinearMap‖ ≤ B)
    (hR : 0 ≤ R) (hδ : 0 < δ) (hε : 0 ≤ ε) (hSmall : 4 * B * (R * δ) ≤ 1)
    (hw : ‖w‖ = 1) (hx : x ≠ 0)
    (hW : projectiveWedgeSq x w ≤ (R * δ) ^ 2)
    (hCone : |quadratic m x| ≤ ε * δ ^ 2 * ‖x‖ ^ 2) :
    let u := F.toFrequency.symm x
    ‖x‖ ≤ 2 * |u.1| ∧ |u.1| ≤ B * ‖x‖ ∧
      ‖u.2.2‖ ≤ (4 * B * R) * δ * |u.1| ∧
      |u.2.1| ≤ ((4 * B * R) ^ 2 + 4 * ε) * δ ^ 2 * |u.1| := by
  let u := F.toFrequency.symm x
  let v := F.toFrequency.symm (unitRep x)
  obtain ⟨radial_unit, screen_unit⟩ :=
    unit_coordinate_screen_bound F hB (mul_nonneg hR hδ.le) hSmall hw hx hW
  have scale : u = ‖x‖ • v := by
    simpa only [u, v, map_smul] using
      (congrArg F.toFrequency.symm (vector_eq_norm_smul_unitRep hx)).symm
  have radial_scale : |u.1| = ‖x‖ * |v.1| := by rw [scale]; simp [abs_mul]
  have screen_scale : ‖u.2.2‖ = ‖x‖ * ‖v.2.2‖ := by rw [scale]; simp [norm_smul]
  have radial_lower : ‖x‖ ≤ 2 * |u.1| := by
    rw [radial_scale]
    linarith only [mul_le_mul_of_nonneg_left radial_unit (norm_nonneg x)]
  have radial_upper : |u.1| ≤ B * ‖x‖ := by
    calc
      _ = ‖u.1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖u‖ := norm_fst_le _
      _ ≤ ‖F.toFrequency.symm.toContinuousLinearMap‖ * ‖x‖ := F.toFrequency.symm.toContinuousLinearMap.le_opNorm x
      _ ≤ _ := mul_le_mul_of_nonneg_right hB (norm_nonneg x)
  have B_nonneg : 0 ≤ B := (norm_nonneg _).trans hB
  have screen_upper : ‖u.2.2‖ ≤ (4 * B * R) * δ * |u.1| := by
    calc
      _ = ‖x‖ * ‖v.2.2‖ := screen_scale
      _ ≤ ‖x‖ * (2 * B * (R * δ)) := mul_le_mul_of_nonneg_left screen_unit (norm_nonneg x)
      _ ≤ (2 * |u.1|) * (2 * B * (R * δ)) :=
        mul_le_mul_of_nonneg_right radial_lower (by positivity)
      _ = _ := by ring
  have quadratic_eq : quadratic m x = -(u.1 * u.2.1) + ‖u.2.2‖ ^ 2 :=
    (congrArg (quadratic m) (F.toFrequency.apply_symm_apply x).symm).trans (F.quadratic_eq u)
  have quadratic_bound : |quadratic m x| ≤ ε * δ ^ 2 * (2 * |u.1|) ^ 2 :=
    hCone.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) radial_lower 2) (by positivity))
  have product_bound : |u.1| * |u.2.1| ≤ ‖u.2.2‖ ^ 2 + |quadratic m x| := by
    have product_eq : u.1 * u.2.1 = ‖u.2.2‖ ^ 2 - quadratic m x := by
      linarith only [quadratic_eq]
    rw [← abs_mul, product_eq]
    simpa only [sub_eq_add_neg, abs_neg, abs_of_nonneg (sq_nonneg ‖u.2.2‖)] using
      abs_add_le (‖u.2.2‖ ^ (2 : ℕ)) (-quadratic m x)
  have radial_pos : 0 < |u.1| := by linarith only [radial_lower, norm_pos_iff.mpr hx]
  have null_bound : |u.2.1| ≤ ((4 * B * R) ^ 2 + 4 * ε) * δ ^ 2 * |u.1| := by
    apply (mul_le_mul_iff_right₀ radial_pos).mp
    calc
      _ ≤ ‖u.2.2‖ ^ 2 + |quadratic m x| := product_bound
      _ ≤ ((4 * B * R) * δ * |u.1|) ^ 2 + ε * δ ^ 2 * (2 * |u.1|) ^ 2 :=
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) screen_upper 2) quadratic_bound
      _ = _ := by ring
  exact ⟨radial_lower, radial_upper, screen_upper, null_bound⟩

def parabolicRescale (δ : ℝ) (u : NullFrequencyCoordinates) : NullFrequencyCoordinates :=
  (u.1, u.2.1 / δ ^ 2, δ⁻¹ • u.2.2)

theorem parabolicDilation_rescale {δ : ℝ} (hδ : δ ≠ 0) (u : NullFrequencyCoordinates) :
    parabolicDilation δ (parabolicRescale δ u) = u := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [parabolicDilation, parabolicRescale]
    rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hδ)]
  · simp [parabolicDilation, parabolicRescale, smul_smul, hδ]

/-- After rescaling, the two transverse coordinates are bounded by
fixed multiples of the radial coordinate. -/
theorem scaled_cap_coordinate_bounds {m : Form} {w x : Vec} (F : NullCapChart m w)
    {B R δ ε : ℝ} (hB : ‖F.toFrequency.symm.toContinuousLinearMap‖ ≤ B)
    (hR : 0 ≤ R) (hδ : 0 < δ) (hε : 0 ≤ ε) (hSmall : 4 * B * (R * δ) ≤ 1)
    (hw : ‖w‖ = 1) (hx : x ≠ 0)
    (hW : projectiveWedgeSq x w ≤ (R * δ) ^ 2)
    (hCone : |quadratic m x| ≤ ε * δ ^ 2 * ‖x‖ ^ 2) :
    let u := parabolicRescale δ (F.toFrequency.symm x)
    ‖x‖ ≤ 2 * |u.1| ∧ |u.1| ≤ B * ‖x‖ ∧
      ‖u.2.2‖ ≤ (4 * B * R) * |u.1| ∧
      |u.2.1| ≤ ((4 * B * R) ^ 2 + 4 * ε) * |u.1| := by
  let u := F.toFrequency.symm x
  obtain ⟨radial_lower, radial_upper, screen, null⟩ :=
    parabolic_cap_coordinate_bounds F hB hR hδ hε hSmall hw hx hW hCone
  change ‖x‖ ≤ 2 * |u.1| ∧ |u.1| ≤ B * ‖x‖ ∧
    ‖δ⁻¹ • u.2.2‖ ≤ (4 * B * R) * |u.1| ∧
    |u.2.1 / δ ^ 2| ≤ ((4 * B * R) ^ 2 + 4 * ε) * |u.1|
  refine ⟨radial_lower, radial_upper, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hδ.le), inv_mul_eq_div]
    exact (div_le_iff₀ hδ).mpr (screen.trans_eq (by ring))
  · rw [abs_div, abs_of_nonneg (sq_nonneg δ)]
    exact (div_le_iff₀ (pow_pos hδ 2)).mpr (null.trans_eq (by ring))

end AnalysisFormalization.Analysis.ProjectiveNullCaps
