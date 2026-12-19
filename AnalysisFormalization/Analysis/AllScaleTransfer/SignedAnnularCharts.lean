module

public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualCapBoxExtension
public import AnalysisFormalization.Analysis.AllScaleTransfer.EndpointAngularTraceSeries

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

namespace AnalysisFormalization.A05.BoxFourier

open Set Metric AnalysisFormalization.Analysis CapFourier

abbrev CapSigns := Bool × Bool

/-- The axial coordinate measured along the selected signed direction. -/
def signedAxis (positive : Bool) (x : Frequency) : ℝ := if positive then x 0 else -(x 0)

private theorem continuous_signedAxis (positive : Bool) : Continuous (signedAxis positive) := by
  have head : Continuous (fun x : Frequency => x 0) := frequencyCoordinates.continuous.fst
  cases positive
  · exact head.neg
  · exact head

theorem signedAxis_le_abs (positive : Bool) (x : Frequency) : signedAxis positive x ≤ |x 0| := by
  cases positive
  · exact neg_le_abs _
  · exact le_abs_self _

def signedClosedAnnulus (α : ℝ) (positive : Bool) : Set Frequency :=
  {x | ((1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2) ∧ α * ‖x‖ ≤ signedAxis positive x}

def signedOpenAnnulus (α : ℝ) (positive : Bool) : Set Frequency :=
  {x | ((1 / 4 : ℝ) < ‖x‖ ∧ ‖x‖ < 3) ∧ (α / 2) * ‖x‖ < signedAxis positive x}

def signedPairK (α : ℝ) (signs : CapSigns) : Set FrequencyPair :=
  signedClosedAnnulus α signs.1 ×ˢ signedClosedAnnulus α signs.2

def signedPairV (α : ℝ) (signs : CapSigns) : Set FrequencyPair :=
  signedOpenAnnulus α signs.1 ×ˢ signedOpenAnnulus α signs.2

private theorem signedClosedAnnulus_compact (α : ℝ) (positive : Bool) :
    IsCompact (signedClosedAnnulus α positive) := by
  have closed : IsClosed (signedClosedAnnulus α positive) :=
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)).inter
      (isClosed_le (continuous_const.mul continuous_norm) (continuous_signedAxis positive))
  exact (isCompact_closedBall (0 : Frequency) 2).of_isClosed_subset closed
    (fun _ hx => mem_closedBall_zero_iff.mpr hx.1.2)

private theorem signedOpenAnnulus_open (α : ℝ) (positive : Bool) :
    IsOpen (signedOpenAnnulus α positive) := by
  change IsOpen (({x : Frequency | (1 / 4 : ℝ) < ‖x‖} ∩ {x : Frequency | ‖x‖ < 3}) ∩
    {x : Frequency | (α / 2) * ‖x‖ < signedAxis positive x})
  exact ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).inter
    (isOpen_lt (continuous_const.mul continuous_norm) (continuous_signedAxis positive))

private theorem signedClosedAnnulus_subset_open {α : ℝ} (hα : 0 < α) (positive : Bool) :
    signedClosedAnnulus α positive ⊆ signedOpenAnnulus α positive := by
  intro x hx
  have norm_pos : 0 < ‖x‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1.1
  exact ⟨⟨(by norm_num : (1 / 4 : ℝ) < 1 / 2).trans_le hx.1.1,
      hx.1.2.trans_lt (by norm_num)⟩,
    (mul_lt_mul_of_pos_right (half_lt_self hα) norm_pos).trans_le hx.2⟩

private theorem signedOpenAnnulus_subset_fixedCone (α : ℝ) (positive : Bool) :
    signedOpenAnnulus α positive ⊆ fixedConeAnnulus (1 / 4) 3 (α / 2) :=
  fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2.le.trans (signedAxis_le_abs positive x)⟩

private theorem normalized_axis_margin {x : Frequency} (hx : x ≠ 0) {α : ℝ}
    (hα : α * ‖x‖ ≤ |x 0|) : α ≤ |endpointDirection x 0| := by
  have norm_pos := norm_pos_iff.mpr hx
  change α ≤ |‖x‖⁻¹ * x 0|
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr norm_pos.le), inv_mul_eq_div]
  exact (le_div_iff₀ norm_pos).mpr hα

/-- One angular radius works for both input slots and all four sign pairs. -/
theorem exists_signed_annular_box_charts {α : ℝ} (hα : 0 < α) (hαone : α ≤ 1) :
    ∃ r R : ℝ, 0 < r ∧ r < R ∧ R < 1 ∧
      ∀ signs : CapSigns,
        IsCompact (signedPairK α signs) ∧ IsOpen (signedPairV α signs) ∧
        signedPairK α signs ⊆ signedPairV α signs ∧
        signedPairV α signs ⊆
          fixedConeAnnulus (1 / 4) 3 (α / 2) ×ˢ fixedConeAnnulus (1 / 4) 3 (α / 2) ∧
        MapsTo (normalizedPairAngles endpointTail endpointTail) (signedPairV α signs)
          (ball (0 : EndpointAngle) R ×ˢ ball (0 : EndpointAngle) R) := by
  obtain ⟨r, R, hr, hrR, hR, angular_bound⟩ :=
    exists_endpointTail_radii (half_pos hα) (by linarith only [hα, hαone] : α / 2 ≤ 1)
  have maps_angle (positive : Bool) {x : Frequency} (hx : x ∈ signedOpenAnnulus α positive) :
      endpointTail (endpointDirection x) ∈ ball (0 : EndpointAngle) R := by
    have nonzero : x ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 4).trans hx.1.1)
    have margin : (α / 2) * ‖x‖ ≤ |x 0| := hx.2.le.trans (signedAxis_le_abs positive x)
    exact mem_ball_zero_iff.mpr
      ((angular_bound _ (endpointDirection_mem_sphere nonzero)
        (normalized_axis_margin nonzero margin)).trans_lt hrR)
  refine ⟨r, R, hr, hrR, hR, fun ⟨s,t⟩ => ?_⟩
  exact ⟨(signedClosedAnnulus_compact α s).prod (signedClosedAnnulus_compact α t),
    (signedOpenAnnulus_open α s).prod (signedOpenAnnulus_open α t),
    Set.prod_mono (signedClosedAnnulus_subset_open hα s) (signedClosedAnnulus_subset_open hα t),
    Set.prod_mono (signedOpenAnnulus_subset_fixedCone α s) (signedOpenAnnulus_subset_fixedCone α t),
    fun _ h => ⟨maps_angle s h.1, maps_angle t h.2⟩⟩

private theorem existsUnique_annulus_sign {α : ℝ} (hα : 0 < α) {x : Frequency}
    (lower : (1 / 2 : ℝ) ≤ ‖x‖) (upper : ‖x‖ ≤ 2) (margin : α * ‖x‖ ≤ |x 0|) :
    ∃! sign : Bool, x ∈ signedClosedAnnulus α sign := by
  have axial_pos := mul_pos hα ((by norm_num : (0 : ℝ) < 1 / 2).trans_le lower)
  by_cases h : 0 ≤ x 0
  · rw [abs_of_nonneg h] at margin
    refine ⟨true, ⟨⟨lower, upper⟩, margin⟩, fun sign member => ?_⟩
    cases sign
    · have opposite : α * ‖x‖ ≤ -(x 0) := member.2
      exact (axial_pos.not_ge (opposite.trans (neg_nonpos.mpr h))).elim
    · rfl
  · have negative := lt_of_not_ge h
    rw [abs_of_neg negative] at margin
    refine ⟨false, ⟨⟨lower, upper⟩, margin⟩, fun sign member => ?_⟩
    cases sign
    · rfl
    · have opposite : α * ‖x‖ ≤ x 0 := member.2
      exact (axial_pos.not_ge (opposite.trans negative.le)).elim

theorem existsUnique_signedPairK {α : ℝ} (hα : 0 < α) {x y : Frequency}
    (hx : (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2) (hy : (1 / 2 : ℝ) ≤ ‖y‖ ∧ ‖y‖ ≤ 2)
    (hxa : α * ‖x‖ ≤ |x 0|) (hya : α * ‖y‖ ≤ |y 0|) :
    ∃! signs : CapSigns, (x, y) ∈ signedPairK α signs := by
  obtain ⟨s, left, unique_left⟩ := existsUnique_annulus_sign hα hx.1 hx.2 hxa
  obtain ⟨t, right, unique_right⟩ := existsUnique_annulus_sign hα hy.1 hy.2 hya
  exact ⟨(s, t), ⟨left, right⟩,
    fun signs h => Prod.ext (unique_left signs.1 h.1) (unique_right signs.2 h.2)⟩

/-- Restore the signed head of a vector from its three angular coordinates. -/
def signedChartLift (positive : Bool) (u : EndpointAngle) : Frequency :=
  WithLp.toLp 2 (Fin.cases
    (if positive then Real.sqrt (1 - ‖u‖^2) else -Real.sqrt (1 - ‖u‖^2))
    (fun i : Fin 3 => u i))

theorem endpointTail_signedChartLift (positive : Bool) (u : EndpointAngle) :
    endpointTail (signedChartLift positive u) = u := by
  ext i
  rfl

theorem signedChartLift_endpointTail (positive : Bool) {x : Frequency}
    (hSphere : x ∈ sphere (0 : Frequency) 1) (hSign : 0 < signedAxis positive x) :
    signedChartLift positive (endpointTail x) = x := by
  have head := endpointTail_head_abs hSphere
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · cases positive
    · change 0 < -(x 0) at hSign
      change -Real.sqrt (1 - ‖endpointTail x‖^2) = x 0
      rw [← head, abs_of_neg (neg_pos.mp hSign), neg_neg]
    · change 0 < x 0 at hSign
      change Real.sqrt (1 - ‖endpointTail x‖^2) = x 0
      rw [← head, abs_of_pos hSign]
  · rfl

theorem signedChartLift_unitSphere (positive : Bool) {u : EndpointAngle} (hu : ‖u‖ < 1) :
    signedChartLift positive u ∈ sphere (0 : Frequency) 1 ∧
      0 < signedAxis positive (signedChartLift positive u) := by
  have square_lt := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr hu
  have radicand_pos : 0 < 1 - ‖u‖^2 := by linarith only [square_lt]
  let x := signedChartLift positive u
  have head_sq : (x 0)^2 = 1 - ‖u‖^2 := by
    cases positive
    · change (-Real.sqrt (1 - ‖u‖^2))^2 = _
      rw [neg_sq, Real.sq_sqrt radicand_pos.le]
    · exact Real.sq_sqrt radicand_pos.le
  have squares := endpointTail_norm_sq x
  rw [endpointTail_signedChartLift positive u, head_sq] at squares
  have norm_sq : ‖x‖^2 = (1 : ℝ)^2 := by linarith only [squares]
  refine ⟨mem_sphere_zero_iff_norm.mpr ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp norm_sq), ?_⟩
  cases positive
  · change 0 < -(-Real.sqrt (1 - ‖u‖^2))
    rw [neg_neg]
    exact Real.sqrt_pos.2 radicand_pos
  · exact Real.sqrt_pos.2 radicand_pos

theorem normalized_signed_box_angles (i j : ℤ) (p q : Frequency) :
    let z := joinedInputs (((2 : ℝ)^(-i)) • p) (((2 : ℝ)^(-j)) • q)
    normalizedPairAngles endpointTail endpointTail (boxToPair z) =
      (endpointTail (endpointDirection p), endpointTail (endpointDirection q)) := by
  dsimp only
  rw [boxToPair_joined]
  change (endpointTail (endpointDirection (((2 : ℝ)^(-i)) • p)),
    endpointTail (endpointDirection (((2 : ℝ)^(-j)) • q))) = _
  rw [endpointDirection_pos_smul _ (by positivity), endpointDirection_pos_smul _ (by positivity)]

end AnalysisFormalization.A05.BoxFourier
