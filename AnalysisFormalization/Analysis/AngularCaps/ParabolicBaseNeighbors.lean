module

public import AnalysisFormalization.Analysis.AngularCaps.ParabolicCapSupport
public import AnalysisFormalization.Analysis.AngularCaps.SmoothCapSupport

@[expose] public section

/-! # Local angular weights in the chart of a base cap -/

set_option autoImplicit false
set_option maxHeartbeats 11000000

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Set Filter Function
open scoped ContDiff Topology BigOperators

def activeAngularCenters (t : Finset Vec) (δ : ℝ) (ξ : Vec) : Finset Vec :=
  capSupportCenters t (capAngularProfile δ (3 / 4) 1) ξ

theorem angularProfile_tsupport_angle {δ : ℝ} (hδ : 0 < δ) {w ξ : Vec} (hw : w ≠ 0) (hξ : ξ ≠ 0)
    (h : ξ ∈ tsupport (capAngularProfile δ (3 / 4) 1 w)) : projectiveWedgeSq ξ w ≤ δ ^ 2 := by
  have smooth_wedge : ContinuousAt (fun x => projectiveWedgeSq x w) ξ :=
    (projectiveWedgeSq_contDiffOn_left hw).continuousOn.continuousAt
      (isOpen_puncturedFrequency.mem_nhds hξ)
  have maps : MapsTo (fun x => projectiveWedgeSq x w)
      (Function.support (capAngularProfile δ (3 / 4) 1 w)) (Iic (δ ^ 2)) := by
    intro x hx
    have strict_angle := capAngularProfile_nonzero_angle hδ (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1) (Function.mem_support.mp hx)
    simpa only [Set.mem_Iic, one_mul] using strict_angle.le
  have member := smooth_wedge.continuousWithinAt.mem_closure h maps
  rw [isClosed_Iic.closure_eq] at member
  exact Set.mem_Iic.mp member

/-- The angular mass near a frequency uses only the weights whose
topological support contains that frequency. -/
theorem capAngularMass_locally_active (t : Finset Vec) (δ : ℝ) (ξ : Vec) :
    capAngularMass t δ =ᶠ[𝓝 ξ] capAngularMass (activeAngularCenters t δ ξ) δ := by
  classical
  have weights_vanish : ∀ᶠ x in 𝓝 ξ, ∀ w ∈ t,
      ξ ∉ tsupport (capAngularProfile δ (3 / 4) 1 w) → capAngularProfile δ (3 / 4) 1 w x = 0 := by
    rw [eventually_all_finset]
    intro w _
    by_cases supported : ξ ∈ tsupport (capAngularProfile δ (3 / 4) 1 w)
    · exact Eventually.of_forall fun _ outside => (outside supported).elim
    · exact (notMem_tsupport_iff_eventuallyEq.mp supported).mono fun _ zero_weight _ => zero_weight
  filter_upwards [weights_vanish] with x hx
  unfold capAngularMass activeAngularCenters capSupportCenters
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w hw => ?_
  by_cases supported : ξ ∈ tsupport (capAngularProfile δ (3 / 4) 1 w)
  · rw [ite_eq_left supported]
  · rw [ite_eq_right supported]
    exact hx w hw supported

theorem capMultiplier_locally_active (t : Finset Vec) (m : Form) (δ η inner outer : ℝ) (w ξ : Vec) :
    capMultiplier t m δ η inner outer w =ᶠ[𝓝 ξ]
      capMultiplier (activeAngularCenters t δ ξ) m δ η inner outer w := by
  filter_upwards [capAngularMass_locally_active t δ ξ] with x mass
  by_cases at_zero : x = 0
  · simp [at_zero]
  · rw [capMultiplier_at_nonzero _ _ _ _ _ _ _ at_zero, capMultiplier_at_nonzero _ _ _ _ _ _ _ at_zero,
      capDenominator, capDenominator, mass]

private theorem norm_one_ne_zero {w : Vec} (hw : ‖w‖ = 1) : w ≠ 0 :=
  fun zero_w => by simp [zero_w] at hw

theorem activeAngularCenters_card_le {t : Finset Vec} {δ : ℝ} (hδ : 0 < δ)
    (hUnit : ∀ w ∈ t, ‖w‖ = 1) (hSep : (↑t : Set Vec).Pairwise (fun v w => δ / 4 < projectiveDist v w))
    {ξ : Vec} (hξ : ξ ≠ 0) :
    ((activeAngularCenters t δ ξ).card : ℝ) ≤ 17 ^ 4 := by
  classical
  have contained : activeAngularCenters t δ ξ ⊆ centersMeeting t (unitRep ξ) (4 * (δ / 2)) := by
    intro w hw
    simp only [activeAngularCenters, capSupportCenters, Finset.mem_filter] at hw
    have unit_w := hUnit w hw.1
    have w_ne := norm_one_ne_zero unit_w
    have angle := angularProfile_tsupport_angle hδ w_ne hξ hw.2
    have radius := projectiveDist_unitRep_le_of_wedgeSq_le hξ w_ne hδ.le angle
    rw [show unitRep w = w by simp [unitRep, unit_w]] at radius
    simp only [centersMeeting, Finset.mem_filter]
    exact ⟨hw.1, radius.trans_eq (by ring)⟩
  have separated : (↑t : Set Vec).Pairwise (fun v w => (δ / 2) / 2 < projectiveDist v w) :=
    fun _ hv _ hw distinct => by simpa only [show δ / 2 / 2 = δ / 4 by ring] using hSep hv hw distinct
  have overlap := projectiveCaps_bounded_overlap (div_pos hδ zero_lt_two) separated
    4 (by norm_num) (unitRep ξ)
  refine (Nat.cast_le.mpr (Finset.card_le_card contained)).trans ?_
  simpa only [show (4 : ℝ) * 4 + 1 = 17 by norm_num] using overlap

/-- The centers active at one frequency all have bounded scaled coordinates
in the chart of a cap covering that frequency. -/
theorem activeAngularCenter_scaled_bounds {t : Finset Vec} {m : Form} {w ξ z : Vec}
    (F : NullCapChart m w) {B δ : ℝ} (hI : ‖F.toFrequency.symm.toContinuousLinearMap‖ ≤ B)
    (hδ : 0 < δ) (hSmall : 4 * B * (4 * δ) ≤ 1)
    (ht : (↑t : Set Vec) ⊆ unitNull m) (hw : ‖w‖ = 1) (hξ : ξ ≠ 0)
    (hW : projectiveWedgeSq ξ w ≤ δ ^ 2) (hz : z ∈ activeAngularCenters t δ ξ) :
    let v := parabolicRescale δ (F.toFrequency.symm z)
    1 / 2 ≤ |v.1| ∧ |v.1| ≤ B ∧ ‖v.2.2‖ ≤ 16 * B ^ 2 ∧ |v.2.1| ≤ (16 * B) ^ 2 * B := by
  classical
  have member : z ∈ t ∧ ξ ∈ tsupport (capAngularProfile δ (3 / 4) 1 z) := by
    simpa only [activeAngularCenters, capSupportCenters, Finset.mem_filter] using hz
  have null_center := ht member.1
  have z_ne := norm_one_ne_zero null_center.1
  have angle_at_frequency := angularProfile_tsupport_angle hδ z_ne hξ member.2
  have angle_to_base := (near_wedge_slots_same_wedge_enlargement hδ hξ z_ne z_ne
    (norm_one_ne_zero hw) hW angle_at_frequency angle_at_frequency).1
  have cone_bound : |quadratic m z| ≤ (0 : ℝ) * δ ^ 2 * ‖z‖ ^ 2 := by rw [null_center.2]; simp
  obtain ⟨radial_lower, radial_upper, screen, null⟩ := scaled_cap_coordinate_bounds F hI
    (by norm_num : (0 : ℝ) ≤ 4) hδ (le_refl 0) hSmall hw z_ne angle_to_base cone_bound
  let v := parabolicRescale δ (F.toFrequency.symm z)
  have radial : |v.1| ≤ B := by simpa only [null_center.1, mul_one] using radial_upper
  have screen_bound : ‖v.2.2‖ ≤ (16 * B) * |v.1| := by convert screen using 1; ring
  have null_bound : |v.2.1| ≤ (16 * B) ^ 2 * |v.1| := by convert null using 1; ring
  have B_nonneg : 0 ≤ B := (norm_nonneg _).trans hI
  refine ⟨?_, radial, screen_bound.trans ?_, null_bound.trans (mul_le_mul_of_nonneg_left radial (sq_nonneg _))⟩
  · rw [null_center.1] at radial_lower
    linarith only [radial_lower]
  · exact (mul_le_mul_of_nonneg_left radial (by positivity : 0 ≤ 16 * B)).trans_eq (by ring)

end AnalysisFormalization.Analysis.ProjectiveNullCaps
