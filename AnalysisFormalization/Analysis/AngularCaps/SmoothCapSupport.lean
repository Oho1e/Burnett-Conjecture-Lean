module

public import AnalysisFormalization.Analysis.AngularCaps.SmoothCapSymbols

@[expose] public section

/-! # Support of the smooth cap multipliers -/

set_option autoImplicit false
set_option maxHeartbeats 7000000

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Set Finset Function
open scoped ContDiff

theorem capMultiplier_nonzero_bounds {t : Finset Vec} {m : Form} {δ η inner outer : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hIn : 0 ≤ inner) (hIO : inner < outer) {w ξ : Vec}
    (h : capMultiplier t m δ η inner outer w ξ ≠ 0) :
    ξ ≠ 0 ∧ projectiveWedgeSq ξ w < δ ^ 2 ∧ |quadratic m ξ| < outer * η * ‖ξ‖ ^ 2 := by
  have nonzero : ξ ≠ 0 := fun atZero => h (by simp [atZero])
  rw [capMultiplier_at_nonzero _ _ _ _ _ _ _ nonzero] at h
  obtain ⟨cone_ne, quotient_ne⟩ := mul_ne_zero_iff.mp h
  have angle_ne : capAngularProfile δ (3 / 4) 1 w ξ ≠ 0 :=
    fun zero_angle => quotient_ne (by rw [zero_angle, zero_div])
  refine ⟨nonzero, ?_, thinConeProfile_nonzero_cone hη hIn hIO nonzero cone_ne⟩
  simpa only [one_mul] using capAngularProfile_nonzero_angle hδ
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1) angle_ne

theorem enlargedCapMultiplier_nonzero_bounds {m : Form} {δ η outer enlarged : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hOut : 0 ≤ outer) (hOE : outer < enlarged) {w ξ : Vec}
    (h : enlargedCapMultiplier m δ η outer enlarged w ξ ≠ 0) :
    ξ ≠ 0 ∧ projectiveWedgeSq ξ w < (5 * δ) ^ 2 ∧ |quadratic m ξ| < enlarged * η * ‖ξ‖ ^ 2 := by
  have nonzero : ξ ≠ 0 := fun atZero => h (by simp [atZero])
  rw [enlargedCapMultiplier_at_nonzero _ _ _ _ _ _ nonzero] at h
  obtain ⟨cone_ne, angle_ne⟩ := mul_ne_zero_iff.mp h
  exact ⟨nonzero, capAngularProfile_nonzero_angle hδ (by norm_num : (0 : ℝ) ≤ 4)
    (by norm_num : (4 : ℝ) < 5) angle_ne,
    thinConeProfile_nonzero_cone hη hOut hOE nonzero cone_ne⟩

private theorem cap_closed_bounds {σ : Vec → ℝ} {m : Form} {η outer radius : ℝ} {w ξ : Vec}
    (hw : w ≠ 0) (hξ : ξ ≠ 0) (hSupp : ξ ∈ tsupport σ)
    (bound : ∀ x, σ x ≠ 0 →
      projectiveWedgeSq x w ≤ radius ^ 2 ∧ |quadratic m x| ≤ outer * η * ‖x‖ ^ 2) :
    projectiveWedgeSq ξ w ≤ radius ^ 2 ∧ |quadratic m ξ| ≤ outer * η * ‖ξ‖ ^ 2 := by
  have extend_bound {f : Vec → ℝ} {b : ℝ} (continuous_f : ContinuousAt f ξ)
      (pointwise : ∀ x, σ x ≠ 0 → f x ≤ b) : f ξ ≤ b := by
    have maps : MapsTo f (support σ) (Iic b) := fun x hx => pointwise x hx
    have member := continuous_f.continuousWithinAt.mem_closure hSupp maps
    simpa only [isClosed_Iic.closure_eq, Set.mem_Iic] using member
  have continuous_wedge : ContinuousAt (fun x => projectiveWedgeSq x w) ξ :=
    (projectiveWedgeSq_contDiffOn_left hw).continuousOn.continuousAt
      (isOpen_puncturedFrequency.mem_nhds hξ)
  have continuous_defect : Continuous (fun x : Vec => |quadratic m x| - outer * η * ‖x‖ ^ 2) :=
    (quadratic_contDiff m).continuous.abs.sub (continuous_const.mul (continuous_norm.pow 2))
  exact ⟨extend_bound continuous_wedge (fun x hx => (bound x hx).1),
    sub_nonpos.mp (extend_bound continuous_defect.continuousAt (fun x hx => sub_nonpos.mpr (bound x hx).2))⟩

theorem capMultiplier_tsupport_bounds {t : Finset Vec} {m : Form} {δ η inner outer : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hIn : 0 ≤ inner) (hIO : inner < outer) {w ξ : Vec}
    (hw : w ≠ 0) (hξ : ξ ≠ 0) (hSupp : ξ ∈ tsupport (capMultiplier t m δ η inner outer w)) :
    projectiveWedgeSq ξ w ≤ δ ^ 2 ∧ |quadratic m ξ| ≤ outer * η * ‖ξ‖ ^ 2 := by
  apply cap_closed_bounds hw hξ hSupp
  intro x hx
  obtain ⟨_, angle, cone⟩ := capMultiplier_nonzero_bounds hδ hη hIn hIO hx
  exact ⟨angle.le, cone.le⟩

theorem enlargedCapMultiplier_tsupport_bounds {m : Form} {δ η outer enlarged : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hOut : 0 ≤ outer) (hOE : outer < enlarged) {w ξ : Vec}
    (hw : w ≠ 0) (hξ : ξ ≠ 0) (hSupp : ξ ∈ tsupport (enlargedCapMultiplier m δ η outer enlarged w)) :
    projectiveWedgeSq ξ w ≤ (5 * δ) ^ 2 ∧ |quadratic m ξ| ≤ enlarged * η * ‖ξ‖ ^ 2 := by
  apply cap_closed_bounds hw hξ hSupp
  intro x hx
  obtain ⟨_, angle, cone⟩ := enlargedCapMultiplier_nonzero_bounds hδ hη hOut hOE hx
  exact ⟨angle.le, cone.le⟩

theorem enlargedCapMultiplier_eq_one_on_capSupport {t : Finset Vec} {m : Form}
    {δ η inner outer enlarged : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hIn : 0 ≤ inner)
    (hIO : inner < outer) (hOE : outer < enlarged) {w ξ : Vec} (hw : w ≠ 0) (hξ : ξ ≠ 0)
    (hSupp : ξ ∈ tsupport (capMultiplier t m δ η inner outer w)) :
    enlargedCapMultiplier m δ η outer enlarged w ξ = 1 := by
  obtain ⟨angle, cone⟩ := capMultiplier_tsupport_bounds hδ hη hIn hIO hw hξ hSupp
  have radius : δ ^ 2 ≤ (4 * δ) ^ 2 := pow_le_pow_left₀ hδ.le (by linarith) 2
  exact enlargedCapMultiplier_eq_one m hδ hη (hIn.trans hIO.le) hOE hξ (angle.trans radius) cone

/-- The enlarged multiplier evaluates to one in all three near-frequency slots. -/
theorem enlargedCapMultiplier_eq_one_on_three_nearSlots {t : Finset Vec} {m : Form}
    {δ η inner outer enlarged : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hIn : 0 ≤ inner)
    (hIO : inner < outer) (hOE : outer < enlarged) {w p q r : Vec}
    (hw : w ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hCap : p ∈ tsupport (capMultiplier t m δ η inner outer w))
    (hPQ : projectiveWedgeSq p q ≤ δ ^ 2) (hPR : projectiveWedgeSq p r ≤ δ ^ 2)
    (hQ : |quadratic m q| ≤ outer * η * ‖q‖ ^ 2) (hR : |quadratic m r| ≤ outer * η * ‖r‖ ^ 2) :
    enlargedCapMultiplier m δ η outer enlarged w p = 1 ∧
      enlargedCapMultiplier m δ η outer enlarged w q = 1 ∧
      enlargedCapMultiplier m δ η outer enlarged w r = 1 := by
  have angle := (capMultiplier_tsupport_bounds hδ hη hIn hIO hw hp hCap).1
  obtain ⟨angle_q, angle_r⟩ := near_wedge_slots_same_wedge_enlargement hδ hp hq hr hw angle hPQ hPR
  have hOut := hIn.trans hIO.le
  exact ⟨enlargedCapMultiplier_eq_one_on_capSupport hδ hη hIn hIO hOE hw hp hCap,
    enlargedCapMultiplier_eq_one m hδ hη hOut hOE hq angle_q hQ,
    enlargedCapMultiplier_eq_one m hδ hη hOut hOE hr angle_r hR⟩

/-- Cap labels whose topological support contains the given frequency. -/
def capSupportCenters (t : Finset Vec) (σ : Vec → Vec → ℝ) (ξ : Vec) : Finset Vec := by
  classical
  exact t.filter fun w => ξ ∈ tsupport (σ w)

theorem capSupportCenters_card_le_wedge {t : Finset Vec} {σ : Vec → Vec → ℝ} {ξ : Vec} {radius : ℝ}
    (h : ∀ w ∈ t, ξ ∈ tsupport (σ w) → projectiveWedgeSq ξ w ≤ radius ^ 2) :
    ((capSupportCenters t σ ξ).card : ℝ) ≤ ((wedgeCentersMeeting t ξ radius).card : ℝ) := by
  classical
  apply Nat.cast_le.mpr
  refine Finset.card_le_card fun w hw => ?_
  simp only [capSupportCenters, Finset.mem_filter] at hw
  simp only [wedgeCentersMeeting, Finset.mem_filter]
  exact ⟨hw.1, h w hw.1 hw.2⟩

end AnalysisFormalization.Analysis.ProjectiveNullCaps
