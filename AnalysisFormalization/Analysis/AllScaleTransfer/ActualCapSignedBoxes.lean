module

public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualCapAxial
public import AnalysisFormalization.Analysis.AllScaleTransfer.SignedAnnularCharts

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3400000

noncomputable section

namespace AnalysisFormalization.A05.BoxFourier

open Set Metric AnalysisFormalization.Analysis CapFourier ProjectiveNullCaps

/-- The enlarged-cap supports and radial windows put each pair into a unique signed box. -/
theorem exists_actual_cap_signed_annular_boxes (B tube outer enlarged : ℝ)
    (hB : 0 < B) (hTube : 0 < tube) (hOut : 0 ≤ outer) (hOE : outer < enlarged) :
    ∃ α r R : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < r ∧ r < R ∧ R < 1 ∧
      (∀ signs : CapSigns,
        IsCompact (signedPairK α signs) ∧ IsOpen (signedPairV α signs) ∧
        signedPairK α signs ⊆ signedPairV α signs ∧
        signedPairV α signs ⊆
          fixedConeAnnulus (1 / 4) 3 (α / 2) ×ˢ fixedConeAnnulus (1 / 4) 3 (α / 2) ∧
        MapsTo (normalizedPairAngles endpointTail endpointTail) (signedPairV α signs)
          (ball (0 : EndpointAngle) R ×ˢ ball (0 : EndpointAngle) R)) ∧
      ∀ (m : Form) (w : Vec) (F : NullCapChart m w),
        ‖w‖ = 1 → ‖F.toFrequency.symm.toContinuousLinearMap‖ ≤ B →
        ∀ (δ : ℝ) (hδ : 0 < δ), 4 * B * (5 * δ) ≤ 1 →
          let A := capFrequencyEquiv F hδ.ne'
          let P := tsupport (enlargedCapMultiplier m δ (tube * δ^2) outer enlarged w)
          ∀ (i j : ℤ) (p q : Frequency), integerRadialWindow i p ≠ 0 →
            integerRadialWindow j q ≠ 0 → A p ∈ P → A q ∈ P →
            let ζ := ((2 : ℝ)^(-i)) • p
            let υ := ((2 : ℝ)^(-j)) • q
            ∃! signs : CapSigns, boxToPair (joinedInputs ζ υ) ∈ signedPairK α signs := by
  obtain ⟨α, α_pos, α_le, axial_margin⟩ :=
    exists_enlarged_cap_support_axial_margin B tube outer enlarged hB hTube hOut hOE
  obtain ⟨r, R, r_pos, r_lt_R, R_lt_one, charts⟩ := exists_signed_annular_box_charts α_pos α_le
  refine ⟨α, r, R, α_pos, α_le, r_pos, r_lt_R, R_lt_one, charts, ?_⟩
  intro m w F hw bound δ hδ small A P i j p q p_window q_window p_cap q_cap ζ υ
  rw [boxToPair_joined]
  obtain ⟨p_radial, p_scaled_cap⟩ :=
    normalized_integer_annular_cap_support F hδ.ne' tube outer enlarged i p p_window p_cap
  obtain ⟨q_radial, q_scaled_cap⟩ :=
    normalized_integer_annular_cap_support F hδ.ne' tube outer enlarged j q q_window q_cap
  exact existsUnique_signedPairK α_pos ⟨p_radial.1.le, p_radial.2.le⟩ ⟨q_radial.1.le, q_radial.2.le⟩
    (axial_margin m w F hw bound δ hδ small ζ p_scaled_cap)
    (axial_margin m w F hw bound δ hδ small υ q_scaled_cap)

private theorem chartLift_of_annular_membership {α : ℝ} (hα : 0 < α)
    {sign : Bool} {x : Frequency} (hx : x ∈ signedClosedAnnulus α sign) :
    signedChartLift sign (endpointTail (endpointDirection x)) = endpointDirection x := by
  have norm_pos : 0 < ‖x‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1.1
  apply signedChartLift_endpointTail sign (endpointDirection_mem_sphere (norm_pos_iff.mp norm_pos))
  have sign_pos : 0 < signedAxis sign x := (mul_pos hα norm_pos).trans_le hx.2
  have scaled : signedAxis sign (endpointDirection x) = ‖x‖⁻¹ * signedAxis sign x := by
    cases sign
    · change -(‖x‖⁻¹ * x 0) = ‖x‖⁻¹ * -(x 0)
      exact (mul_neg _ _).symm
    · rfl
  rw [scaled]
  exact mul_pos (inv_pos.mpr norm_pos) sign_pos

theorem actual_directions_of_signed_annular_box {α : ℝ} (hα : 0 < α)
    {signs : CapSigns} (i j : ℤ) (p q : Frequency)
    (hK : boxToPair (joinedInputs (((2 : ℝ)^(-i)) • p) (((2 : ℝ)^(-j)) • q)) ∈ signedPairK α signs) :
    let xy := normalizedPairAngles endpointTail endpointTail
      (boxToPair (joinedInputs (((2 : ℝ)^(-i)) • p) (((2 : ℝ)^(-j)) • q)))
    (signedChartLift signs.1 xy.1, signedChartLift signs.2 xy.2) =
      (endpointDirection p, endpointDirection q) := by
  dsimp only
  rw [normalized_signed_box_angles i j p q]
  rw [boxToPair_joined] at hK
  have left := chartLift_of_annular_membership hα hK.1
  have right := chartLift_of_annular_membership hα hK.2
  rw [endpointDirection_pos_smul _ (by positivity)] at left right
  exact Prod.ext left right

/-- The dyadic box gives the original ratio in the selected angular symbol. -/
theorem actual_signed_box_remainder_at_dyadic
    (A : Frequency ≃L[ℝ] Frequency) (M : CapSigns → LowRatio.Point → ℂ) (χ₀ : ℝ → ℝ)
    (signs : CapSigns) (j : ℤ) (s : ℕ) (p q : Frequency) (hq : q ≠ 0) :
    let ζ := ((2 : ℝ)^(-(j - (s : ℤ)))) • p
    let υ := ((2 : ℝ)^(-j)) • q
    let z := joinedInputs ζ υ
    let ρ := ‖A p‖ / ‖A q‖
    normalizedGapRemainder A (normalizedPairAngles endpointTail endpointTail ∘ boxToPair)
      (M signs) χ₀ s z =
      ρ • LowRatio.remainder (M signs) χ₀
        ((endpointTail (endpointDirection p), endpointTail (endpointDirection q)), ρ) := by
  intro ζ υ z ρ
  have scale_back (k : ℤ) (x : Frequency) : ((2 : ℝ)^k) • (((2 : ℝ)^(-k)) • x) = x := by
    rw [smul_smul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, one_smul]
  have ζ_value : ((2 : ℝ)^(j - (s : ℤ))) • ζ = p := scale_back _ _
  have υ_value : ((2 : ℝ)^j) • υ = q := scale_back _ _
  have υ_ne : υ ≠ 0 := smul_ne_zero (by positivity) hq
  have physical := normalizedGapRemainder_eq_physical A
    (normalizedPairAngles endpointTail endpointTail ∘ boxToPair) (M signs) χ₀ j s ζ υ υ_ne
  dsimp only at physical
  rw [ζ_value, υ_value] at physical
  change normalizedGapRemainder A (normalizedPairAngles endpointTail endpointTail ∘ boxToPair)
    (M signs) χ₀ s (joinedInputs ζ υ) = _
  rw [physical, Function.comp_def]
  change _ • LowRatio.remainder (M signs) χ₀
    (normalizedPairAngles endpointTail endpointTail
      (boxToPair (joinedInputs (((2 : ℝ)^(-(j - (s : ℤ)))) • p) (((2 : ℝ)^(-j)) • q))), _) = _
  rw [normalized_signed_box_angles (j - (s : ℤ)) j p q]

end AnalysisFormalization.A05.BoxFourier
