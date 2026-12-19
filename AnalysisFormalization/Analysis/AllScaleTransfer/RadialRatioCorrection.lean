module

public import AnalysisFormalization.Analysis.AllScaleTransfer.RadialThirdCutoff
public import AnalysisFormalization.Analysis.AngularCaps.CapFrequencyCoordinates
public import Mathlib.Data.Int.Interval

@[expose] public section

/-! # The radial correction for a physical frequency ratio -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace AnalysisFormalization.Analysis.CapFourier

open Set AnalysisFormalization.Analysis.ProjectiveNullCaps

/-- On the support of an enlarged cap, the norm of the physical frequency
is comparable to the norm in the rescaled chart, with uniform constants. -/
theorem exists_uniform_capFrequency_norm_compare (B a outer enlarged : ℝ)
    (hB : 0 < B) (ha : 0 < a) (hOut : 0 ≤ outer) (hOE : outer < enlarged) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧
      ∀ (m : Form) (w : Vec) (F : NullCapChart m w),
        ‖w‖ = 1 → ‖F.toFrequency.symm.toContinuousLinearMap‖ ≤ B →
        ∀ (δ : ℝ) (hδ : 0 < δ), 4 * B * (5 * δ) ≤ 1 →
          ∀ p : Space, capFrequencyEquiv F hδ.ne' p ∈
            tsupport (enlargedCapMultiplier m δ (a * δ ^ 2) outer enlarged w) →
            L * ‖p‖ ≤ ‖capFrequencyEquiv F hδ.ne' p‖ ∧
              ‖capFrequencyEquiv F hδ.ne' p‖ ≤ U * ‖p‖ := by
  let screenBound := 4 * B * 5
  let transverseBound := screenBound ^ 2 + 4 * (enlarged * a)
  let coordBound := max 1 (max screenBound transverseBound)
  let inverseBound := ‖frequencyCoordinates.symm.toContinuousLinearMap‖ + 1
  let forwardBound := ‖frequencyCoordinates.toContinuousLinearMap‖ + 1
  have coord_pos : 0 < coordBound := zero_lt_one.trans_le (le_max_left _ _)
  have inverse_pos : 0 < inverseBound := by dsimp only [inverseBound]; positivity
  have forward_pos : 0 < forwardBound := by dsimp only [forwardBound]; positivity
  have denom_pos : 0 < inverseBound * (coordBound * B) := mul_pos inverse_pos (mul_pos coord_pos hB)
  refine ⟨(inverseBound * (coordBound * B))⁻¹, 2 * forwardBound, inv_pos.mpr denom_pos,
    mul_pos zero_lt_two forward_pos, ?_⟩
  intro m w F unit_w inverse_F δ δ_pos small p in_support
  by_cases p_zero : p = 0
  · simp only [p_zero, map_zero, norm_zero, mul_zero, le_refl, and_self]
  let chart := capFrequencyEquiv F δ_pos.ne'
  let x := chart p
  let u := frequencyCoordinates p
  have x_ne : x ≠ 0 := fun x_zero => p_zero (chart.injective (x_zero.trans (map_zero chart).symm))
  have w_ne : w ≠ 0 := fun w_zero => by simp [w_zero] at unit_w
  have cone_pos : 0 < a * δ ^ 2 := mul_pos ha (pow_pos δ_pos 2)
  have enlarged_nonneg : 0 ≤ enlarged * a := mul_nonneg (hOut.trans hOE.le) ha.le
  obtain ⟨angle, cone⟩ := enlargedCapMultiplier_tsupport_bounds δ_pos cone_pos hOut hOE w_ne x_ne in_support
  have cone_bound : |quadratic m x| ≤ (enlarged * a) * δ ^ 2 * ‖x‖ ^ 2 := by
    simpa only [mul_assoc] using cone
  have bounds := scaled_cap_coordinate_bounds F inverse_F (show (0 : ℝ) ≤ 5 by norm_num)
    δ_pos enlarged_nonneg small unit_w x_ne angle cone_bound
  have recover : parabolicRescale δ (F.toFrequency.symm x) = u := by
    change parabolicRescale δ (F.toFrequency.symm (capFrequencyEquiv F δ_pos.ne' p)) = u
    rw [capFrequencyEquiv_apply]
    exact chartScaledFrequency_rescale F δ_pos.ne' u
  dsimp only at bounds
  rw [recover] at bounds
  obtain ⟨physical_le, radial_le, screen_le, transverse_le⟩ := bounds
  have norm_u : ‖u‖ ≤ coordBound * |u.1| := by
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have dominated (c : ℝ) (hc : c ≤ coordBound) : c * |u.1| ≤ coordBound * |u.1| :=
      mul_le_mul_of_nonneg_right hc (abs_nonneg u.1)
    exact max_le
      (by simpa only [one_mul] using dominated 1 (le_max_left _ _))
      (max_le
        (transverse_le.trans (dominated transverseBound ((le_max_right _ _).trans (le_max_right _ _))))
        (screen_le.trans (dominated screenBound ((le_max_left _ _).trans (le_max_right _ _)))))
  have radial_norm : |u.1| ≤ ‖u‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact le_max_left _ _
  have norm_p : ‖p‖ ≤ inverseBound * ‖u‖ := calc
    _ = ‖frequencyCoordinates.symm u‖ := by simp only [u, frequencyCoordinates.symm_apply_apply]
    _ ≤ ‖frequencyCoordinates.symm.toContinuousLinearMap‖ * ‖u‖ :=
      frequencyCoordinates.symm.toContinuousLinearMap.le_opNorm u
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  constructor
  · change (inverseBound * (coordBound * B))⁻¹ * ‖p‖ ≤ ‖x‖
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ denom_pos).mpr
    calc
      _ ≤ inverseBound * ‖u‖ := norm_p
      _ ≤ inverseBound * (coordBound * |u.1|) := mul_le_mul_of_nonneg_left norm_u inverse_pos.le
      _ ≤ inverseBound * (coordBound * (B * ‖x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left radial_le coord_pos.le) inverse_pos.le
      _ = _ := by ring
  · change ‖x‖ ≤ (2 * forwardBound) * ‖p‖
    calc
      _ ≤ 2 * |u.1| := physical_le
      _ ≤ 2 * ‖u‖ := mul_le_mul_of_nonneg_left radial_norm zero_le_two
      _ ≤ 2 * (‖frequencyCoordinates.toContinuousLinearMap‖ * ‖p‖) :=
        mul_le_mul_of_nonneg_left (frequencyCoordinates.toContinuousLinearMap.le_opNorm p) zero_le_two
      _ ≤ 2 * (forwardBound * ‖p‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg p)) zero_le_two
      _ = _ := (mul_assoc _ _ _).symm

theorem physical_ratio_compare_of_uniform_norms (A : Space ≃L[ℝ] Space)
    {L U : ℝ} (hL : 0 < L) (hU : 0 < U) {p q : Space} (hq : 0 < ‖q‖)
    (hpComp : L * ‖p‖ ≤ ‖A p‖ ∧ ‖A p‖ ≤ U * ‖p‖)
    (hqComp : L * ‖q‖ ≤ ‖A q‖ ∧ ‖A q‖ ≤ U * ‖q‖) :
    (L / U) * (‖p‖ / ‖q‖) ≤ ‖A p‖ / ‖A q‖ ∧ ‖A p‖ / ‖A q‖ ≤ (U / L) * (‖p‖ / ‖q‖) := by
  have denominator_pos : 0 < ‖A q‖ := (mul_pos hL hq).trans_le hqComp.1
  exact ⟨by
    rw [div_mul_div_comm]
    exact div_le_div₀ (norm_nonneg _) hpComp.1 denominator_pos hqComp.2,
    by
      rw [div_mul_div_comm]
      exact div_le_div₀ (mul_nonneg hU.le (norm_nonneg _)) hpComp.2 (mul_pos hL hq) hqComp.1⟩

/-- The common radial scale cancels in the transformed ratio. -/
theorem physical_ratio_scaled (A : Space ≃L[ℝ] Space) {r : ℝ} (hr : 0 < r)
    (s : ℕ) (p q : Space) (hq : q ≠ 0) :
    ‖A ((r / (2 : ℝ) ^ s) • p)‖ / ‖A (r • q)‖ =
      (1 / (2 : ℝ) ^ s) * (‖A p‖ / ‖A q‖) := by
  have denominator_ne : ‖A q‖ ≠ 0 := norm_ne_zero_iff.mpr
    (fun Aq_zero => hq (A.injective (Aq_zero.trans (map_zero A).symm)))
  rw [map_smul, map_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (div_nonneg hr.le (by positivity)), Real.norm_of_nonneg hr.le]
  field_simp [hr.ne', denominator_ne]

private theorem ratioCutoffCorrection_bounds {χ : ℝ → ℝ} {a b ℓ u r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hOne : ∀ t, 0 ≤ t → t ≤ ℓ → χ t = 1) (hZero : ∀ t, u ≤ t → χ t = 0)
    (C : ℕ) (hgap : 4 * b / (2 : ℝ) ^ C ≤ ℓ) {p q : Space} {ρ : ℝ}
    (hq : r / 2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2 * r)
    (hlo : a * (‖p‖ / ‖q‖) ≤ ρ) (hhi : ρ ≤ b * (‖p‖ / ‖q‖)) :
    (radialLowCutoff (r / (2 : ℝ) ^ C) p ≠ 0 → χ ρ = 1) ∧
    (‖p‖ ≤ r / (2 : ℝ) ^ C → χ ρ = 1 ∧ radialLowCutoff (r / (2 : ℝ) ^ C) p = 1) ∧
    (χ ρ - radialLowCutoff (r / (2 : ℝ) ^ C) p ≠ 0 →
      a / (2 * (2 : ℝ) ^ C) < ρ ∧ ρ < u ∧
        r / (2 : ℝ) ^ C < ‖p‖ ∧ ‖p‖ < (2 * u / a) * r) := by
  let P := (2 : ℝ) ^ C
  have P_pos : 0 < P := by dsimp only [P]; positivity
  have radius_pos : 0 < r / P := div_pos hr P_pos
  have q_pos : 0 < ‖q‖ := (by positivity : 0 < r / 2).trans_le hq.1
  have ratio_nonneg : 0 ≤ ρ := (mul_nonneg ha.le (div_nonneg (norm_nonneg _) q_pos.le)).trans hlo
  have plateau (nonzero : radialLowCutoff (r / P) p ≠ 0) : χ ρ = 1 := by
    have p_upper : ‖p‖ < 2 * (r / P) :=
      lt_of_not_ge (fun ge => nonzero (radialLowCutoff_eq_zero radius_pos ge))
    have ratio_upper : ‖p‖ / ‖q‖ ≤ 4 / P := (div_le_iff₀ q_pos).mpr (calc
      _ ≤ 2 * (r / P) := p_upper.le
      _ = (4 / P) * (r / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq.1 (by positivity))
    apply hOne ρ ratio_nonneg
    calc
      _ ≤ b * (‖p‖ / ‖q‖) := hhi
      _ ≤ b * (4 / P) := mul_le_mul_of_nonneg_left ratio_upper hb.le
      _ = 4 * b / P := by ring
      _ ≤ ℓ := hgap
  have both_plateaus (p_small : ‖p‖ ≤ r / P) :
      χ ρ = 1 ∧ radialLowCutoff (r / P) p = 1 := by
    have low_one := radialLowCutoff_eq_one radius_pos p_small
    exact ⟨plateau (by rw [low_one]; exact one_ne_zero), low_one⟩
  refine ⟨plateau, both_plateaus, ?_⟩
  intro correction_nonzero
  change χ ρ - radialLowCutoff (r / P) p ≠ 0 at correction_nonzero
  have p_lower : r / P < ‖p‖ := by
    by_contra! p_small
    obtain ⟨ratio_one, low_one⟩ := both_plateaus p_small
    exact correction_nonzero (by rw [ratio_one, low_one, sub_self])
  have ratio_upper : ρ < u := by
    by_contra! large
    have ratio_zero := hZero ρ large
    by_cases low_zero : radialLowCutoff (r / P) p = 0
    · exact correction_nonzero (by rw [ratio_zero, low_zero, sub_self])
    · exact one_ne_zero ((plateau low_zero).symm.trans ratio_zero)
  have quotient_lower : 1 / (2 * P) < ‖p‖ / ‖q‖ := (lt_div_iff₀ q_pos).mpr (calc
    _ ≤ (1 / (2 * P)) * (2 * r) := mul_le_mul_of_nonneg_left hq.2 (by positivity)
    _ = r / P := by field_simp
    _ < _ := p_lower)
  have ratio_lower : a / (2 * P) < ρ := by
    simpa only [mul_one_div] using (mul_lt_mul_of_pos_left quotient_lower ha).trans_le hlo
  have quotient_upper : ‖p‖ / ‖q‖ < u / a := by
    apply (lt_div_iff₀ ha).mpr
    rw [mul_comm]
    exact hlo.trans_lt ratio_upper
  refine ⟨ratio_lower, ratio_upper, p_lower, ?_⟩
  calc
    _ < (u / a) * ‖q‖ := (div_lt_iff₀ q_pos).mp quotient_upper
    _ ≤ (u / a) * (2 * r) := mul_le_mul_of_nonneg_left hq.2 (div_nonneg (ratio_nonneg.trans ratio_upper.le) ha.le)
    _ = _ := by ring

private theorem relative_shift_in_interval {r M : ℝ} (hr : 0 < r)
    {C H : ℕ} (hH : 2 * M < (2 : ℝ) ^ H) {p : Space}
    (hpL : r / (2 : ℝ) ^ C < ‖p‖) (hpU : ‖p‖ < M * r) {k : ℤ}
    (hk : radialAnnularCutoff ((2 : ℝ) ^ k * r) p ≠ 0) :
    k ∈ Finset.Icc (-((C : ℤ) + 1)) (H : ℤ) := by
  obtain ⟨ring_inner, ring_outer⟩ := radialAnnularCutoff_nonzero (by positivity) hk
  have lower : (2 : ℝ) ^ (-((C : ℤ) + 1)) < (2 : ℝ) ^ k := by
    rw [zpow_neg, show (C : ℤ) + 1 = ((C + 1 : ℕ) : ℤ) by norm_cast, zpow_natCast,
      pow_succ', ← one_div]
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * r)).mp
    calc
      _ = r / (2 : ℝ) ^ C := by field_simp
      _ < ‖p‖ := hpL
      _ < _ := ring_outer.trans_eq (by ring)
  have upper : (2 : ℝ) ^ k < (2 : ℝ) ^ (H : ℤ) := by
    rw [zpow_natCast]
    apply lt_trans _ hH
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < r / 2)).mp
    calc
      _ = ((2 : ℝ) ^ k * r) / 2 := by ring
      _ < ‖p‖ := ring_inner
      _ < M * r := hpU
      _ = _ := by ring
  have monotone {i j : ℤ} : (2 : ℝ) ^ i < (2 : ℝ) ^ j ↔ i < j :=
    zpow_lt_zpow_iff_right₀ (show (1 : ℝ) < 2 by norm_num)
  exact Finset.mem_Icc.mpr ⟨(monotone.mp lower).le, (monotone.mp upper).le⟩

/-- One fixed finite set of relative radial shifts suffices for every
high scale in the support of the correction. -/
theorem exists_radialRatioCorrection_finiteShifts {χ : ℝ → ℝ} {a b ℓ u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hℓ : 0 < ℓ)
    (hOne : ∀ t, 0 ≤ t → t ≤ ℓ → χ t = 1) (hZero : ∀ t, u ≤ t → χ t = 0) :
    ∃ C H : ℕ, 3 ≤ C ∧ 4 * b / (2 : ℝ) ^ C ≤ ℓ ∧
      ∀ (r : ℝ), 0 < r → ∀ (p q : Space) (ρ : ℝ), r / 2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2 * r →
        a * (‖p‖ / ‖q‖) ≤ ρ → ρ ≤ b * (‖p‖ / ‖q‖) →
        (radialLowCutoff (r / (2 : ℝ) ^ C) p ≠ 0 → χ ρ = 1) ∧
        (‖p‖ ≤ r / (2 : ℝ) ^ C → χ ρ = 1 ∧ radialLowCutoff (r / (2 : ℝ) ^ C) p = 1) ∧
        (χ ρ - radialLowCutoff (r / (2 : ℝ) ^ C) p ≠ 0 →
          a / (2 * (2 : ℝ) ^ C) < ρ ∧ ρ < u ∧
          ∀ k : ℤ, radialAnnularCutoff ((2 : ℝ) ^ k * r) p ≠ 0 →
            k ∈ Finset.Icc (-((C : ℤ) + 1)) (H : ℤ)) := by
  have base_gt_one : (1 : ℝ) < 2 := by norm_num
  obtain ⟨n, n_large⟩ := pow_unbounded_of_one_lt (4 * b / ℓ) base_gt_one
  let C := max 3 n
  have base_pos : 0 < (2 : ℝ) ^ C := by positivity
  have low_scale : 4 * b / (2 : ℝ) ^ C ≤ ℓ := by
    apply (div_le_iff₀ base_pos).mpr
    have large := n_large.le.trans (pow_le_pow_right₀ base_gt_one.le (le_max_right 3 n))
    simpa only [mul_comm] using (div_le_iff₀ hℓ).mp large
  obtain ⟨H, H_large⟩ := pow_unbounded_of_one_lt (2 * (2 * u / a)) base_gt_one
  refine ⟨C, H, le_max_left _ _, low_scale, ?_⟩
  intro r hr p q ρ q_bounds lo hi
  obtain ⟨plateau, both_plateaus, correction_bounds⟩ :=
    ratioCutoffCorrection_bounds ha hb hr hOne hZero C low_scale q_bounds lo hi
  refine ⟨plateau, both_plateaus, ?_⟩
  intro correction_nonzero
  obtain ⟨ratio_lo, ratio_hi, p_lo, p_hi⟩ := correction_bounds correction_nonzero
  exact ⟨ratio_lo, ratio_hi, fun _ nonzero => relative_shift_in_interval hr H_large p_lo p_hi nonzero⟩

end AnalysisFormalization.Analysis.CapFourier
