module

public import AnalysisFormalization.Analysis.AllScaleTransfer.RadianLowGapAssembly
public import AnalysisFormalization.Analysis.AllScaleTransfer.RadianRadialBoxGapBound

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace AnalysisFormalization.A05

open Filter MeasureTheory Metric
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A05.BoxFourier
open AnalysisFormalization.Analysis.CapFourier (radianTrilinearForm radianTrilinearWeight
  radialAnnularCutoff_nonzero thickProductCutoff thickProductCutoff_eq_one)
open scoped ContDiff ENNReal

private theorem tau_pos : 0 < tau := mul_pos (by norm_num) Real.pi_pos

private theorem remove_tau_at_scale (r : ℝ) (p : E) :
    (r * tau) • (tau⁻¹ • p) = r • p := by
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ tau_pos.ne', mul_one]

/-- The two integer annuli and thick third cutoff appear at their actual
radian-frequency scales. -/
theorem radianBoxBlock_eq_integer_radial_cutoffs (s : ℕ) (j : ℤ)
    (G : BoxSpace → ℂ) (p : Joint) :
    radianBoxBlock endpointHighProfile endpointHighProfile endpointThickProfile
        ((2 : ℝ)^(-j) * ((2 : ℝ)^s * tau)) ((2 : ℝ)^(-j) * tau)
        ((2 : ℝ)^(-j) * tau) G p =
      G (joinedInputs (((2 : ℝ)^(-(j - (s : ℤ)))) • p.1) (((2 : ℝ)^(-j)) • p.2)) *
        ((integerRadialWindow (j - (s : ℤ)) p.1 : ℂ) * (integerRadialWindow j p.2 : ℂ) *
          (thickProductCutoff ((2 : ℝ)^j) (-(p.1+p.2)) : ℂ)) := by
  have exp_eq : -j + (s : ℤ) = -(j - (s : ℤ)) := by omega
  have low_scale : (2 : ℝ)^(-j) * ((2 : ℝ)^s * tau) = (2 : ℝ)^(-(j - (s : ℤ))) * tau := by
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), exp_eq]
  have third :
      endpointThickProfile ((2 : ℝ)^(-j) • (-(p.1 + p.2))) =
        (thickProductCutoff ((2 : ℝ)^j) (-(p.1 + p.2)) : ℂ) := by
    have h := (endpoint_profiles_at_radian_frequency ((2 : ℝ)^j) 0 (-(p.1 + p.2))).2.2
    change endpointThickProfile ((tau * ((2 : ℝ)^j)⁻¹) • (tau⁻¹ • (-(p.1 + p.2)))) = _ at h
    rw [mul_comm tau, remove_tau_at_scale] at h
    simpa only [zpow_neg] using h
  simp only [radianBoxBlock, low_scale, ← smul_add, ← smul_neg, remove_tau_at_scale,
    third, endpointHighProfile_eq_integerRadialWindow]

private theorem thirdWindow_one (j : ℤ) (p : Joint) (hp : ‖p.1‖ ≤ (1/4 : ℝ) * ‖p.2‖)
    (hq : integerRadialWindow j p.2 ≠ 0) :
    thickProductCutoff ((2 : ℝ)^j) (-(p.1+p.2)) = 1 := by
  have scale_pos : 0 < (2 : ℝ)^j := by positivity
  obtain ⟨lower, upper⟩ := radialAnnularCutoff_nonzero scale_pos hq
  have triangle := norm_add_le p.1 p.2
  have reverse : ‖p.2‖ ≤ ‖p.1 + p.2‖ + ‖p.1‖ := by
    have cancel : p.1 + p.2 - p.1 = p.2 := by abel
    simpa only [cancel] using norm_sub_le (p.1 + p.2) p.1
  apply thickProductCutoff_eq_one scale_pos
  · rw [norm_neg]
    linarith only [scale_pos, lower, hp, reverse]
  · rw [norm_neg]
    linarith only [scale_pos, upper, hp, triangle]

/-- The source symbol and box profiles give the same integral when their
values agree at each active normalized frequency on the tested support. -/
theorem radianTrilinearForm_radial_box_eq_lowGap (cutoff s : ℕ)
    (m : Joint → ℂ) (G : BoxSpace → ℂ) (f g h : SchwartzMap E ℂ)
    (hSupport : ∀ p, m p ≠ 0 → ‖p.1‖ ≤ ((2 : ℝ)^(-(cutoff : ℤ)) / 4) * ‖p.2‖)
    (hMatch : ∀ (j : ℤ) (p : Joint), radianWeight (fun _ => 1) f g h p ≠ 0 →
      integerRadialWindow (j - (s : ℤ)) p.1 ≠ 0 → integerRadialWindow j p.2 ≠ 0 →
      G (joinedInputs (((2 : ℝ)^(-(j - (s : ℤ)))) • p.1) (((2 : ℝ)^(-j)) • p.2)) = m p) :
    radianTrilinearForm (fun p => ∑' j : ℤ,
        radianBoxBlock endpointHighProfile endpointHighProfile endpointThickProfile
          ((2 : ℝ)^(-j) * ((2 : ℝ)^s * tau)) ((2 : ℝ)^(-j) * tau) ((2 : ℝ)^(-j) * tau) G p) f g h =
      radianTrilinearForm (radianLowGapSymbol m s) f g h := by
  unfold radianTrilinearForm
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  let W := radianWeight (fun _ => 1) f g h p
  let Z (j : ℤ) := radianBoxBlock endpointHighProfile endpointHighProfile endpointThickProfile
    ((2 : ℝ)^(-j) * ((2 : ℝ)^s * tau)) ((2 : ℝ)^(-j) * tau) ((2 : ℝ)^(-j) * tau) G p
  let a (j : ℤ) := integerRadialWindow (j - (s : ℤ)) p.1
  let b (j : ℤ) := integerRadialWindow j p.2
  change (∑' j, Z j) * W = radianLowGapSymbol m s p * W
  by_cases hW : W = 0
  · simp only [hW, mul_zero]
  apply congrArg (fun z : ℂ => z * W)
  obtain ⟨I, _, vanish⟩ := exists_integerRadialWindow_support_card_le_three p.2
  have Z_zero (j : ℤ) (hj : j ∉ I) : Z j = 0 := by
    simp only [Z, radianBoxBlock_eq_integer_radial_cutoffs, vanish j hj, Complex.ofReal_zero, mul_zero, zero_mul]
  have ab_zero (j : ℤ) (hj : j ∉ I) : a j * b j = 0 := by
    change a j * integerRadialWindow j p.2 = 0
    rw [vanish j hj, mul_zero]
  rw [tsum_eq_sum (s := I) Z_zero, radianLowGapSymbol, tsum_eq_sum (s := I) ab_zero,
    Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Z, radianBoxBlock_eq_integer_radial_cutoffs, a, b]
  by_cases a_zero : integerRadialWindow (j - (s : ℤ)) p.1 = 0
  · simp only [a_zero, zero_mul, Complex.ofReal_zero, mul_zero]
  by_cases b_zero : integerRadialWindow j p.2 = 0
  · simp only [b_zero, zero_mul, Complex.ofReal_zero, mul_zero]
  rw [hMatch j p hW a_zero b_zero]
  by_cases m_zero : m p = 0
  · simp only [m_zero, zero_mul, mul_zero]
  have decay_le : (2 : ℝ)^(-(cutoff : ℤ)) ≤ 1 := by
    have nonpos : -(cutoff : ℤ) ≤ 0 := by omega
    simpa only [zpow_zero] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) nonpos
  have small : ‖p.1‖ ≤ (1 / 4 : ℝ) * ‖p.2‖ :=
    (hSupport p m_zero).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right decay_le (by norm_num)) (norm_nonneg _))
  rw [thirdWindow_one j p small b_zero, Complex.ofReal_one, mul_one, Complex.ofReal_mul, mul_comm]

/-- Matching the normalized box profiles to the tested low-gap source gives
the geometric gap estimate for the original trilinear form. -/
theorem exists_radianTrilinearForm_large_gap_remainder_bound (P : ℝ) (hP : 4 < P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (cutoff : ℕ) (m : Joint → ℂ) (_hm : Measurable m) (B : ℝ), 0 ≤ B →
      (∀ p, m p ≠ 0 → p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ ‖p.1‖ ≤ ((2 : ℝ)^(-(cutoff : ℤ)) / 4) * ‖p.2‖) →
      (∀ p, ‖m p‖ ≤ B * (‖p.1‖ / ‖p.2‖)) →
      ∀ (G : ℕ → BoxSpace → ℂ) (A : ℝ), 0 ≤ A →
      (∀ s, ContDiffOn ℝ 99 (G s) (ball (0 : BoxSpace) P)) →
      (∀ s n, n ≤ 40 → ∀ z ∈ ball (0 : BoxSpace) P,
        ‖iteratedFDeriv ℝ n (G s) z‖ ≤ A * radialGapDecay s) →
      ∀ (f g h : SchwartzMap E ℂ),
      (∀ (s : ℕ), cutoff ≤ s → ∀ (j : ℤ) (p : Joint), radianWeight (fun _ => 1) f g h p ≠ 0 →
        integerRadialWindow (j - (s : ℤ)) p.1 ≠ 0 → integerRadialWindow j p.2 ≠ 0 →
        G s (joinedInputs (((2 : ℝ)^(-(j - (s : ℤ)))) • p.1) (((2 : ℝ)^(-j)) • p.2)) = m p) →
      ‖radianTrilinearForm m f g h‖ ≤ C * A * (radialGapDecay cutoff * 2) * (triLpMass f g h 3 3 3).toReal := by
  obtain ⟨C, C_nonneg, boxBound⟩ :=
    exists_radianRadialBoxGap_bound P hP endpointHighProfile endpointHighProfile endpointThickProfile
      endpointHighProfile_properties.2.1 endpointHighProfile_properties.2.1
      endpointHighProfile_properties.2.2 endpointHighProfile_properties.2.2
  refine ⟨C, C_nonneg, ?_⟩
  intro cutoff m hm B B_nonneg support ratio G A A_nonneg smooth jets f g h matchG
  have tail := (boxBound G A A_nonneg smooth jets (fun s => (2 : ℝ)^s * tau) (fun _ => tau)
    (fun s => mul_pos (by positivity) tau_pos) (fun _ => tau_pos)
    (fun _ j => (2 : ℝ)^(-j) * tau) (fun _ j => mul_pos (by positivity) tau_pos) f g h).2 cutoff
  let T (s : {s : ℕ // cutoff ≤ s}) := radianTrilinearForm
    (fun p => ∑' j : ℤ, radianBoxBlock endpointHighProfile endpointHighProfile endpointThickProfile
      ((2 : ℝ)^(-j) * ((2 : ℝ)^s.val * tau)) ((2 : ℝ)^(-j) * tau) ((2 : ℝ)^(-j) * tau) (G s.val) p) f g h
  have matchT : T = fun s => radianTrilinearForm (radianLowGapSymbol m s.val) f g h := by
    funext s
    exact radianTrilinearForm_radial_box_eq_lowGap cutoff s.val m (G s.val) f g h
      (fun p hp => (support p hp).2.2) (matchG s.val s.property)
  have series : HasSum T (radianTrilinearForm m f g h) := by
    rw [matchT]
    exact radianTrilinearForm_hasSum_over_large_gaps cutoff m hm B B_nonneg support ratio f g h
  rw [← series.tsum_eq]
  exact tail.2

end AnalysisFormalization.A05
