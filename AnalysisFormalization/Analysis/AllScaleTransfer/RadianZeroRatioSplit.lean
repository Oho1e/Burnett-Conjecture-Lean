module

public import AnalysisFormalization.Analysis.AllScaleTransfer.RadianLowEndpointModes
public import AnalysisFormalization.Analysis.AllScaleTransfer.LowPassCorrectionNormalized

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 5800000

noncomputable section

namespace AnalysisFormalization.A05

open Filter MeasureTheory
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.Analysis.CapFourier
open scoped Topology

private theorem lowEndpointRadianWindows_eq_low_high {gap : ℕ} (hgap : 3 ≤ gap) (j : ℤ) (p : Joint) :
    lowEndpointRadianWindows gap j p =
      (radialLowCutoff ((2 : ℝ)^j / (2 : ℝ)^gap) p.1 : ℂ) * (integerRadialWindow j p.2 : ℂ) := by
  let r := (2 : ℝ)^j
  have r_pos : 0 < r := by unfold r; positivity
  let low := r / (2 : ℝ)^gap
  have low_pos : 0 < low := div_pos r_pos (by positivity)
  change (radialLowCutoff low p.1 : ℂ) * (integerRadialWindow j p.2 : ℂ) *
      (thickProductCutoff r (-(p.1+p.2)) : ℂ) =
        (radialLowCutoff low p.1 : ℂ) * (integerRadialWindow j p.2 : ℂ)
  by_cases low_zero : radialLowCutoff low p.1 = 0
  · simp only [low_zero, Complex.ofReal_zero, zero_mul]
  by_cases high_zero : integerRadialWindow j p.2 = 0
  · simp only [high_zero, Complex.ofReal_zero, mul_zero, zero_mul]
  have low_active : ‖p.1‖ < 2 * low := lt_of_not_ge fun too_big =>
    low_zero (radialLowCutoff_eq_zero low_pos too_big)
  have low_norm : ‖p.1‖ ≤ r / 4 := low_active.le.trans (radialLowCutoff_scale_le r_pos hgap)
  have high_norm := radialAnnularCutoff_nonzero r_pos high_zero
  have upper := norm_add_le p.1 p.2
  have lower : ‖p.2‖ ≤ ‖p.1+p.2‖ + ‖p.1‖ := by
    simpa only [show p.1+p.2-p.1 = p.2 by abel] using norm_sub_le (p.1+p.2) p.1
  have plateau : thickProductCutoff r (-(p.1+p.2)) = 1 := by
    refine thickProductCutoff_eq_one r_pos ?_ ?_ <;> rw [norm_neg] <;>
      linarith only [low_norm, high_norm.1, high_norm.2, upper, lower]
  rw [plateau, Complex.ofReal_one, mul_one]

private theorem high_window_tsum_measurable_bound (F : ℤ → Joint → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hMeas : ∀ j, Measurable (F j)) (hNorm : ∀ j p, ‖F j p‖ ≤ B)
    (hZero : ∀ j p, integerRadialWindow j p.2 = 0 → F j p = 0) :
    Measurable (fun p => ∑' j, F j p) ∧ ∀ p, ‖∑' j, F j p‖ ≤ 3*B := by
  constructor
  · apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℤ)) (f := fun I p => ∑ j ∈ I, F j p)
    · intro I
      exact I.measurable_fun_sum (fun j _ => hMeas j)
    · rw [tendsto_pi_nhds]
      intro p
      obtain ⟨I, _, support⟩ := exists_integerRadialWindow_support_card_le_three p.2
      have summation : HasSum (fun j => F j p) (∑' j, F j p) :=
        (summable_of_ne_finset_zero (fun j hj => hZero j p (support j hj))).hasSum
      exact summation
  · intro p
    obtain ⟨I, card_le, support⟩ := exists_integerRadialWindow_support_card_le_three p.2
    rw [tsum_eq_sum (s := I) (fun j hj => hZero j p (support j hj))]
    calc
      _ ≤ ∑ j ∈ I, B := norm_sum_le_of_le _ (fun j _ => hNorm j p)
      _ = (I.card : ℝ) * B := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le) hB

theorem radianTrilinearForm_add {m n : Joint → ℂ} (f g h : SchwartzMap E ℂ)
    (hm : Integrable (radianTrilinearWeight m f g h)) (hn : Integrable (radianTrilinearWeight n f g h)) :
    radianTrilinearForm (fun p => m p+n p) f g h =
      radianTrilinearForm m f g h + radianTrilinearForm n f g h := by
  unfold radianTrilinearForm
  rw [← smul_add, ← integral_add hm hn]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  simp only [radianTrilinearWeight, add_mul]

/-- Recover the zero-ratio term by adding the low-pass windows and their correction. -/
theorem radianTrilinearForm_zero_ratio_split (χ₀ : ℝ → ℝ) (hχ₀ : Measurable χ₀)
    (hχ : ∀ t ≥ 0, ‖χ₀ t‖ ≤ 1) (A : E ≃L[ℝ] E) (gap : ℕ) (hgap : 3 ≤ gap)
    (M₀ : Joint → ℂ) (hM₀ : Measurable M₀) (B : ℝ) (hB : 0 ≤ B) (hNorm : ∀ x, ‖M₀ x‖ ≤ B)
    (f g h : SchwartzMap E ℂ) :
    let endpoint (p : Joint) := radianEndpointAngular M₀ p.1 p.2 * (∑' j, lowEndpointRadianWindows gap j p)
    let correction (p : Joint) := ∑' j, radianLowPassCorrectionBlock χ₀ A gap M₀ j p
    radianTrilinearForm (fun p => radianEndpointAngular M₀ p.1 p.2 *
      (χ₀ (‖A p.1‖ / ‖A p.2‖) : ℂ)) f g h =
      radianTrilinearForm endpoint f g h + radianTrilinearForm correction f g h := by
  intro endpoint correction
  let S (j : ℤ) (p : Joint) := radialLowCutoff ((2 : ℝ)^j / (2 : ℝ)^gap) p.1
  let D (j : ℤ) (p : Joint) := integerRadialWindow j p.2
  let M (p : Joint) := radianEndpointAngular M₀ p.1 p.2
  let c (p : Joint) := χ₀ (‖A p.1‖ / ‖A p.2‖)
  let W (j : ℤ) (p : Joint) := lowEndpointRadianWindows gap j p
  let Corr (j : ℤ) (p : Joint) := radianLowPassCorrectionBlock χ₀ A gap M₀ j p
  let L := SchwartzMap.seminorm ℝ 0 0 endpointHighProfile
  have L_nonneg : 0 ≤ L := by unfold L; positivity
  have measM : Measurable M := hM₀.comp ((measurable_fst.norm.inv.smul measurable_fst).prodMk
    (measurable_snd.norm.inv.smul measurable_snd))
  have measc : Measurable c := hχ₀.comp (((A.continuous.comp continuous_fst).norm.measurable).div
    ((A.continuous.comp continuous_snd).norm.measurable))
  have normc (p : Joint) : ‖c p‖ ≤ 1 :=
    hχ _ (div_nonneg (norm_nonneg _) (norm_nonneg _))
  have measS (j : ℤ) : Measurable (S j) := by
    unfold S radialLowCutoff
    have scale : Continuous (fun p : Joint => (((2 : ℝ)^j / (2 : ℝ)^gap)⁻¹) • p.1) :=
      (continuous_const : Continuous (fun _ : Joint => ((2 : ℝ)^j / (2 : ℝ)^gap)⁻¹)).smul continuous_fst
    exact ((radialBallBump.contDiff (n := 0)).continuous.comp scale).measurable
  have normS (j : ℤ) (p : Joint) : ‖S j p‖ ≤ 1 := by
    unfold S radialLowCutoff
    rw [Real.norm_of_nonneg radialBallBump.nonneg]
    exact radialBallBump.le_one
  have measD (j : ℤ) : Measurable (D j) := by
    have profile (p : Joint) : D j p = (endpointHighProfile ((2 : ℝ)^(-j) • p.2)).re := by
      rw [endpointHighProfile_eq_integerRadialWindow, Complex.ofReal_re]
    rw [funext profile]
    have scale : Continuous (fun p : Joint => ((2 : ℝ)^(-j)) • p.2) :=
      (continuous_const : Continuous (fun _ : Joint => (2 : ℝ)^(-j))).smul continuous_snd
    exact (Complex.continuous_re.comp (endpointHighProfile.continuous.comp scale)).measurable
  have normD (j : ℤ) (p : Joint) : ‖D j p‖ ≤ L := by
    have bound := endpointHighProfile.norm_le_seminorm ℝ ((2 : ℝ)^(-j) • p.2)
    rwa [endpointHighProfile_eq_integerRadialWindow, Complex.norm_real] at bound
  have window_eq (j : ℤ) (p : Joint) : W j p = (S j p : ℂ) * (D j p : ℂ) :=
    lowEndpointRadianWindows_eq_low_high hgap j p
  have correction_eq (j : ℤ) (p : Joint) : Corr j p = M p * ((D j p : ℂ) * ((c p-S j p : ℝ) : ℂ)) :=
    rfl
  have window_zero (j : ℤ) (p : Joint) (zero : D j p = 0) : W j p = 0 := by
    simp only [window_eq, zero, Complex.ofReal_zero, mul_zero]
  have correction_zero (j : ℤ) (p : Joint) (zero : D j p = 0) : Corr j p = 0 := by
    simp only [correction_eq, zero, Complex.ofReal_zero, mul_zero, zero_mul]
  obtain ⟨measW, normW⟩ := high_window_tsum_measurable_bound W L L_nonneg
    (fun j => by
      rw [funext (window_eq j)]
      exact (Complex.continuous_ofReal.measurable.comp (measS j)).mul
        (Complex.continuous_ofReal.measurable.comp (measD j)))
    (fun j p => by
      rw [window_eq, norm_mul, Complex.norm_real, Complex.norm_real]
      exact (mul_le_mul (normS j p) (normD j p) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    window_zero
  obtain ⟨measCorr, normCorr⟩ := high_window_tsum_measurable_bound Corr (B * (L * 2)) (by positivity)
    (fun j => by
      rw [funext (correction_eq j)]
      exact measM.mul ((Complex.continuous_ofReal.measurable.comp (measD j)).mul
        (Complex.continuous_ofReal.measurable.comp (measc.sub (measS j)))))
    (fun j p => by
      rw [correction_eq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
      have diff : ‖c p - S j p‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [normc p, normS j p])
      exact mul_le_mul (hNorm _) (mul_le_mul (normD j p) diff (norm_nonneg _) L_nonneg) (by positivity) hB)
    correction_zero
  have endpoint_int : Integrable (radianTrilinearWeight endpoint f g h) := by
    apply integrable_radianTrilinearWeight_of_bounded _ (measM.mul measW).aestronglyMeasurable (B * (3 * L)) _ f g h
    intro p
    change ‖M p * (∑' j, W j p)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hNorm _) (normW p) (norm_nonneg _) hB
  have correction_int : Integrable (radianTrilinearWeight correction f g h) :=
    integrable_radianTrilinearWeight_of_bounded _ measCorr.aestronglyMeasurable _ normCorr f g h
  have off_axis : ∀ᵐ p ∂(volume : Measure Joint), p.2 ≠ (0 : E) := by
    let μ : Measure E := volume
    have nonzero : ∀ᵐ q ∂μ, q ≠ (0 : E) := (Set.countable_singleton (0 : E)).ae_notMem μ
    rw [Measure.volume_eq_prod E E]
    exact (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae nonzero
  have decomposition : (fun p => M p * (c p : ℂ)) =ᵐ[volume] (fun p => endpoint p + correction p) := by
    filter_upwards [off_axis] with p nonzero
    obtain ⟨I, _, outside⟩ := exists_integerRadialWindow_support_card_le_three p.2
    have total_high : (∑ j ∈ I, D j p) = 1 := by
      simpa only [ite_eq_right nonzero, tsum_eq_sum (s := I) outside] using
        (integerRadialWindow_hasSum p.2).tsum_eq
    have offW (j : ℤ) (hj : j ∉ I) : W j p = 0 := window_zero j p (outside j hj)
    have offCorr (j : ℤ) (hj : j ∉ I) : Corr j p = 0 := correction_zero j p (outside j hj)
    change M p * (c p : ℂ) = M p * (∑' j, W j p) + ∑' j, Corr j p
    rw [tsum_eq_sum (s := I) offW, tsum_eq_sum (s := I) offCorr, Finset.mul_sum, ← Finset.sum_add_distrib]
    have combine (j : ℤ) : M p * W j p + Corr j p = (M p * (c p : ℂ)) * (D j p : ℂ) := by
      rw [window_eq, correction_eq, Complex.ofReal_sub]
      ring
    simp_rw [combine]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, total_high, Complex.ofReal_one, mul_one]
  have form_eq :
      radianTrilinearForm (fun p => M p * (c p : ℂ)) f g h =
        radianTrilinearForm (fun p => endpoint p + correction p) f g h := by
    unfold radianTrilinearForm
    congr 1
    apply integral_congr_ae
    filter_upwards [decomposition] with p hp
    simp only [radianTrilinearWeight, hp]
  exact form_eq.trans (radianTrilinearForm_add f g h endpoint_int correction_int)

end AnalysisFormalization.A05
