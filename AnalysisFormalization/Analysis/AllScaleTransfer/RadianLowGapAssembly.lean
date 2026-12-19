module

public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualLowGapPartition
public import AnalysisFormalization.Analysis.AllScaleTransfer.RadianTrilinearModeSeries
public import AnalysisFormalization.Analysis.AllScaleTransfer.EightDimensionalModeSummation

@[expose] public section

/-! # Reconstruction of a separated symbol from its radial gaps -/

set_option autoImplicit false
set_option maxHeartbeats 5500000

noncomputable section

namespace AnalysisFormalization.A05

open Filter MeasureTheory
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.Analysis.CapFourier (radianTrilinearForm radialAnnularCutoff_nonzero)
open scoped Topology

private theorem integerRadialWindow_continuous (j : ℤ) : Continuous (integerRadialWindow j) := by
  have profile : (fun ξ : E => (endpointHighProfile ((2 : ℝ) ^ (-j) • ξ)).re) =
      integerRadialWindow j := by
    funext ξ
    rw [endpointHighProfile_eq_integerRadialWindow, Complex.ofReal_re]
  rw [← profile]
  exact Complex.continuous_re.comp (endpointHighProfile.continuous.comp (continuous_const_smul _))

private theorem norm_integerRadialWindow_le (j : ℤ) (ξ : E) :
    ‖integerRadialWindow j ξ‖ ≤ SchwartzMap.seminorm ℝ 0 0 endpointHighProfile := by
  simpa only [endpointHighProfile_eq_integerRadialWindow, Complex.norm_real] using
    endpointHighProfile.norm_le_seminorm ℝ ((2 : ℝ) ^ (-j) • ξ)

private theorem active_window_ratio_le (s : ℕ) (j : ℤ) (p q : E)
    (hp : integerRadialWindow (j - (s : ℤ)) p ≠ 0) (hq : integerRadialWindow j q ≠ 0) :
    ‖p‖ / ‖q‖ ≤ 4 * radialGapDecay s := by
  have upper_p := (radialAnnularCutoff_nonzero (by positivity) hp).2
  have lower_q := (radialAnnularCutoff_nonzero (by positivity) hq).1
  have q_pos : 0 < ‖q‖ := (by positivity : 0 < (2 : ℝ) ^ j / 2).trans lower_q
  have scale_eq : (2 : ℝ) ^ (j - (s : ℤ)) = (2 : ℝ) ^ j * radialGapDecay s := by
    rw [radialGapDecay, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv, one_div, inv_pow]
  apply (div_le_iff₀ q_pos).mpr
  calc
    _ ≤ 2 * (2 : ℝ) ^ (j - (s : ℤ)) := upper_p.le
    _ = (4 * radialGapDecay s) * ((2 : ℝ) ^ j / 2) := by rw [scale_eq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower_q.le (by unfold radialGapDecay; positivity)

/-- A low/high symbol localized to one radial gap, retaining the two frequencies. -/
def radianLowGapSymbol (m : Joint → ℂ) (s : ℕ) (p : Joint) : ℂ :=
  ((∑' j : ℤ, integerRadialWindow (j - (s : ℤ)) p.1 * integerRadialWindow j p.2 : ℝ) : ℂ) * m p

/-- For strongly separated frequencies the large-gap forms sum to the
original trilinear form. The first-order frequency ratio gives a
summable bound on the gap symbols. -/
theorem radianTrilinearForm_hasSum_over_large_gaps
    (cutoff : ℕ) (m : Joint → ℂ) (hm : Measurable m) (B : ℝ) (hB : 0 ≤ B)
    (hSupport : ∀ p, m p ≠ 0 → p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
      ‖p.1‖ ≤ ((2 : ℝ) ^ (-(cutoff : ℤ)) / 4) * ‖p.2‖)
    (hRatio : ∀ p, ‖m p‖ ≤ B * (‖p.1‖ / ‖p.2‖))
    (f g h : SchwartzMap E ℂ) :
    HasSum (fun s : {s : ℕ // cutoff ≤ s} => radianTrilinearForm (radianLowGapSymbol m s.val) f g h)
      (radianTrilinearForm m f g h) := by
  let W (s : ℕ) (j : ℤ) (p : Joint) := integerRadialWindow (j - (s : ℤ)) p.1 * integerRadialWindow j p.2
  let L := SchwartzMap.seminorm ℝ 0 0 endpointHighProfile
  have L_nonneg : 0 ≤ L := by unfold L; positivity
  have support_bound (p : Joint) : ∃ I : Finset ℤ, I.card ≤ 3 ∧ ∀ j ∉ I, ∀ s, W s j p = 0 := by
    obtain ⟨I, hI, outside⟩ := exists_integerRadialWindow_support_card_le_three p.2
    exact ⟨I, hI, fun j hj _ => by simp only [W, outside j hj, mul_zero]⟩
  have summable_window (s : ℕ) (p : Joint) : Summable (fun j => W s j p) := by
    obtain ⟨I, _, outside⟩ := support_bound p
    exact summable_of_ne_finset_zero (fun j hj => outside j hj s)
  have measurable_window (s : ℕ) : Measurable (fun p => ∑' j, W s j p) := by
    apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℤ)) (f := fun I p => ∑ j ∈ I, W s j p)
    · intro I
      exact (continuous_finsetSum I (fun j _ =>
        ((integerRadialWindow_continuous _).comp continuous_fst).mul
          ((integerRadialWindow_continuous _).comp continuous_snd))).measurable
    · rw [tendsto_pi_nhds]
      exact fun p => (summable_window s p).hasSum
  let S := {s : ℕ // cutoff ≤ s}
  let F (s : S) := radianLowGapSymbol m s.val
  let C := (L * L) * (4 * B)
  have C_nonneg : 0 ≤ C := by unfold C; positivity
  have measurable_symbol (s : S) : AEStronglyMeasurable (F s) volume :=
    ((Complex.continuous_ofReal.measurable.comp (measurable_window s.val)).mul hm).aestronglyMeasurable
  have bound_term (s : S) (j : ℤ) (p : Joint) :
      ‖(W s.val j p : ℂ) * m p‖ ≤ C * radialGapDecay s.val := by
    by_cases zero_term : W s.val j p = 0
    · simpa only [zero_term, Complex.ofReal_zero, zero_mul, norm_zero] using
        (show 0 ≤ C * radialGapDecay s.val by unfold radialGapDecay; positivity)
    obtain ⟨p_ne, q_ne⟩ := mul_ne_zero_iff.mp zero_term
    have bound_m : ‖m p‖ ≤ B * (4 * radialGapDecay s.val) :=
      (hRatio p).trans (mul_le_mul_of_nonneg_left (active_window_ratio_le s.val j p.1 p.2 p_ne q_ne) hB)
    simp only [W, norm_mul, Complex.norm_real]
    refine (mul_le_mul (mul_le_mul (norm_integerRadialWindow_le _ _) (norm_integerRadialWindow_le _ _)
      (norm_nonneg _) L_nonneg) bound_m (norm_nonneg _) (mul_nonneg L_nonneg L_nonneg)).trans_eq ?_
    unfold C
    ring
  have bound_symbol (s : S) (p : Joint) : ‖F s p‖ ≤ (3 * C) * radialGapDecay s.val := by
    obtain ⟨I, hI, outside⟩ := support_bound p
    have sum_eq : F s p = ∑ j ∈ I, (W s.val j p : ℂ) * m p := by
      change ((∑' j, W s.val j p : ℝ) : ℂ) * m p = _
      rw [tsum_eq_sum (s := I) (fun j hj => outside j hj s.val), Complex.ofReal_sum, Finset.sum_mul]
    rw [sum_eq]
    calc
      _ ≤ ∑ j ∈ I, C * radialGapDecay s.val := norm_sum_le_of_le _ (fun j _ => bound_term s j p)
      _ = (I.card : ℝ) * (C * radialGapDecay s.val) := by simp
      _ ≤ 3 * (C * radialGapDecay s.val) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (by unfold radialGapDecay; positivity)
      _ = _ := by ring
  have pointwise : ∀ᵐ p ∂(volume : Measure Joint), HasSum (fun s : S => F s p) (m p) := by
    refine Eventually.of_forall fun p => ?_
    by_cases hmp : m p = 0
    · simp only [F, radianLowGapSymbol, hmp, mul_zero]
      exact hasSum_zero
    obtain ⟨hp, hq, ratio⟩ := hSupport p hmp
    have sum_pairs : HasSum (fun z : S × ℤ => W z.1.val z.2 p) 1 :=
      integerRadialWindow_hasSum_over_large_gaps cutoff p.1 p.2 hp hq ratio
    have sum_gaps : HasSum (fun s : S => ∑' j, W s.val j p) 1 :=
      sum_pairs.prod_fiberwise (fun s => (summable_window s.val p).hasSum)
    simpa only [F, radianLowGapSymbol, Complex.ofReal_one, one_mul] using
      (Complex.hasSum_ofReal.mpr sum_gaps).mul_right (m p)
  exact radianTrilinearForm_hasSum_of_symbol_expansion F m _ measurable_symbol
    ((hasSum_radialGapDecay cutoff).summable.mul_left (3 * C)) bound_symbol pointwise f g h

end AnalysisFormalization.A05
