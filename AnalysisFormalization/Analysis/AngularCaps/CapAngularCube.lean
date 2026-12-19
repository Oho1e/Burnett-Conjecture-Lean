module

public import AnalysisFormalization.Analysis.AngularCaps.CapDistribution
public import AnalysisFormalization.Analysis.AngularCaps.ScaledCapHeightMoments
public import Mathlib.Basic.ENNReal.BigOperators

@[expose] public section

/-! # A cubic moment estimate from compatible bounds at two exponents -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Analysis.CapFourier

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] {μ : Measure X}
variable {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

private theorem level_estimate (hq : 3 < q)
    (T : ι → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (U : ι → Lp ℂ (ENNReal.ofReal q) μ →L[ℂ] Lp ℂ (ENNReal.ofReal q) μ)
    (agree : ∀ (i : ι) (f : X → ℂ) (f₂ : MemLp f 2 μ) (fq : MemLp f (ENNReal.ofReal q) μ),
      (U i (fq.toLp f) : X → ℂ) =ᵐ[μ] (T i (f₂.toLp f) : X → ℂ))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (sqBound : ∀ f, (∑ i, ‖T i f‖ ^ 2) ≤ A * ‖f‖ ^ 2)
    (qBound : ∀ f, (∑ i, ‖U i f‖ ^ q) ≤ B * ‖f‖ ^ q)
    (f : X → ℂ) (hfm : Measurable f) (hf₂ : MemLp f 2 μ) (hfq : MemLp f (ENNReal.ofReal q) μ)
    (k : ℝ) {t : ℝ} (ht : 0 < t) :
    (∑ i, μ {x | 2 * t < ‖T i (hf₂.toLp f) x‖} * (ENNReal.ofReal t) ^ (2 : ℕ)) ≤
      ENNReal.ofReal A * (∫⁻ x in {x | t < k * ‖f x‖}, (ENNReal.ofReal ‖f x‖) ^ (2 : ℕ) ∂μ) +
        ENNReal.ofReal B * ((∫⁻ x in {x | k * ‖f x‖ ≤ t}, (ENNReal.ofReal ‖f x‖) ^ q ∂μ) *
          ENNReal.ofReal (t ^ (2 - q))) := by
  classical
  let H : Set X := {x | t < k * ‖f x‖}
  let L : Set X := {x | k * ‖f x‖ ≤ t}
  have high_measurable : MeasurableSet H := measurableSet_lt measurable_const (hfm.norm.const_mul k)
  have low_measurable : MeasurableSet L := measurableSet_le (hfm.norm.const_mul k) measurable_const
  let high₂ := hf₂.indicator high_measurable.nullMeasurableSet
  let low₂ := hf₂.indicator low_measurable.nullMeasurableSet
  let lowq := hfq.indicator low_measurable.nullMeasurableSet
  let hi := high₂.toLp (H.indicator f)
  let lo := lowq.toLp (L.indicator f)
  have split : hf₂.toLp f = hi + low₂.toLp (L.indicator f) := by
    change hf₂.toLp f = high₂.toLp (H.indicator f) + low₂.toLp (L.indicator f)
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    refine Eventually.of_forall fun x => ?_
    change f x = H.indicator f x + L.indicator f x
    by_cases above : t < k * ‖f x‖
    · simp [H, L, Set.indicator, above, not_le_of_gt above]
    · simp [H, L, Set.indicator, above, le_of_not_gt above]
  have split_ae (i : ι) : (T i (hf₂.toLp f) : X → ℂ) =ᵐ[μ] fun x => T i hi x + U i lo x := by
    rw [split, map_add]
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [(agree i (L.indicator f) low₂ lowq).symm] with x at_x
    exact congrArg (fun value => T i hi x + value) at_x
  have tail (i : ι) : μ {x | 2 * t < ‖T i (hf₂.toLp f) x‖} ≤
      μ {x | t < ‖T i hi x‖} + μ {x | t < ‖U i lo x‖} := by
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [split_ae i] with x divided
    intro hx
    change 2 * t < ‖T i (hf₂.toLp f) x‖ at hx
    rw [divided] at hx
    change t < ‖T i hi x‖ ∨ t < ‖U i lo x‖
    by_contra neither
    have ⟨high, low⟩ := not_or.mp neither
    linarith only [norm_add_le (T i hi x) (U i lo x), hx, le_of_not_gt high, le_of_not_gt low]
  have q_pos : 0 < q := by linarith
  have exponent_nonzero : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr q_pos
  let W := (ENNReal.ofReal t) ^ (2 : ℕ)
  let V := ENNReal.ofReal (t ^ (2 - q))
  have chebyshev₂ (i : ι) : W * μ {x | t < ‖T i hi x‖} ≤ ENNReal.ofReal (‖T i hi‖ ^ 2) := by
    simpa only [W, ENNReal.toReal_ofNat, sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul, Real.rpow_two]
      using lp_tail_weighted_square (by norm_num) (by norm_num) (T i hi) ht
  have chebyshevq (i : ι) : W * μ {x | t < ‖U i lo x‖} ≤ V * ENNReal.ofReal (‖U i lo‖ ^ q) := by
    simpa only [W, V, ENNReal.toReal_ofReal q_pos.le] using
      lp_tail_weighted_square exponent_nonzero ENNReal.ofReal_ne_top (U i lo) ht
  have moment₂ : ENNReal.ofReal (‖hi‖ ^ 2) = ∫⁻ x in H, (ENNReal.ofReal ‖f x‖) ^ (2 : ℕ) ∂μ := by
    simpa only [hi, high₂, ENNReal.toReal_ofNat, Real.rpow_two, ENNReal.rpow_two, ofReal_norm]
      using lp_indicator_moment (by norm_num) (by norm_num) hf₂ high_measurable
  have momentq : ENNReal.ofReal (‖lo‖ ^ q) = ∫⁻ x in L, (ENNReal.ofReal ‖f x‖) ^ q ∂μ := by
    simpa only [lo, lowq, ENNReal.toReal_ofReal q_pos.le, ofReal_norm]
      using lp_indicator_moment exponent_nonzero ENNReal.ofReal_ne_top hfq low_measurable
  have sum₂ : (∑ i, ENNReal.ofReal (‖T i hi‖ ^ 2)) ≤
      ENNReal.ofReal A * (∫⁻ x in H, (ENNReal.ofReal ‖f x‖) ^ (2 : ℕ) ∂μ) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖T i hi‖), ← moment₂, ← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal (sqBound hi)
  have sumq : (∑ i, ENNReal.ofReal (‖U i lo‖ ^ q)) ≤
      ENNReal.ofReal B * (∫⁻ x in L, (ENNReal.ofReal ‖f x‖) ^ q ∂μ) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg (U i lo)) q),
      ← momentq, ← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal (qBound lo)
  calc
    _ ≤ ∑ i, (ENNReal.ofReal (‖T i hi‖ ^ 2) + V * ENNReal.ofReal (‖U i lo‖ ^ q)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_comm _ W]
      have scaled := mul_le_mul_right (a := W) (tail i)
      rw [mul_add] at scaled
      exact scaled.trans (add_le_add (chebyshev₂ i) (chebyshevq i))
    _ = (∑ i, ENNReal.ofReal (‖T i hi‖ ^ 2)) + V * (∑ i, ENNReal.ofReal (‖U i lo‖ ^ q)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ENNReal.ofReal A * (∫⁻ x in H, (ENNReal.ofReal ‖f x‖) ^ (2 : ℕ) ∂μ) +
        V * (ENNReal.ofReal B * (∫⁻ x in L, (ENNReal.ofReal ‖f x‖) ^ q ∂μ)) := by gcongr
    _ = _ := by
      change _ + V * (ENNReal.ofReal B * (∫⁻ x in L, (ENNReal.ofReal ‖f x‖) ^ q ∂μ)) =
        _ + ENNReal.ofReal B * ((∫⁻ x in L, (ENNReal.ofReal ‖f x‖) ^ q ∂μ) * V)
      ac_rfl

theorem cap_cube_moment_of_endpoints [SigmaFinite μ] (hq : 3 < q)
    (T : ι → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (U : ι → Lp ℂ (ENNReal.ofReal q) μ →L[ℂ] Lp ℂ (ENNReal.ofReal q) μ)
    (hTU : ∀ (i : ι) (f : X → ℂ) (f₂ : MemLp f 2 μ) (fq : MemLp f (ENNReal.ofReal q) μ),
      (U i (fq.toLp f) : X → ℂ) =ᵐ[μ] (T i (f₂.toLp f) : X → ℂ))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (sqBound : ∀ f, (∑ i, ‖T i f‖ ^ 2) ≤ A * ‖f‖ ^ 2)
    (qBound : ∀ f, (∑ i, ‖U i f‖ ^ q) ≤ B * ‖f‖ ^ q)
    (f : X → ℂ) (hfm : Measurable f) (hf₂ : MemLp f 2 μ)
    (hfq : MemLp f (ENNReal.ofReal q) μ) {k : ℝ} (hk : 0 < k) :
    (∑ i, ∫⁻ x, ‖T i (hf₂.toLp f) x‖ₑ ^ (3 : ℕ) ∂μ) ≤
      (24 * (ENNReal.ofReal A * ENNReal.ofReal k + ENNReal.ofReal B * ENNReal.ofReal (k ^ (3 - q) / (q - 3)))) *
        ∫⁻ x, ‖f x‖ₑ ^ (3 : ℕ) ∂μ := by
  classical
  let g (x : X) := ‖f x‖
  let high (t : ℝ) := ∫⁻ x in {x | t < k * g x}, (ENNReal.ofReal (g x)) ^ (2 : ℕ) ∂μ
  let low (t : ℝ) := (∫⁻ x in {x | k * g x ≤ t}, (ENNReal.ofReal (g x)) ^ q ∂μ) * ENNReal.ofReal (t ^ (2 - q))
  let output (i : ι) (t : ℝ) := μ {x | 2 * t < ‖T i (hf₂.toLp f) x‖} * (ENNReal.ofReal t) ^ (2 : ℕ)
  have norm_measurable : Measurable g := hfm.norm
  have high_measurable : Measurable high := by
    let integrand (t : ℝ) (x : X) := if t < k * g x then (ENNReal.ofReal (g x)) ^ (2 : ℕ) else 0
    have measurable : Measurable (Function.uncurry integrand) := by
      apply Measurable.ite (measurableSet_lt measurable_fst ((norm_measurable.comp measurable_snd).const_mul k))
      · fun_prop
      · exact measurable_const
    have row (t : ℝ) : high t = ∫⁻ x, integrand t x ∂μ := by
      unfold high
      rw [← lintegral_indicator (measurableSet_lt measurable_const (norm_measurable.const_mul k))]
      rfl
    rw [funext row]
    exact measurable.lintegral_prod_right
  have output_measurable (i : ι) : Measurable (output i) := by
    have antitone : Antitone (fun t : ℝ => μ {x | 2 * t < ‖T i (hf₂.toLp f) x‖}) := by
      intro t s hts
      apply measure_mono
      intro x hx
      exact (mul_le_mul_of_nonneg_left hts (by norm_num : (0 : ℝ) ≤ 2)).trans_lt hx
    exact antitone.measurable.mul (by fun_prop)
  have layer (i : ι) : (∫⁻ x, ‖T i (hf₂.toLp f) x‖ₑ ^ (3 : ℕ) ∂μ) = 24 * ∫⁻ t in Ioi (0 : ℝ), output i t :=
    cube_moment_eq_halfNorm_layer _ (Lp.aestronglyMeasurable _)
  simp_rw [layer]
  rw [← Finset.mul_sum, ← lintegral_finsetSum Finset.univ (fun i _ => output_measurable i)]
  have integrate_high : (∫⁻ t in Ioi (0 : ℝ), high t) = ENNReal.ofReal k * ∫⁻ x, ‖f x‖ₑ ^ (3 : ℕ) ∂μ := by
    simpa only [high, g, ofReal_norm] using integrated_upper_square_at_scaled_height (μ := μ) g norm_measurable hk
  have integrate_low : (∫⁻ t in Ioi (0 : ℝ), low t) =
      ENNReal.ofReal (k ^ (3 - q) / (q - 3)) * ∫⁻ x, ‖f x‖ₑ ^ (3 : ℕ) ∂μ := by
    simpa only [low, g, ofReal_norm] using
      integrated_lower_power_at_scaled_height (μ := μ) g norm_measurable (fun x => norm_nonneg (f x)) hk hq
  have levels : (∫⁻ t in Ioi (0 : ℝ), ∑ i, output i t) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal A * high t + ENNReal.ofReal B * low t := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t positive
    exact level_estimate hq T U hTU hA hB sqBound qBound f hfm hf₂ hfq k positive
  have scaled_high_measurable : Measurable (fun t : ℝ => ENNReal.ofReal A * high t) := by fun_prop
  rw [lintegral_add_left scaled_high_measurable,
    lintegral_const_mul' (ENNReal.ofReal A) high ENNReal.ofReal_ne_top,
    lintegral_const_mul' (ENNReal.ofReal B) low ENNReal.ofReal_ne_top, integrate_high, integrate_low] at levels
  calc
    _ ≤ 24 * (ENNReal.ofReal A * (ENNReal.ofReal k * ∫⁻ x, ‖f x‖ₑ ^ (3 : ℕ) ∂μ) +
        ENNReal.ofReal B * (ENNReal.ofReal (k ^ (3 - q) / (q - 3)) * ∫⁻ x, ‖f x‖ₑ ^ (3 : ℕ) ∂μ)) := by gcongr
    _ = _ := by rw [mul_assoc (24 : ℝ≥0∞), add_mul]; ac_rfl

end AnalysisFormalization.Analysis.CapFourier
