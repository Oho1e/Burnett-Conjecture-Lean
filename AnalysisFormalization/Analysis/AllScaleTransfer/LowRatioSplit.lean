module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! # Splitting a smooth symbol at a vanishing ratio parameter -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Analysis.LowRatio

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

abbrev Angles := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
abbrev Point := Angles × ℝ
abbrev Window (U : Set Angles) (a b : ℝ) : Set Point := U ×ˢ Ioo a b
abbrev Time : Set ℝ := Icc 0 1

def ratioScale (t : ℝ) : Point →L[ℝ] Point :=
  (ContinuousLinearMap.fst ℝ Angles ℝ).prod 0 +
    t • (0 : Point →L[ℝ] Angles).prod (ContinuousLinearMap.snd ℝ Angles ℝ)

@[simp] theorem ratioScale_apply (t : ℝ) (z : Point) : ratioScale t z = (z.1, t * z.2) := by
  simp [ratioScale]

theorem ratioScale_continuous : Continuous ratioScale := by
  unfold ratioScale
  fun_prop

theorem ratioScale_norm_le {t : ℝ} (ht : t ∈ Time) : ‖ratioScale t‖ ≤ 1 := by
  refine (ratioScale t).opNorm_le_bound zero_le_one fun z => ?_
  rw [ratioScale_apply, one_mul, Prod.norm_def, Prod.norm_def]
  have contractive : ‖t * z.2‖ ≤ ‖z.2‖ := by
    rw [norm_mul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  exact max_le (le_max_left _ _) (contractive.trans (le_max_right _ _))

theorem ratioScale_mapsTo {U : Set Angles} {a b t : ℝ} (ha : a < 0) (hb : 0 < b)
    (ht : t ∈ Time) : MapsTo (ratioScale t) (Window U a b) (Window U a b) := by
  intro z hz
  rw [ratioScale_apply]
  refine ⟨hz.1, ?_⟩
  rcases le_total 0 z.2 with positive | negative
  · exact ⟨ha.trans_le (mul_nonneg ht.1 positive),
      (mul_le_of_le_one_left positive ht.2).trans_lt hz.2.2⟩
  · have lower : z.2 ≤ t * z.2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (neg_nonneg.mpr negative)]
    exact ⟨hz.2.1.trans_le lower, (mul_nonpos_of_nonneg_of_nonpos ht.1 negative).trans_lt hb⟩

def endpoint (M : Point → ℂ) (z : Angles) : ℂ := M (z, 0)

def numerator (M : Point → ℂ) (χ : ℝ → ℝ) (z : Point) : ℂ := M z - χ z.2 • endpoint M z.1

def ratioDerivative (M : Point → ℂ) (z : Point) : ℂ := fderiv ℝ M z (0, 1)

def remainder (M : Point → ℂ) (χ : ℝ → ℝ) (z : Point) : ℂ :=
  dslope (fun r => numerator M χ (z.1, r)) 0 z.2

theorem exact_split (M : Point → ℂ) (χ : ℝ → ℝ) (hχ : χ 0 = 1) (z : Point) :
    M z = χ z.2 • endpoint M z.1 + z.2 • remainder M χ z := by
  have first_difference := sub_smul_dslope (fun r => numerator M χ (z.1, r)) 0 z.2
  rw [sub_zero, ← remainder] at first_difference
  rw [first_difference]
  simp [numerator, endpoint, hχ]

theorem remainder_eq_quotient (M : Point → ℂ) (χ : ℝ → ℝ) (hχ : χ 0 = 1)
    {z : Point} (hz : z.2 ≠ 0) : remainder M χ z = numerator M χ z / (z.2 : ℂ) := by
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hz)).mpr
  rw [mul_comm]
  change z.2 • remainder M χ z = numerator M χ z
  rw [numerator, eq_sub_iff_add_eq, add_comm]
  exact (exact_split M χ hχ z).symm

theorem remainder_zero (M : Point → ℂ) (χ : ℝ → ℝ) (hχ : χ =ᶠ[𝓝 (0 : ℝ)] 1) (x : Angles) :
    remainder M χ (x, 0) = deriv (fun r => M (x, r)) 0 := by
  have near_zero : (fun r => numerator M χ (x, r)) =ᶠ[𝓝 (0 : ℝ)]
      fun r => M (x, r) - endpoint M x := by
    filter_upwards [hχ] with r plateau
    simp [numerator, plateau]
  rw [remainder, dslope_same, near_zero.deriv_eq, deriv_sub_const]

private theorem hasDerivAt_ratioLine {F : Point → ℂ} {x : Angles} {r : ℝ}
    (differentiable : DifferentiableAt ℝ F (x, r)) :
    HasDerivAt (fun u => F (x, u)) (ratioDerivative F (x, r)) r := by
  have line : HasDerivAt (fun u : ℝ => (x, u)) ((0 : Angles), (1 : ℝ)) r :=
    (hasDerivAt_const r x).prodMk (hasDerivAt_id r)
  exact differentiable.hasFDerivAt.comp_hasDerivAt r line

theorem remainder_eq_integral {U : Set Angles} {a b : ℝ} (hU : IsOpen U)
    (ha : a < 0) (hb : 0 < b) (M : Point → ℂ) (χ : ℝ → ℝ) (hχ : χ 0 = 1)
    (hN : ContDiffOn ℝ 1 (numerator M χ) (Window U a b)) {z : Point} (hz : z ∈ Window U a b) :
    remainder M χ z = ∫ t in (0 : ℝ)..1, ratioDerivative (numerator M χ) (ratioScale t z) := by
  let N := numerator M χ
  let D := Window U a b
  have open_window : IsOpen D := hU.prod isOpen_Ioo
  have differentiable (w : Point) (hw : w ∈ D) : DifferentiableAt ℝ N w :=
    ((hN.differentiableOn (by norm_num)) w hw).differentiableAt (open_window.mem_nhds hw)
  by_cases zero : z.2 = 0
  · have zero_in_window : (z.1, (0 : ℝ)) ∈ D := ⟨hz.1, ha, hb⟩
    have remainder_at_zero : remainder M χ z = deriv (fun r => N (z.1, r)) 0 := by
      rw [remainder, zero, dslope_same]
    rw [remainder_at_zero, (hasDerivAt_ratioLine (differentiable _ zero_in_window)).deriv]
    simp [zero, N]
  · let line (t : ℝ) : Point := (z.1, t * z.2)
    have in_window : MapsTo line Time D := by
      intro t ht
      simpa only [line, ratioScale_apply] using ratioScale_mapsTo ha hb ht hz
    have continuous_line : Continuous line := by dsimp only [line]; fun_prop
    have continuous_derivative : ContinuousOn (ratioDerivative N) D :=
      ((hN.fderiv_of_isOpen open_window (show (0 : WithTop ℕ∞) + 1 ≤ 1 by simp)).clm_apply
        contDiffOn_const).continuousOn
    have on_segment := continuous_derivative.comp continuous_line.continuousOn in_window
    have deriv_along (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun u : ℝ => N (line u)) (z.2 • ratioDerivative N (line t)) t := by
      rw [uIcc_of_le zero_le_one] at ht
      exact (hasDerivAt_ratioLine (differentiable _ (in_window ht))).scomp t (hasDerivAt_mul_const z.2)
    have integrable : IntervalIntegrable (fun t => z.2 • ratioDerivative N (line t)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      exact (continuousOn_const : ContinuousOn (fun _ : ℝ => z.2) Time).smul on_segment
    have fundamental := intervalIntegral.integral_eq_sub_of_hasDerivAt deriv_along integrable
    rw [intervalIntegral.integral_smul] at fundamental
    have integral_eq : z.2 • (∫ t in (0 : ℝ)..1, ratioDerivative N (ratioScale t z)) = N z := by
      simpa [line, N, numerator, endpoint, hχ, ratioScale_apply] using fundamental
    have quotient : z.2 • remainder M χ z = N z := by
      rw [remainder_eq_quotient M χ hχ zero]
      change (z.2 : ℂ) * (N z / (z.2 : ℂ)) = N z
      exact mul_div_cancel₀ (N z) (Complex.ofReal_ne_zero.mpr zero)
    exact (smul_right_injective ℂ zero) (quotient.trans integral_eq.symm)

theorem remainder_eq_integral_on_plateau {U : Set Angles} {a b : ℝ} (hU : IsOpen U)
    (ha : a < 0) (hb : 0 < b) (M : Point → ℂ) (χ : ℝ → ℝ)
    (hχ : χ =ᶠ[𝓝 (0 : ℝ)] 1) (hM : ContDiffOn ℝ 1 M (Window U a b))
    {z : Point} (hz : z ∈ Window U a b) (hone : χ z.2 = 1) :
    remainder M χ z = ∫ t in (0 : ℝ)..1, ratioDerivative M (ratioScale t z) := by
  let D := Window U a b
  let N := numerator M (fun _ => 1)
  have open_window : IsOpen D := hU.prod isOpen_Ioo
  have smooth_numerator : ContDiffOn ℝ 1 N D := by
    have smooth_endpoint := (hM.comp_continuousLinearMap (ratioScale 0)).mono
      (ratioScale_mapsTo ha hb ⟨le_rfl, zero_le_one⟩)
    change ContDiffOn ℝ 1 (fun p : Point => M p - (1 : ℝ) • M (p.1, 0)) D
    simpa only [one_smul, Function.comp_def, ratioScale_apply, zero_mul] using hM.sub smooth_endpoint
  have identical_remainder : remainder M χ z = remainder M (fun _ => 1) z := by
    by_cases zero : z.2 = 0
    · have z_at_zero : (z.1, (0 : ℝ)) = z := Prod.ext rfl zero.symm
      rw [← z_at_zero, remainder_zero M χ hχ, remainder_zero M (fun _ => 1) EventuallyEq.rfl]
    · rw [remainder_eq_quotient M χ hχ.eq_of_nhds zero, remainder_eq_quotient M (fun _ => 1) rfl zero]
      simp [numerator, hone]
  rw [identical_remainder, remainder_eq_integral hU ha hb M (fun _ => 1) rfl smooth_numerator hz]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  let w := ratioScale t z
  have hw : w ∈ D := ratioScale_mapsTo ha hb ht hz
  have differentiable_numerator : DifferentiableAt ℝ N (w.1, w.2) :=
    ((smooth_numerator.differentiableOn (by norm_num)) w hw).differentiableAt (open_window.mem_nhds hw)
  have differentiable_symbol : DifferentiableAt ℝ M (w.1, w.2) :=
    ((hM.differentiableOn (by norm_num)) w hw).differentiableAt (open_window.mem_nhds hw)
  change ratioDerivative N (w.1, w.2) = ratioDerivative M (w.1, w.2)
  rw [← (hasDerivAt_ratioLine differentiable_numerator).deriv, ← (hasDerivAt_ratioLine differentiable_symbol).deriv]
  simp only [N, numerator, one_smul, deriv_sub_const]

theorem remainder_tsupport_subset_numerator (M : Point → ℂ) (χ : ℝ → ℝ) (hχ : χ 0 = 1) :
    tsupport (remainder M χ) ⊆ tsupport (numerator M χ) := by
  apply closure_minimal ?_ isClosed_closure
  intro z hz
  by_contra outside
  apply hz
  by_cases zero : z.2 = 0
  · have line_continuous : Continuous (fun r : ℝ => (z.1, r)) := by fun_prop
    have line_at_zero : Tendsto (fun r : ℝ => (z.1, r)) (𝓝 0) (𝓝 z) := by
      simpa only [← zero] using line_continuous.continuousAt.tendsto
    have vanishes : (fun r : ℝ => numerator M χ (z.1, r)) =ᶠ[𝓝 (0 : ℝ)] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp outside).comp_tendsto line_at_zero
    rw [remainder, zero, dslope_same, vanishes.deriv_eq, deriv_zero]
    rfl
  · rw [remainder_eq_quotient M χ hχ zero, image_eq_zero_of_notMem_tsupport outside, zero_div]

theorem remainder_tsupport_subset (M : Point → ℂ) (χ : ℝ → ℝ) (hχ : χ 0 = 1) :
    tsupport (remainder M χ) ⊆ tsupport M ∪
      (Prod.snd ⁻¹' tsupport χ ∩ Prod.fst ⁻¹' tsupport (endpoint M)) := by
  refine (remainder_tsupport_subset_numerator M χ hχ).trans (closure_minimal ?_ ?_)
  · intro z supported
    by_contra outside
    rcases not_or.mp outside with ⟨symbol_outside, product_outside⟩
    rw [mem_inter_iff, mem_preimage, mem_preimage] at product_outside
    have symbol_zero := image_eq_zero_of_notMem_tsupport symbol_outside
    apply supported
    rcases not_and_or.mp product_outside with cutoff_outside | endpoint_outside
    · simp [numerator, symbol_zero, image_eq_zero_of_notMem_tsupport cutoff_outside]
    · simp [numerator, symbol_zero, image_eq_zero_of_notMem_tsupport endpoint_outside]
  · exact isClosed_closure.union ((isClosed_closure.preimage continuous_snd).inter
      (isClosed_closure.preimage continuous_fst))

end AnalysisFormalization.Analysis.LowRatio
