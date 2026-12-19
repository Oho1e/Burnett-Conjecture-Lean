module

public import AnalysisFormalization.Geometry.ConnectionDifference
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open MeasureTheory Set
open AnalysisFormalization.Geometry.ConnectionDifference AnalysisFormalization.RicciSymbol
open scoped ContDiff Interval BigOperators

abbrev E := CoordinateSpace

/-- The cutoff equals one when the input frequency is at most one eighth of the reference frequency. -/
def lowWeight (η ξ : E) : ℝ :=
  Real.smoothTransition ((‖ξ‖ ^ 2 - 16 * ‖η‖ ^ 2) / ((48 / 65 : ℝ) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2)))

private theorem denominator_pos (η ξ : E) (h : η ≠ 0 ∨ ξ ≠ 0) :
    0 < (48 / 65 : ℝ) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) := by
  refine mul_pos (by norm_num) ?_
  rcases h with h | h
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h)) (sq_nonneg _)

theorem lowWeight_eq_one {η ξ : E} (hξ : ξ ≠ 0) (h : 8 * ‖η‖ ≤ ‖ξ‖) :
    lowWeight η ξ = 1 := by
  have squares : (8 * ‖η‖) ^ 2 ≤ ‖ξ‖ ^ 2 := by
    exact sq_le_sq' (by linarith [norm_nonneg η, norm_nonneg ξ]) h
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (denominator_pos η ξ (Or.inr hξ))).mpr
  nlinarith only [squares]

theorem lowWeight_eq_zero {η ξ : E} (h : ‖ξ‖ ≤ 4 * ‖η‖) : lowWeight η ξ = 0 := by
  have squares : ‖ξ‖ ^ 2 ≤ (4 * ‖η‖) ^ 2 := by
    exact sq_le_sq' (by linarith [norm_nonneg η, norm_nonneg ξ]) h
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith only [squares]) (by positivity)

theorem lowWeight_scale (t : ℝ) (ht : 0 < t) (η ξ : E) :
    lowWeight (t • η) (t • ξ) = lowWeight η ξ := by
  unfold lowWeight
  congr 1
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  calc
    _ = (t ^ 2 * (‖ξ‖ ^ 2 - 16 * ‖η‖ ^ 2)) /
        (t ^ 2 * ((48 / 65 : ℝ) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2))) := by congr 1 <;> ring
    _ = _ := mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne')

theorem lowWeight_contDiffOn :
    ContDiffOn ℝ ∞ (fun p : E × E => lowWeight p.1 p.2) {p | p ≠ 0} := by
  have first : ContDiff ℝ ∞ (fun p : E × E => ‖p.1‖ ^ 2) := contDiff_fst.norm_sq ℝ
  have second : ContDiff ℝ ∞ (fun p : E × E => ‖p.2‖ ^ 2) := contDiff_snd.norm_sq ℝ
  apply Real.smoothTransition.contDiff.comp_contDiffOn
  refine (second.sub (contDiff_const.mul first)).contDiffOn.div
    ((contDiff_const.mul (second.add first)).contDiffOn) ?_
  intro p hp
  have nonzero : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra! h
    exact hp (Prod.ext h.1 h.2)
  exact (denominator_pos p.1 p.2 nonzero).ne'

theorem segment_norm_lower {η ξ : E} (h : lowWeight η ξ ≠ 0) {t : ℝ} (ht : t ∈ Icc 0 1) :
    3 * ‖ξ‖ / 4 ≤ ‖ξ + t • η‖ ∧ ξ + t • η ≠ 0 := by
  have separated : 4 * ‖η‖ < ‖ξ‖ :=
    lt_of_not_ge fun bad => h (lowWeight_eq_zero bad)
  have offset : ‖t • η‖ ≤ ‖η‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg η)
  have reverse_triangle : ‖ξ‖ ≤ ‖ξ + t • η‖ + ‖t • η‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (ξ + t • η) (t • η)
  have positive : 0 < ‖ξ + t • η‖ := by linarith [norm_nonneg η]
  exact ⟨by linarith, norm_pos_iff.mp positive⟩

/-- Resolve the angular coefficient into components along the frequency. -/
def angularComponent (b : E → ℝ) (j : Index) (ζ : E) : ℝ := b ζ * ζ j / ‖ζ‖ ^ 2

theorem sum_angularComponent (b : E → ℝ) (hb0 : b 0 = 0) (ζ : E) :
    ∑ j, ζ j * angularComponent b j ζ = b ζ := by
  by_cases hz : ζ = 0
  · simp [hz, hb0, angularComponent]
  · have squaredNorm : (∑ j, (ζ j) ^ 2) = ‖ζ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    calc
      _ = (b ζ / ‖ζ‖ ^ 2) * ∑ j, (ζ j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold angularComponent
        ring
      _ = _ := by rw [squaredNorm]; field_simp [norm_ne_zero_iff.mpr hz]

def derivComponent (b : E → ℝ) (j : Index) (η ξ : E) : ℝ :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ b (ξ + t • η) (coordinateBasis j)

private theorem integral_eval (D : ℝ → E →L[ℝ] ℝ)
    (hD : ContinuousOn D [[(0 : ℝ), 1]]) (η : E) :
    (∑ j, η j * ∫ t in (0 : ℝ)..1, D t (coordinateBasis j)) =
      ∫ t in (0 : ℝ)..1, D t η := by
  have summandIntegrable (j : Index) :
      IntervalIntegrable (fun t => η j * D t (coordinateBasis j)) volume 0 1 :=
    (continuousOn_const.mul (hD.clm_apply continuousOn_const)).intervalIntegrable
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum (fun j _ => summandIntegrable j)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simpa only [map_sum, map_smul, smul_eq_mul, coordinateBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] using
    congrArg (D t) (coordinateBasis.sum_repr η)

theorem low_difference (b : E → ℝ) (hb : ContDiffOn ℝ ∞ b {x | x ≠ 0}) {η ξ : E}
    (h : lowWeight η ξ ≠ 0) :
    (∑ j, η j * derivComponent b j η ξ) = b (η + ξ) - b ξ := by
  let path (t : ℝ) := ξ + t • η
  have openPunctured : IsOpen {x : E | x ≠ 0} := isClosed_singleton.isOpen_compl
  have staysPunctured : MapsTo path [[(0 : ℝ), 1]] {x | x ≠ 0} := by
    rw [uIcc_of_le zero_le_one]
    exact fun _ ht => (segment_norm_lower h ht).2
  have pathDerivative (t : ℝ) : HasDerivAt path η t := by
    simpa [path] using ((hasDerivAt_id t).smul_const η).const_add ξ
  have fderivContinuous : ContinuousOn (fun t => fderiv ℝ b (path t)) [[(0 : ℝ), 1]] :=
    (hb.continuousOn_fderiv_of_isOpen openPunctured (by simp)).comp
      (fun t _ => (pathDerivative t).continuousAt.continuousWithinAt) staysPunctured
  have derivative (t : ℝ) (ht : t ∈ [[(0 : ℝ), 1]]) :
      HasDerivAt (b ∘ path) (fderiv ℝ b (path t) η) t := by
    have differentiable := (hb.differentiableOn (by simp) (path t) (staysPunctured ht)).differentiableAt
      (openPunctured.mem_nhds (staysPunctured ht))
    exact differentiable.hasFDerivAt.comp_hasDerivAt t (pathDerivative t)
  calc
    _ = ∫ t in (0 : ℝ)..1, fderiv ℝ b (path t) η :=
      integral_eval _ fderivContinuous η
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt derivative
        ((fderivContinuous.clm_apply continuousOn_const).intervalIntegrable)]
      simp [path, add_comm]

def lowSymbol (b : E → ℝ) (j : Index) (η ξ : E) : ℝ :=
  lowWeight η ξ * derivComponent b j η ξ

def productSymbol (j : Index) (η ξ : E) : ℝ :=
  (1 - lowWeight η ξ) * ((η + ξ) j) / ‖η‖

def inputSymbol (j : Index) (η ξ : E) : ℝ :=
  (1 - lowWeight η ξ) * (ξ j) / ‖η‖

private theorem weighted_angular (b : E → ℝ) (hb0 : b 0 = 0) (z : E)
    (weight scale : ℝ) (nonzero : scale ≠ 0) :
    (∑ j, angularComponent b j z * (weight * z j / scale) * scale) = weight * b z := by
  rw [← sum_angularComponent b hb0 z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, div_mul_cancel₀ _ nonzero]
  ring

theorem commutator_symbol_eq (b : E → ℝ) (hb : ContDiffOn ℝ ∞ b {x | x ≠ 0}) (hb0 : b 0 = 0)
    (η ξ : E) :
    b (η + ξ) - b ξ =
      (∑ j, η j * lowSymbol b j η ξ) +
      (∑ j, angularComponent b j (η + ξ) * productSymbol j η ξ * ‖η‖) -
      ∑ j, inputSymbol j η ξ * ‖η‖ * angularComponent b j ξ := by
  by_cases hη : η = 0
  · simp [hη, lowSymbol]
  have low :
      (∑ j, η j * lowSymbol b j η ξ) = lowWeight η ξ * (b (η + ξ) - b ξ) := by
    by_cases h : lowWeight η ξ = 0
    · simp [lowSymbol, h]
    · rw [← low_difference b hb h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  have high (z : E) :
      (∑ j, angularComponent b j z * ((1 - lowWeight η ξ) * z j / ‖η‖) * ‖η‖) =
        (1 - lowWeight η ξ) * b z :=
    weighted_angular b hb0 z _ _ (norm_ne_zero_iff.mpr hη)
  have product :
      (∑ j, angularComponent b j (η + ξ) * productSymbol j η ξ * ‖η‖) =
        (1 - lowWeight η ξ) * b (η + ξ) := high (η + ξ)
  have input :
      (∑ j, inputSymbol j η ξ * ‖η‖ * angularComponent b j ξ) =
        (1 - lowWeight η ξ) * b ξ := by
    rw [← high ξ]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold inputSymbol
    ring
  rw [low, product, input]
  ring

end AnalysisFormalization.A02.FrequencySplit
