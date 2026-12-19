module

public import AnalysisFormalization.Analysis.AllScaleTransfer.PositiveRatioFTC
public import AnalysisFormalization.Analysis.AllScaleTransfer.FiniteRatioIntegralIoc
public import AnalysisFormalization.Analysis.AllScaleTransfer.LowRatioBounds

@[expose] public section

/-! # One-sided derivative estimates for the ratio remainder -/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

namespace AnalysisFormalization.Analysis.LowRatio

open Set MeasureTheory
open scoped ContDiff Interval

/-- The positive plateau remainder has the derivative budget of the
ratio derivative. The value at ratio zero enters through the continuous trace. -/
theorem remainder_jets_on_positive_plateau {U : Set Angles} {b : ℝ} (hU : IsOpen U)
    (M : Point → ℂ) (χ : ℝ → ℝ) (hχ : χ 0 = 1)
    (hPlateau : ∀ r ∈ Ioo (0 : ℝ) b, χ r = 1)
    (hTrace : ContinuousOn M (U ×ˢ Ico (0 : ℝ) b))
    (hM : ContDiffOn ℝ 100 M (Window U 0 b)) (B : ℝ)
    (hBudget : ∀ n ≤ 100, ∀ z ∈ Window U 0 b, ‖iteratedFDeriv ℝ n M z‖ ≤ B) :
    ContDiffOn ℝ 99 (remainder M χ) (Window U 0 b) ∧
      ∀ n ≤ 99, ∀ z ∈ Window U 0 b, ‖iteratedFDeriv ℝ n (remainder M χ) z‖ ≤ B := by
  let D := Window U 0 b
  let F := ratioDerivative M
  let slice (t : ℝ) : Point → ℂ := F ∘ ratioScale t
  have open_D : IsOpen D := hU.prod isOpen_Ioo
  have smooth_derivative : ContDiffOn ℝ 99 (fderiv ℝ M) D := hM.fderiv_of_isOpen open_D (by norm_num)
  have smooth_F : ContDiffOn ℝ 99 F D := smooth_derivative.clm_apply contDiffOn_const
  have bound_F (j : ℕ) (hj : j ≤ 99) (z : Point) (hz : z ∈ D) :
      ‖iteratedFDeriv ℝ j F z‖ ≤ B := by
    have evaluate := norm_iteratedFDeriv_clm_apply_const
      (f := fderiv ℝ M) (c := ((0 : Angles), (1 : ℝ)))
      (smooth_derivative.contDiffAt (open_D.mem_nhds hz))
      (show (j : WithTop ℕ∞) ≤ 99 by exact_mod_cast hj)
    have unit_direction : ‖((0 : Angles), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    rw [unit_direction, one_mul, norm_iteratedFDeriv_fderiv] at evaluate
    exact evaluate.trans (hBudget (j + 1) (by omega) z hz)
  have smooth_slice (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : ContDiffOn ℝ 99 (slice t) D :=
    (smooth_F.comp_continuousLinearMap (ratioScale t)).mono (ratioScale_mapsTo_positiveWindow ht)
  have compose_jet (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (j : ℕ) (hj : j ≤ 99)
      (z : Point) (hz : z ∈ D) :
      iteratedFDeriv ℝ j (slice t) z =
        (iteratedFDeriv ℝ j F (ratioScale t z)).compContinuousLinearMap (fun _ => ratioScale t) := by
    have open_preimage := open_D.preimage (ratioScale t).continuous
    have image_mem := ratioScale_mapsTo_positiveWindow ht hz
    have order : (j : WithTop ℕ∞) ≤ 99 := by exact_mod_cast hj
    change iteratedFDeriv ℝ j (F ∘ ratioScale t) z = _
    rw [← iteratedFDerivWithin_of_isOpen j open_preimage image_mem,
      (ratioScale t).iteratedFDerivWithin_comp_right smooth_F open_D.uniqueDiffOn
        open_preimage.uniqueDiffOn image_mem order,
      iteratedFDerivWithin_of_isOpen j open_D image_mem]
  have time_continuity (j : ℕ) (hj : j ≤ 99) (z : Point) (hz : z ∈ D) :
      ContinuousOn (fun t => iteratedFDeriv ℝ j (slice t) z) (Ioc (0 : ℝ) 1) := by
    let A := ContinuousMultilinearMap ℝ (fun _ : Fin j => Point) ℂ
    let L := Point →L[ℝ] Point
    let compose (w : (Fin j → L) × A) := w.2.compContinuousLinearMap w.1
    have continuous_compose : Continuous compose :=
      continuousOn_univ.mp (ContinuousMultilinearMap.analyticOnNhd_uncurry_compContinuousLinearMap
        (𝕜 := ℝ) (t := univ)).continuousOn
    have continuous_jet : ContinuousOn (iteratedFDeriv ℝ j F) D :=
      (smooth_F.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) open_D.uniqueDiffOn).congr
        (fun _ hw => (iteratedFDerivWithin_of_isOpen j open_D hw).symm)
    have continuous_scaled_point : Continuous (fun t : ℝ => ratioScale t z) :=
      ratioScale_continuous.clm_apply continuous_const
    have continuous_scaled_jet := continuous_jet.comp continuous_scaled_point.continuousOn
      (show MapsTo (fun t => ratioScale t z) (Ioc (0 : ℝ) 1) D from
        fun _ ht => ratioScale_mapsTo_positiveWindow ht hz)
    have continuous_directions : Continuous (fun t : ℝ => fun _ : Fin j => ratioScale t) :=
      continuous_pi fun _ => ratioScale_continuous
    exact (continuous_compose.continuousOn.comp
      (continuous_directions.continuousOn.prodMk continuous_scaled_jet) (mapsTo_univ _ _)).congr
      (fun t ht => compose_jet t ht j hj z hz)
  have uniform (j : ℕ) (hj : j ≤ 99) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1)
      (z : Point) (hz : z ∈ D) : ‖iteratedFDeriv ℝ j (slice t) z‖ ≤ B := by
    rw [compose_jet t ht j hj z hz]
    have contraction := ratioScale_norm_le ⟨ht.1.le, ht.2⟩
    have product_le : (∏ _ : Fin j, ‖ratioScale t‖) ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) contraction
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) product_le).trans
        (bound_F j hj _ (ratioScale_mapsTo_positiveWindow ht hz)))
  obtain ⟨smooth_average, _, bound_average⟩ :=
    timeAverage_contDiffOn_and_jets_of_Ioc open_D 99 slice (fun _ => B) smooth_slice time_continuity uniform
  have same : EqOn (remainder M χ) (timeAverage slice) D := by
    intro z hz
    have first_bound (x : Point) (hx : x ∈ D) : ‖ratioDerivative M x‖ ≤ B := by
      simpa only [norm_iteratedFDeriv_zero] using bound_F 0 (by decide) x hx
    rw [remainder_eq_integral_on_positive_plateau hU M χ hχ hTrace (hM.of_le (by norm_num))
      B first_bound hz (hPlateau _ hz.2), timeAverage, intervalIntegral.integral_of_le zero_le_one,
      integral_Icc_eq_integral_Ioc]
    rfl
  refine ⟨smooth_average.congr same, ?_⟩
  intro j hj z hz
  rw [← iteratedFDerivWithin_of_isOpen j open_D hz, iteratedFDerivWithin_congr same hz j,
    iteratedFDerivWithin_of_isOpen j open_D hz]
  exact bound_average j hj z hz

/-- Restrict the one-sided differentiability budget to the positive window
and use the trace at its boundary. -/
theorem remainder_jets_of_oneSidedC100 {U : Set Angles} {b : ℝ} (hU : IsOpen U)
    (M : Point → ℂ) (χ : ℝ → ℝ) (hχ : χ 0 = 1)
    (hPlateau : ∀ r ∈ Ioo (0 : ℝ) b, χ r = 1)
    (hM : ContDiffOn ℝ 100 M (U ×ˢ Ico (0 : ℝ) b)) (B : ℝ)
    (hBudget : ∀ n ≤ 100, ∀ z ∈ U ×ˢ Ico (0 : ℝ) b,
      ‖iteratedFDerivWithin ℝ n M (U ×ˢ Ico (0 : ℝ) b) z‖ ≤ B) :
    ContDiffOn ℝ 99 (remainder M χ) (Window U 0 b) ∧
      ∀ n ≤ 99, ∀ z ∈ Window U 0 b, ‖iteratedFDeriv ℝ n (remainder M χ) z‖ ≤ B := by
  let D := Window U 0 b
  let S := U ×ˢ Ico (0 : ℝ) b
  have open_D : IsOpen D := hU.prod isOpen_Ioo
  have interior_subset : D ⊆ S := fun _ hz => ⟨hz.1, hz.2.1.le, hz.2.2⟩
  refine remainder_jets_on_positive_plateau hU M χ hχ hPlateau hM.continuousOn
    (hM.mono interior_subset) B ?_
  intro n hn z hz
  have intersection : S ∩ D = D := inter_eq_right.mpr interior_subset
  have bound := hBudget n hn z (interior_subset hz)
  rw [← iteratedFDerivWithin_inter_open open_D hz, intersection, iteratedFDerivWithin_of_isOpen n open_D hz] at bound
  exact bound

end AnalysisFormalization.Analysis.LowRatio
