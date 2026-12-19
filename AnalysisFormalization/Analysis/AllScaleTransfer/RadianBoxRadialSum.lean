module

public import AnalysisFormalization.Analysis.AllScaleTransfer.RadianBoxBlock
public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualIntegerRadialPartition

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A05

open Filter MeasureTheory
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A03 (spatialLatticeVector)
open AnalysisFormalization.A05.BoxFourier
open AnalysisFormalization.Analysis.CapFourier (radianTrilinearForm radianTrilinearWeight)
open scoped Topology

theorem radianTrilinearForm_const_mul (c : ℂ) (m : Joint → ℂ) (f g h : SchwartzMap E ℂ) :
    radianTrilinearForm (fun p => c * m p) f g h = c * radianTrilinearForm m f g h := by
  unfold radianTrilinearForm radianTrilinearWeight
  simp only [mul_assoc, integral_const_mul, Algebra.smul_def]
  ring

/-- Summing over the active radial scales preserves the summable Fourier-mode
majorant up to a factor of three. -/
theorem hasSum_radianTrilinearForm_radial_box_modes
    (P : ℝ) (hP : 0 < P) (a b d f g h : SchwartzMap E ℂ)
    (t u : ℝ) (ht : 0 < t) (v : ℤ → ℝ)
    (ha : ∀ ξ, a ξ ≠ 0 → 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 2)
    (G : BoxSpace → ℂ) (c : FourierModePair → ℂ) (hc : Summable fun k => ‖c k‖)
    (hSeries : ∀ ζ υ : E, a ζ ≠ 0 → b υ ≠ 0 →
      HasSum (fun k => c k * separatedBoxMode P k (joinedInputs ζ υ)) (G (joinedInputs ζ υ))) :
    let Z (j : ℤ) := radianBoxBlock a b d ((2 : ℝ)^(-j) * t) ((2 : ℝ)^(-j) * u) (v j) G
    let R (k : FourierModePair) (j : ℤ) := radianSeparatedWindowSymbol a b d
      ((2 : ℝ)^(-j) * t) ((2 : ℝ)^(-j) * u) (v j)
      ((1 / (2 * P)) • spatialLatticeVector k.1) ((1 / (2 * P)) • spatialLatticeVector k.2)
    HasSum (fun k => c k * radianTrilinearForm (fun p => ∑' j, R k j p) f g h)
      (radianTrilinearForm (fun p => ∑' j, Z j p) f g h) := by
  intro Z R
  let firstInput := fun (j : ℤ) (p : Joint) => ((2 : ℝ) ^ (-j) * t) • (tau⁻¹ • p.1)
  have active (p : Joint) : ∃ I : Finset ℤ, I.card ≤ 3 ∧ ∀ j ∉ I, a (firstInput j p) = 0 := by
    obtain ⟨I, hI, inside⟩ := exists_integer_radial_annulus_indices (t * ‖tau⁻¹ • p.1‖)
    refine ⟨I, hI, fun j hj => ?_⟩
    by_contra hn
    have bounds := ha _ hn
    have scaledNorm : ‖firstInput j p‖ = (2 : ℝ)^(-j) * (t * ‖tau⁻¹ • p.1‖) := by
      dsimp only [firstInput]
      rw [norm_smul, norm_mul, Real.norm_of_nonneg (zpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (-j)),
        Real.norm_of_nonneg ht.le, mul_assoc]
    rw [scaledNorm] at bounds
    exact hj (inside j bounds.1 bounds.2)
  have zeroBlock (j : ℤ) (p : Joint) (hz : a (firstInput j p) = 0) : Z j p = 0 := by
    dsimp only [firstInput] at hz
    simp only [Z, radianBoxBlock, hz, zero_mul, mul_zero]
  have zeroMode (k : FourierModePair) (j : ℤ) (p : Joint) (hz : a (firstInput j p) = 0) :
      R k j p = 0 := by
    dsimp only [firstInput] at hz
    simp only [R, radianSeparatedWindowSymbol_eq_boxMode P hP, radianBoxBlock, hz, zero_mul, mul_zero]
  let B := SchwartzMap.seminorm ℝ 0 0 a * SchwartzMap.seminorm ℝ 0 0 b *
    SchwartzMap.seminorm ℝ 0 0 d
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have modeContinuous (k : FourierModePair) (j : ℤ) : Continuous (R k j) :=
    continuous_radianBoxBlock_mode P hP a b d _ _ _ k
  have radialSumMeasurable (k : FourierModePair) : Measurable (fun p => ∑' j, R k j p) := by
    apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℤ))
      (f := fun I p => ∑ j ∈ I, R k j p)
    · intro I
      exact (continuous_finsetSum I fun j _ => modeContinuous k j).measurable
    · rw [tendsto_pi_nhds]
      intro p
      obtain ⟨I, _, vanish⟩ := active p
      have radialHasSum : HasSum (fun j => R k j p) (∑' j, R k j p) :=
        (summable_of_ne_finset_zero (fun j hj => zeroMode k j p (vanish j hj))).hasSum
      exact radialHasSum
  have radialSumBound (k : FourierModePair) (p : Joint) : ‖∑' j, R k j p‖ ≤ 3 * B := by
    obtain ⟨I, hI, vanish⟩ := active p
    rw [tsum_eq_sum (s := I) (fun j hj => zeroMode k j p (vanish j hj))]
    calc
      _ ≤ ∑ j ∈ I, B :=
        norm_sum_le_of_le _ fun j _ => norm_radianBoxBlock_mode_le P hP a b d _ _ _ k p
      _ = (I.card : ℝ) * B := by simp
      _ ≤ 3 * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hI) hB
  let F (k : FourierModePair) (p : Joint) := c k * ∑' j, R k j p
  have pointwise (p : Joint) : HasSum (fun k => F k p) (∑' j, Z j p) := by
    obtain ⟨I, _, vanish⟩ := active p
    have truncates (k : FourierModePair) : (∑' j, R k j p) = ∑ j ∈ I, R k j p :=
      tsum_eq_sum (fun j hj => zeroMode k j p (vanish j hj))
    rw [tsum_eq_sum (s := I) (fun j hj => zeroBlock j p (vanish j hj))]
    simp only [F, truncates, Finset.mul_sum]
    have modeSum (j : ℤ) (_ : j ∈ I) : HasSum (fun k => c k * R k j p) (Z j p) :=
      hasSum_radianBoxBlock_modes_at P hP a b d _ _ _ G c hSeries p
    simpa only [Finset.sum_fn] using hasSum_sum modeSum
  have hMeas (k : FourierModePair) : AEStronglyMeasurable (F k) volume :=
    ((radialSumMeasurable k).const_mul (c k)).aestronglyMeasurable
  have majorant (k : FourierModePair) (p : Joint) : ‖F k p‖ ≤ ‖c k‖ * (3 * B) := by
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (radialSumBound k p) (norm_nonneg _)
  have integrated := radianTrilinearForm_hasSum_of_symbol_expansion F (fun p => ∑' j, Z j p)
    (fun k => ‖c k‖ * (3 * B)) hMeas (hc.mul_right _) majorant (Eventually.of_forall pointwise) f g h
  simpa only [F, radianTrilinearForm_const_mul] using integrated

end AnalysisFormalization.A05
