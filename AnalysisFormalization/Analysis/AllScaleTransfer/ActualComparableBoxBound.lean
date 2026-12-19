module

public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualComparableBoxPartition
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 6700000

noncomputable section

namespace AnalysisFormalization.A05

open Filter Finset Metric MeasureTheory Set
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A05.BoxFourier
open AnalysisFormalization.Analysis.CapFourier AnalysisFormalization.Analysis.ProjectiveNullCaps
open scoped ContDiff Topology

private theorem ae_second_frequency_ne_zero :
    ∀ᵐ p ∂(volume : Measure Joint), p.2 ≠ (0 : E) := by
  rw [Measure.volume_eq_prod E E]
  refine (Measure.ae_prod_iff_ae_ae
    (isOpen_ne_fun continuous_snd continuous_const).measurableSet).mpr ?_
  exact Eventually.of_forall fun _ => by simp [ae_iff]

private theorem fixedShiftMask_continuous (d : SchwartzMap E ℂ) (k j : ℤ) :
    Continuous (radianFixedShiftBoxBlock d (fun _ => 1) k j) := by
  have bumpSmooth : ContDiff ℝ ∞ (radialBallBump : E → ℝ) := radialBallBump.contDiff
  have low (r : ℝ) : Continuous (radialLowCutoff r) := by
    change Continuous (fun x : E => radialBallBump (r⁻¹ • x))
    exact bumpSmooth.continuous.comp (show Continuous (fun x : E => r⁻¹ • x) by fun_prop)
  have window (i : ℤ) : Continuous (fun p : E => (integerRadialWindow i p : ℂ)) :=
    Complex.continuous_ofReal.comp ((low _).sub (low _))
  have third : Continuous (fun p : Joint => d ((2 : ℝ)^(-j) • -(p.1+p.2))) :=
    d.continuous.comp (show Continuous (fun p : Joint => (2 : ℝ)^(-j) • -(p.1+p.2)) by fun_prop)
  unfold radianFixedShiftBoxBlock
  exact continuous_const.mul
    (((window (j+k)).comp continuous_fst).mul ((window j).comp continuous_snd) |>.mul third)

private theorem joined_active_mem_box (P : ℝ) (hP : 4 < P)
    (ζ υ : E) (hζ : ‖ζ‖ < 2) (hυ : ‖υ‖ < 2) :
    joinedInputs ζ υ ∈ ball (0 : BoxSpace) P := by
  have hSquare : ‖joinedInputs ζ υ‖^2 = ‖ζ‖^2 + ‖υ‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq ζ, EuclideanSpace.norm_sq_eq υ,
      Fintype.sum_sum_type]
    rfl
  have joinedBound : ‖joinedInputs ζ υ‖ ≤ 4 := by
    by_contra! h
    have hζ' : ‖ζ‖^2 ≤ 4 := by nlinarith [norm_nonneg ζ, mul_nonneg (norm_nonneg ζ) (sub_nonneg.mpr hζ.le)]
    have hυ' : ‖υ‖^2 ≤ 4 := by nlinarith [norm_nonneg υ, mul_nonneg (norm_nonneg υ) (sub_nonneg.mpr hυ.le)]
    nlinarith only [hSquare, hζ', hυ', h, sq_nonneg (‖joinedInputs ζ υ‖ - 4)]
  exact mem_ball_zero_iff.mpr (joinedBound.trans_lt hP)

/-- Uniform trilinear estimate from the normalized box profiles of the actual
comparable-frequency symbol on the active radial windows. -/
theorem exists_radianComparable_box_bound {ϑ : ℝ → ℝ}
    (hCut : ∀ t : ℝ, 1 ≤ t → ϑ t = 0)
    (hFlat : ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → ϑ t = 1)
    (P κ L U : ℝ) (hP : 4 < P) (hκ : 0 < κ) (hκsmall : κ < 1/16)
    (hL : 0 < L) (hU : 0 < U) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (A : E ≃L[ℝ] E) (m : Joint → ℂ),
      (∀ p, m p ≠ 0 →
        let w := -(p.1+p.2)
        comparableSlotWeight ϑ κ (A p.1) (A p.2) (A w) ≠ 0 ∧
        (L*‖p.1‖ ≤ ‖A p.1‖ ∧ ‖A p.1‖ ≤ U*‖p.1‖) ∧
        (L*‖p.2‖ ≤ ‖A p.2‖ ∧ ‖A p.2‖ ≤ U*‖p.2‖) ∧
        (L*‖w‖ ≤ ‖A w‖ ∧ ‖A w‖ ≤ U*‖w‖)) →
      (∀ t : ℝ, 0 < t → ∀ p : Joint, m (t • p) = m p) →
      AEStronglyMeasurable m volume →
      let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
      ∀ (G : ℤ → BoxSpace → ℂ) (B : ℝ), 0 ≤ B →
      (∀ k ∈ I, ContDiffOn ℝ 100 (G k) (ball (0 : BoxSpace) P)) →
      (∀ k ∈ I, ∀ n ≤ 40, ∀ z ∈ ball (0 : BoxSpace) P, ‖iteratedFDeriv ℝ n (G k) z‖ ≤ B) →
      (∀ k ∈ I, ∀ ζ υ : E, endpointHighProfile ζ ≠ 0 → endpointHighProfile υ ≠ 0 →
        G k (joinedInputs ζ υ) = m ((2 : ℝ)^k • ζ, υ)) →
      ∀ f g w : SchwartzMap E ℂ,
        ‖radianTrilinearForm m f g w‖ ≤ C * B * (triLpMass f g w 3 3 3).toReal := by
  obtain ⟨N, partition⟩ :=
    exists_comparable_fixedShift_box_partition hCut hFlat κ L U hκ hκsmall hL hU
  let d := comparableRadialThirdProfile κ L U hκ hL hU
  obtain ⟨C, hC, fixedShiftBound⟩ := exists_radianFixedShift_box_forms_bound P hP d
  let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
  refine ⟨N, (I.card : ℝ)*C, by positivity, ?_⟩
  intro A m hSupp hHom hMeas _ G B hB hSmooth hJets hMatches f g w
  let F (k : ↑I) (p : Joint) := ∑' j : ℤ, radianFixedShiftBoxBlock d (G k) k j p
  let mask (k j : ℤ) := radianFixedShiftBoxBlock d (fun _ => 1) k j
  have outside {p : Joint} {Q : Finset ℤ} (hQ : ∀ j ∉ Q, integerRadialWindow j p.2 = 0)
      (k : ℤ) (profile : BoxSpace → ℂ) {j : ℤ} (hj : j ∉ Q) :
      radianFixedShiftBoxBlock d profile k j p = 0 := by
    simp only [radianFixedShiftBoxBlock, hQ j hj, Complex.ofReal_zero, mul_zero, zero_mul]
  have active (i : ℤ) (x : E) (hx : integerRadialWindow i x ≠ 0) :
      endpointHighProfile ((2 : ℝ)^(-i) • x) ≠ 0 := by
    rw [endpointHighProfile_eq_integerRadialWindow]
    exact_mod_cast hx
  have factoredBlock (k : ↑I) (j : ℤ) (p : Joint) :
      radianFixedShiftBoxBlock d (G k) k j p = m p * mask k j p := by
    by_cases hFirst : integerRadialWindow (j+(k : ℤ)) p.1 = 0
    · simp only [radianFixedShiftBoxBlock, mask, hFirst, Complex.ofReal_zero, mul_zero, zero_mul]
    by_cases hSecond : integerRadialWindow j p.2 = 0
    · simp only [radianFixedShiftBoxBlock, mask, hSecond, Complex.ofReal_zero, mul_zero, zero_mul]
    let ζ := (2 : ℝ)^(-(j+(k : ℤ))) • p.1
    let υ := (2 : ℝ)^(-j) • p.2
    have two_ne : (2 : ℝ) ≠ 0 := by norm_num
    have dilate : (2 : ℝ)^j • ((2 : ℝ)^(k : ℤ) • ζ, υ) = p := by
      apply Prod.ext
      · change (2 : ℝ)^j • ((2 : ℝ)^(k : ℤ) • ((2 : ℝ)^(-(j+(k : ℤ))) • p.1)) = p.1
        rw [smul_smul, smul_smul, ← zpow_add₀ two_ne, ← zpow_add₀ two_ne,
          add_neg_cancel, zpow_zero, one_smul]
      · change (2 : ℝ)^j • ((2 : ℝ)^(-j) • p.2) = p.2
        rw [smul_smul, ← zpow_add₀ two_ne, add_neg_cancel, zpow_zero, one_smul]
    have profile : G k (joinedInputs ζ υ) = m p := calc
      _ = m ((2 : ℝ)^(k : ℤ) • ζ, υ) :=
        hMatches k k.property ζ υ (active _ _ hFirst) (active _ _ hSecond)
      _ = m ((2 : ℝ)^j • ((2 : ℝ)^(k : ℤ) • ζ, υ)) := (hHom _ (by positivity) _).symm
      _ = _ := congrArg m dilate
    change G k (joinedInputs ζ υ) * _ = m p * (1 * _)
    rw [profile, one_mul]
  have factored (k : ↑I) (p : Joint) : F k p = m p * ∑' j : ℤ, mask k j p := by
    rw [← tsum_mul_left]
    exact tsum_congr fun j => factoredBlock k j p
  have maskMeasurable (k : ℤ) : Measurable (fun p => ∑' j : ℤ, mask k j p) := by
    apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℤ))
      (f := fun Q p => ∑ j ∈ Q, mask k j p)
    · intro Q
      exact (continuous_finsetSum Q (fun j _ => fixedShiftMask_continuous d k j)).measurable
    · rw [tendsto_pi_nhds]
      intro p
      obtain ⟨Q, _, hQ⟩ := exists_integerRadialWindow_support_card_le_three p.2
      have hSum : HasSum (fun j : ℤ => mask k j p) (∑' j : ℤ, mask k j p) :=
        (summable_of_ne_finset_zero (s := Q)
          (fun j hj => outside hQ k (fun _ => 1) hj)).hasSum
      exact hSum
  have termsMeasurable (k : ↑I) : AEStronglyMeasurable (F k) volume := by
    rw [funext (factored k)]
    exact hMeas.mul (maskMeasurable k).aestronglyMeasurable
  let D := SchwartzMap.seminorm ℝ 0 0 endpointHighProfile
  let W := SchwartzMap.seminorm ℝ 0 0 d
  let M := B*(D*D*W)
  have hD : 0 ≤ D := apply_nonneg _ _
  have hW : 0 ≤ W := apply_nonneg _ _
  have hM : 0 ≤ M := by unfold M; positivity
  have windowBound (i : ℤ) (x : E) : ‖(integerRadialWindow i x : ℂ)‖ ≤ D := by
    rw [← endpointHighProfile_eq_integerRadialWindow]
    exact endpointHighProfile.norm_le_seminorm ℝ _
  have blockBound (k : ↑I) (j : ℤ) (p : Joint) :
      ‖radianFixedShiftBoxBlock d (G k) k j p‖ ≤ M := by
    by_cases hFirst : integerRadialWindow (j+(k : ℤ)) p.1 = 0
    · simpa only [radianFixedShiftBoxBlock, hFirst, Complex.ofReal_zero, mul_zero, zero_mul,
        norm_zero] using hM
    by_cases hSecond : integerRadialWindow j p.2 = 0
    · simpa only [radianFixedShiftBoxBlock, hSecond, Complex.ofReal_zero, mul_zero, zero_mul,
        norm_zero] using hM
    let ζ := (2 : ℝ)^(-(j+(k : ℤ))) • p.1
    let υ := (2 : ℝ)^(-j) • p.2
    have inBox : joinedInputs ζ υ ∈ ball (0 : BoxSpace) P :=
      joined_active_mem_box P hP ζ υ
        (endpointHighProfile_properties.2.2 _ (active _ _ hFirst)).2
        (endpointHighProfile_properties.2.2 _ (active _ _ hSecond)).2
    have profileBound : ‖G k (joinedInputs ζ υ)‖ ≤ B := by
      simpa only [norm_iteratedFDeriv_zero] using hJets k k.property 0 (by decide) _ inBox
    have dBound : ‖d ((2 : ℝ)^(-j) • -(p.1+p.2))‖ ≤ W := d.norm_le_seminorm ℝ _
    dsimp only [radianFixedShiftBoxBlock, M]
    simp only [norm_mul]
    exact mul_le_mul profileBound
      (mul_le_mul (mul_le_mul (windowBound _ _) (windowBound _ _) (norm_nonneg _) hD)
        dBound (norm_nonneg _) (by positivity)) (by positivity) hB
  have termBound (k : ↑I) (p : Joint) : ‖F k p‖ ≤ 3*M := by
    obtain ⟨Q, hCard, hQ⟩ := exists_integerRadialWindow_support_card_le_three p.2
    dsimp only [F]
    rw [tsum_eq_sum (s := Q) (fun j hj => outside hQ k (G k) hj)]
    calc
      _ ≤ ∑ j ∈ Q, M := norm_sum_le_of_le _ (fun j _ => blockBound k j p)
      _ = (Q.card : ℝ)*M := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hM
  have sumSymbol : ∀ᵐ p ∂(volume : Measure Joint), HasSum (fun k : ↑I => F k p) (m p) := by
    filter_upwards [ae_second_frequency_ne_zero] with p hSecond
    convert hasSum_fintype (fun k : ↑I => F k p) using 1
    simp only [factored, ← Finset.mul_sum]
    change m p = m p * (∑ k ∈ I.attach, ∑' j : ℤ, mask k j p)
    rw [Finset.sum_attach I (fun k => ∑' j : ℤ, mask k j p)]
    by_cases hz : m p = 0
    · rw [hz, zero_mul]
    · obtain ⟨hc, hLeft, hRight, hThird⟩ := hSupp p hz
      rw [show (∑ k ∈ I, ∑' j : ℤ, mask k j p) = 1 from
        partition A p.1 p.2 hSecond hc hLeft hRight hThird, mul_one]
  have integrated := (radianTrilinearForm_hasSum_of_symbol_expansion F m
    (fun _ => 3*M) termsMeasurable Summable.of_finite termBound sumSymbol f g w).tsum_eq
  rw [tsum_fintype] at integrated
  change (∑ k ∈ I.attach, radianFixedShiftBoxForm d (G k) k f g w) =
    radianTrilinearForm m f g w at integrated
  rw [Finset.sum_attach I (fun k => radianFixedShiftBoxForm d (G k) k f g w)] at integrated
  rw [← integrated]
  exact (fixedShiftBound I G B hB hSmooth hJets f g w).2

end AnalysisFormalization.A05
