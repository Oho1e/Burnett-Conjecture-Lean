module

public import AnalysisFormalization.Analysis.AllScaleTransfer.PositiveFixedChartGapExtension
public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualCapSignedBoxes
public import AnalysisFormalization.Analysis.AllScaleTransfer.PositiveRatioRemainderBudget

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 5000000

noncomputable section

namespace AnalysisFormalization.A05.BoxFourier

open Set Metric AnalysisFormalization.Analysis CapFourier ProjectiveNullCaps
open scoped ContDiff

private theorem sign_eq_of_positive_axes {x : Frequency} {s t : Bool}
    (hs : 0 < signedAxis s x) (ht : 0 < signedAxis t x) : s = t := by
  cases s <;> cases t
  · rfl
  · change 0 < -(x 0) at hs
    change 0 < x 0 at ht
    exact ((neg_pos.mp hs).not_gt ht).elim
  · change 0 < x 0 at hs
    change 0 < -(x 0) at ht
    exact ((neg_pos.mp ht).not_gt hs).elim
  · rfl

/-- A compact signed block misses the open charts with other signs. -/
theorem signedPairK_notMem_other_signedPairV {α : ℝ} (hα : 0 < α)
    {s t : CapSigns} (hst : s ≠ t) {pq : FrequencyPair} (hK : pq ∈ signedPairK α s) :
    pq ∉ signedPairV α t := by
  have positiveK {x : Frequency} {sign : Bool} (hx : x ∈ signedClosedAnnulus α sign) :
      0 < signedAxis sign x :=
    (mul_pos hα ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1.1)).trans_le hx.2
  have positiveV {x : Frequency} {sign : Bool} (hx : x ∈ signedOpenAnnulus α sign) :
      0 < signedAxis sign x :=
    (mul_nonneg (half_pos hα).le (norm_nonneg _)).trans_lt hx.2
  intro hV
  exact hst (Prod.ext (sign_eq_of_positive_axes (positiveK hK.1) (positiveV hV.1))
    (sign_eq_of_positive_axes (positiveK hK.2) (positiveV hV.2)))

/-- Extend the one-sided remainder from the compact chart with controlled derivatives. -/
theorem exists_actual_cap_positive_box_extension
    (B tube outer enlarged axial lo hi : ℝ)
    (hB : 0 < B) (hTube : 0 < tube) (hOut : 0 ≤ outer) (hOE : outer < enlarged)
    (hAxial : 0 < axial) (hlo : 0 < lo)
    {K V : Set FrequencyPair} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hCone : V ⊆ fixedConeAnnulus lo hi axial ×ˢ fixedConeAnnulus lo hi axial)
    {U : Set LowRatio.Angles} (hU : IsOpen U) (u v : AngleProjection)
    (hAngular : MapsTo (normalizedPairAngles u v) V U)
    {b : ℝ} (hb : 0 < b) (χ₀ : ℝ → ℝ) (oneχ₀ : χ₀ 0 = 1)
    (plateau : ∀ ρ ∈ Ioo (0 : ℝ) b, χ₀ ρ = 1) :
    ∃ (Cext : ℝ) (s₀ : ℕ), 0 ≤ Cext ∧
      ∀ (m : Form) (w : Vec) (F : NullCapChart m w),
        ‖w‖ = 1 → ‖F.toFrequency.toContinuousLinearMap‖ ≤ B →
        ‖F.toFrequency.symm.toContinuousLinearMap‖ ≤ B →
        ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 → 4 * B * (5 * δ) ≤ 1 →
        ∀ (M : LowRatio.Point → ℂ) (A₁₀₀ : ℝ), 0 ≤ A₁₀₀ →
          ContDiffOn ℝ 100 M (U ×ˢ Ico (0 : ℝ) b) →
          (∀ n ≤ 100, ∀ z ∈ U ×ˢ Ico (0 : ℝ) b,
            ‖iteratedFDerivWithin ℝ n M (U ×ˢ Ico (0 : ℝ) b) z‖ ≤ A₁₀₀) →
          let A := capFrequencyEquiv F hδ.ne'
          let angular := normalizedPairAngles u v ∘ boxToPair
          ∃ g : ℕ → BoxSpace → ℂ,
            (∀ s, ContDiff ℝ 99 (g s)) ∧
            (∀ s z, boxToPair z ∉ V → g s z = 0) ∧
            (∀ s n, n ≤ 40 → ∀ z, ‖iteratedFDeriv ℝ n (g s) z‖ ≤
              (Cext * A₁₀₀) * radialGapDecay s) ∧
            (∀ s, s₀ ≤ s → ∀ pq ∈ V, gapRatio A s pq.1 pq.2 ∈ Ioo (0 : ℝ) b) ∧
            ∀ s, s₀ ≤ s → ∀ ζ υ : Frequency, (ζ, υ) ∈ K →
              g s (joinedInputs ζ υ) = normalizedGapRemainder A angular M χ₀ s (joinedInputs ζ υ) := by
  have nonzero (pq : FrequencyPair) (hpq : pq ∈ V) : pq.1 ≠ 0 ∧ pq.2 ≠ 0 :=
    ⟨norm_pos_iff.mp (hlo.trans_le (hCone hpq).1.1.1),
      norm_pos_iff.mp (hlo.trans_le (hCone hpq).2.1.1)⟩
  obtain ⟨J, J_pos, ratio_bound⟩ := exists_uniform_capFrequency_radial_seminorms
    B tube outer enlarged axial lo hi hB hTube hOut hOE hAxial hlo 40
  let ang := normalizedPairAngles u v
  obtain ⟨β, C, s₀, _, _, suppβ, _, C_nonneg, extend_ratio⟩ := exists_fixed_chart_positive_gap_extension
    hK hV hKV hU ang (normalizedPairAngles_contDiffOn u v nonzero) hAngular J J_pos.le hb
  let D := max 1 ‖boxToPair.toContinuousLinearMap‖
  have D_ge_one : 1 ≤ D := le_max_left _ _
  refine ⟨C * D^40, s₀, by positivity, ?_⟩
  intro m w F hw forward inverse δ hδ δ_le small M A₁₀₀ A_nonneg smoothM jetsM A angular
  let r := physicalRadialRatio A.toContinuousLinearMap
  have image_ne {q : Frequency} (hq : q ≠ 0) : A.toContinuousLinearMap q ≠ 0 :=
    fun zero => hq (A.injective (zero.trans A.map_zero.symm))
  have positive_r (pq : FrequencyPair) (hpq : pq ∈ V) : 0 < r pq :=
    div_pos (norm_pos_iff.mpr (image_ne (nonzero pq hpq).1))
      (norm_pos_iff.mpr (image_ne (nonzero pq hpq).2))
  have smooth_r : ContDiffOn ℝ ∞ r V := by
    intro pq hpq
    exact (physicalRadialRatio_contDiffAt _ (image_ne (nonzero pq hpq).1)
      (image_ne (nonzero pq hpq).2)).contDiffWithinAt
  obtain ⟨_, budget⟩ := ratio_bound m w F hw forward inverse δ hδ δ_le small
  have jets_r (n : ℕ) (hn : n ≤ 40) (pq : FrequencyPair) (hpq : pq ∈ V) :
      ‖iteratedFDeriv ℝ n r pq‖ ≤ J := by
    obtain ⟨hp, hq⟩ := hCone hpq
    exact (budget n hn pq.1 ⟨hp.1, Or.inl hp.2⟩ pq.2 ⟨hq.1, Or.inl hq.2⟩).1
  obtain ⟨smoothR, jetsR⟩ :=
    LowRatio.remainder_jets_of_oneSidedC100 hU M χ₀ oneχ₀ plateau smoothM A₁₀₀ jetsM
  obtain ⟨G, smoothG, jetsG, positive_gap, agrees⟩ := extend_ratio r (LowRatio.remainder M χ₀)
    A₁₀₀ A_nonneg smooth_r positive_r jets_r smoothR
    (fun n hn z hz => jetsR n (hn.trans (by decide : 40 ≤ 99)) z hz)
  refine ⟨fun s => G s ∘ boxToPair, fun s => (smoothG s).1.comp boxToPair.contDiff,
    ?_, ?_, fun s hs pq hpq => positive_gap s hs pq hpq, ?_⟩
  · intro s z outside
    change G s (boxToPair z) = 0
    exact image_eq_zero_of_notMem_tsupport (fun hz => outside (suppβ ((smoothG s).2 hz)))
  · intro s n hn z
    have order : (n : WithTop ℕ∞) ≤ 99 := by exact_mod_cast (hn.trans (by decide : 40 ≤ 99))
    have decay_nonneg : 0 ≤ radialGapDecay s := by unfold radialGapDecay; positivity
    change ‖iteratedFDeriv ℝ n (G s ∘ boxToPair.toContinuousLinearMap) z‖ ≤ _
    rw [boxToPair.toContinuousLinearMap.iteratedFDeriv_comp_right (smoothG s).1 z order]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have power_bound :
        ‖boxToPair.toContinuousLinearMap‖^n ≤ D^40 :=
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) n).trans (pow_le_pow_right₀ D_ge_one hn)
    calc
      _ ≤ ((C * A₁₀₀) * radialGapDecay s) * ‖boxToPair.toContinuousLinearMap‖^n :=
        mul_le_mul_of_nonneg_right (jetsG s n hn (boxToPair z)) (pow_nonneg (norm_nonneg _) _)
      _ ≤ ((C * A₁₀₀) * radialGapDecay s) * D^40 :=
        mul_le_mul_of_nonneg_left power_bound (by positivity)
      _ = _ := by ring
  · intro s hs ζ υ hpq
    change G s (boxToPair (joinedInputs ζ υ)) = _
    rw [boxToPair_joined, agrees s hs (ζ, υ) hpq]
    simp only [normalizedGapRemainder, firstInput_joined, secondInput_joined, gapRatio, r,
      physicalRadialRatio, angular, Function.comp_apply, boxToPair_joined, ang]
    rfl

end AnalysisFormalization.A05.BoxFourier
