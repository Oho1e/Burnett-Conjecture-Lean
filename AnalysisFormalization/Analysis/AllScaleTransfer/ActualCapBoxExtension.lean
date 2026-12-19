module

public import AnalysisFormalization.Analysis.AllScaleTransfer.FixedChartGapExtension
public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualCapRadialSeminorm
public import AnalysisFormalization.Analysis.AllScaleTransfer.LowRatioBounds

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2500000

noncomputable section

namespace AnalysisFormalization.A05.BoxFourier

open Set Metric AnalysisFormalization.Analysis CapFourier ProjectiveNullCaps
open scoped ContDiff

abbrev AngleProjection := Frequency →L[ℝ] EuclideanSpace ℝ (Fin 3)

/-- Project the unit directions of the two annular frequencies into a fixed chart. -/
def normalizedPairAngles (u v : AngleProjection) (pq : FrequencyPair) : LowRatio.Angles :=
  (u (‖pq.1‖⁻¹ • pq.1), v (‖pq.2‖⁻¹ • pq.2))

theorem normalizedPairAngles_contDiffOn (u v : AngleProjection) {V : Set FrequencyPair}
    (hV : ∀ pq ∈ V, pq.1 ≠ 0 ∧ pq.2 ≠ 0) :
    ContDiffOn ℝ ∞ (normalizedPairAngles u v) V := by
  have unitSmooth (q : FrequencyPair → Frequency) (hq : ContDiff ℝ ∞ q)
      (nonzero : ∀ z ∈ V, q z ≠ 0) :
      ContDiffOn ℝ ∞ (fun z => ‖q z‖⁻¹ • q z) V :=
    ((hq.contDiffOn.norm ℝ nonzero).inv (fun z hz => norm_ne_zero_iff.mpr (nonzero z hz))).smul hq.contDiffOn
  have left := unitSmooth Prod.fst contDiff_fst (fun z hz => (hV z hz).1)
  have right := unitSmooth Prod.snd contDiff_snd (fun z hz => (hV z hz).2)
  exact (u.contDiff.comp_contDiffOn left).prodMk (v.contDiff.comp_contDiffOn right)

/-- Closed annular frequencies whose first null coordinate controls their norm. -/
def fixedConeAnnulus (lo hi axial : ℝ) : Set Frequency :=
  radialJetAnnulus lo hi ∩ {p | axial * ‖p‖ ≤ |(frequencyCoordinates p).1|}

/-- Strict radial and axial margins leave an open neighborhood inside the
enlarged annulus and the angular chart. -/
theorem exists_fixed_cone_chart_neighborhood
    {lo hi axial lo₀ hi₀ axial₀ : ℝ}
    (hlo : 0 < lo) (hl : lo < lo₀) (hu : hi₀ < hi) (hc : axial < axial₀)
    {K : Set FrequencyPair}
    (hK : K ⊆ fixedConeAnnulus lo₀ hi₀ axial₀ ×ˢ fixedConeAnnulus lo₀ hi₀ axial₀)
    {U : Set LowRatio.Angles} (hU : IsOpen U) (u v : AngleProjection)
    (hAngular : MapsTo (normalizedPairAngles u v) K U) :
    ∃ V : Set FrequencyPair, IsOpen V ∧ K ⊆ V ∧
      V ⊆ fixedConeAnnulus lo hi axial ×ˢ fixedConeAnnulus lo hi axial ∧
      MapsTo (normalizedPairAngles u v) V U := by
  let W : Set Frequency := {p | (lo < ‖p‖ ∧ ‖p‖ < hi) ∧
    axial * ‖p‖ < |(frequencyCoordinates p).1|}
  have openW : IsOpen W :=
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).inter
      (isOpen_lt (continuous_const.mul continuous_norm) frequencyCoordinates.continuous.fst.abs)
  have originalInW : fixedConeAnnulus lo₀ hi₀ axial₀ ⊆ W := by
    intro p hp
    have norm_pos : 0 < ‖p‖ := ((hlo.trans hl).trans_le hp.1.1)
    exact ⟨⟨hl.trans_le hp.1.1, hp.1.2.trans_lt hu⟩,
      (mul_lt_mul_of_pos_right hc norm_pos).trans_le hp.2⟩
  have enlarged : W ⊆ fixedConeAnnulus lo hi axial :=
    fun _ hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2.le⟩
  have nonzero (p : Frequency) (hp : p ∈ W) : p ≠ 0 :=
    norm_pos_iff.mp (hlo.trans hp.1.1)
  have cont := (normalizedPairAngles_contDiffOn u v (V := W ×ˢ W)
    (fun pq hpq => ⟨nonzero pq.1 hpq.1, nonzero pq.2 hpq.2⟩)).continuousOn
  refine ⟨(W ×ˢ W) ∩ (normalizedPairAngles u v) ⁻¹' U,
    cont.isOpen_inter_preimage (openW.prod openW) hU, ?_, ?_, fun _ hz => hz.2⟩
  · intro z hz
    exact ⟨⟨originalInW (hK hz).1, originalInW (hK hz).2⟩, hAngular hz⟩
  · intro z hz
    exact ⟨enlarged hz.1.1, enlarged hz.1.2⟩

/-- The cap ratio and fixed chart extension supply one box profile per gap.
Its Fourier series reconstructs the exact remainder at every admitted scale. -/
theorem exists_actual_cap_box_series_from_remainder
    (B tube outer enlarged axial lo hi : ℝ)
    (hB : 0 < B) (hTube : 0 < tube) (hOut : 0 ≤ outer) (hOE : outer < enlarged)
    (hAxial : 0 < axial) (hlo : 0 < lo)
    {K V : Set FrequencyPair} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hCone : V ⊆ fixedConeAnnulus lo hi axial ×ˢ fixedConeAnnulus lo hi axial)
    {U : Set LowRatio.Angles} (hU : IsOpen U) (u v : AngleProjection)
    (hAngular : MapsTo (normalizedPairAngles u v) V U)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (χ₀ : ℝ → ℝ) (sχ₀ : ContDiff ℝ ∞ χ₀) (oneχ₀ : χ₀ 0 = 1) :
    ∃ (S P Cext C : ℝ) (χ : BoxSpace → ℝ) (s₀ : ℕ),
      0 < S ∧ S < P ∧ 0 ≤ Cext ∧ 0 ≤ C ∧ ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ ball (0 : BoxSpace) P ∧
      (∀ z ∈ closedBall (0 : BoxSpace) S, χ z = 1) ∧
      ∀ (m : Form) (w : Vec) (F : NullCapChart m w),
        ‖w‖ = 1 → ‖F.toFrequency.toContinuousLinearMap‖ ≤ B →
        ‖F.toFrequency.symm.toContinuousLinearMap‖ ≤ B →
        ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 → 4 * B * (5 * δ) ≤ 1 →
        ∀ (M : LowRatio.Point → ℂ) (A₁₀₀ : ℝ), 0 ≤ A₁₀₀ →
          ContDiffOn ℝ 100 M (LowRatio.Window U a b) →
          (∀ n ≤ 100, ∀ z ∈ LowRatio.Window U a b, ‖iteratedFDeriv ℝ n M z‖ ≤ A₁₀₀) →
          let A := capFrequencyEquiv F hδ.ne'
          let angular := normalizedPairAngles u v ∘ boxToPair
          ∃ g : ℕ → BoxSpace → ℂ,
            (∀ s, ContDiff ℝ 99 (g s)) ∧
            (∀ s n, n ≤ 40 → ∀ z, ‖iteratedFDeriv ℝ n (g s) z‖ ≤
              (Cext * A₁₀₀) * radialGapDecay s) ∧
            (∀ s, s₀ ≤ s → ∀ ζ υ : Frequency, (ζ, υ) ∈ K →
              g s (joinedInputs ζ υ) = normalizedGapRemainder A angular M χ₀ s (joinedInputs ζ υ)) ∧
            ∀ s,
              let c (ab : FourierModePair) :=
                boxCubeFourierCoefficient P (modeIndex ab) (fun z => χ z • g s z)
              (∀ ab, ‖c ab‖ ≤ (C * A₁₀₀) * radialGapDecay s * modePairDecay ab) ∧
              (s₀ ≤ s → ∀ (ζ υ : Frequency), (ζ, υ) ∈ K → ∀ j : ℤ,
                let z := joinedInputs ζ υ
                let ρ := ‖A (((2 : ℝ)^(j - (s : ℤ))) • ζ)‖ / ‖A (((2 : ℝ)^j) • υ)‖
                Summable (fun ab => ‖c ab * separatedBoxMode P ab z‖) ∧
                HasSum (fun ab => c ab * separatedBoxMode P ab z)
                  (ρ • LowRatio.remainder M χ₀ (angular z, ρ))) := by
  have nonzero (z : FrequencyPair) (hz : z ∈ V) : z.1 ≠ 0 ∧ z.2 ≠ 0 :=
    ⟨norm_pos_iff.mp (hlo.trans_le (hCone hz).1.1.1),
      norm_pos_iff.mp (hlo.trans_le (hCone hz).2.1.1)⟩
  obtain ⟨J, hJ, radialBudget⟩ := exists_uniform_capFrequency_radial_seminorms
    B tube outer enlarged axial lo hi hB hTube hOut hOE hAxial hlo 40
  let angles := normalizedPairAngles u v
  obtain ⟨_, Cg, s₀, _, _, _, _, Cg_nonneg, extend⟩ :=
    exists_fixed_chart_gap_extension hK hV hKV hU angles
      (normalizedPairAngles_contDiffOn u v nonzero) hAngular J hJ.le ha hb
  obtain ⟨Cr, Cr_nonneg, remainderBudget⟩ := LowRatio.exists_remainder_budget χ₀ sχ₀ oneχ₀ ha hb
  obtain ⟨R, hR⟩ := hK.bddAbove_image boxToPair.symm.continuous.norm.continuousOn
  let S := max R 1
  let P := S + 1
  have S_pos : 0 < S := zero_lt_one.trans_le (le_max_right _ _)
  have S_lt_P : S < P := lt_add_of_pos_right S zero_lt_one
  have joinedInBall (ζ υ : Frequency) (hz : (ζ, υ) ∈ K) :
      joinedInputs ζ υ ∈ closedBall (0 : BoxSpace) S := by
    have joined : boxToPair.symm (ζ, υ) = joinedInputs ζ υ := by
      rw [← boxToPair_joined ζ υ, ContinuousLinearEquiv.symm_apply_apply]
    rw [← joined, mem_closedBall_zero_iff]
    exact (hR (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  obtain ⟨χ, Cbox, smoothχ, supportχ, oneχ, Cbox_nonneg, series⟩ :=
    exists_actual_gap_box_series S P S_pos S_lt_P
  let D := max 1 ‖boxToPair.toContinuousLinearMap‖
  have one_le_D : 1 ≤ D := le_max_left _ _
  let Cext := Cg * Cr * D^40
  have Cext_nonneg : 0 ≤ Cext := by dsimp only [Cext]; positivity
  let C := Cbox * Cext
  refine ⟨S, P, Cext, C, χ, s₀, S_pos, S_lt_P, Cext_nonneg, mul_nonneg Cbox_nonneg Cext_nonneg,
    smoothχ, supportχ, oneχ, ?_⟩
  intro m w F hw chartBound inverseBound δ hδ δ_le thin M A₁₀₀ A_nonneg Msmooth Mjets A angular
  let r := physicalRadialRatio A.toContinuousLinearMap
  have r_nonneg (z : FrequencyPair) (_ : z ∈ V) : 0 ≤ r z :=
    div_nonneg (norm_nonneg _) (norm_nonneg _)
  have rsmooth : ContDiffOn ℝ ∞ r V := by
    intro z hz
    have image_nonzero (q : Frequency) (hq : q ≠ 0) : A.toContinuousLinearMap q ≠ 0 :=
      fun h => hq (A.injective (h.trans A.map_zero.symm))
    obtain ⟨p_ne, q_ne⟩ := nonzero z hz
    exact (physicalRadialRatio_contDiffAt _ (image_nonzero z.1 p_ne)
      (image_nonzero z.2 q_ne)).contDiffWithinAt
  obtain ⟨_, ratios⟩ := radialBudget m w F hw chartBound inverseBound δ hδ δ_le thin
  have rjets (n : ℕ) (hn : n ≤ 40) (z : FrequencyPair) (hz : z ∈ V) :
      ‖iteratedFDeriv ℝ n r z‖ ≤ J := by
    obtain ⟨left, right⟩ := hCone hz
    exact (ratios n hn z.1 ⟨left.1, Or.inl left.2⟩ z.2 ⟨right.1, Or.inl right.2⟩).1
  obtain ⟨remainderSmooth, remainderJets⟩ := remainderBudget hU M A₁₀₀ A_nonneg Msmooth Mjets
  obtain ⟨gPair, gPairSmooth, gPairJets, gPairEq⟩ :=
    extend r (LowRatio.remainder M χ₀) (Cr * A₁₀₀)
      (mul_nonneg Cr_nonneg A_nonneg) rsmooth r_nonneg rjets remainderSmooth
      (fun n hn z hz => remainderJets n (hn.trans (by decide : 40 ≤ 99)) z hz)
  let g (s : ℕ) := gPair s ∘ boxToPair
  have gsmooth (s : ℕ) : ContDiff ℝ 99 (g s) := (gPairSmooth s).1.comp boxToPair.contDiff
  have gjets (s n : ℕ) (hn : n ≤ 40) (z : BoxSpace) :
      ‖iteratedFDeriv ℝ n (g s) z‖ ≤ (Cext * A₁₀₀) * radialGapDecay s := by
    have order : (n : WithTop ℕ∞) ≤ 99 := by exact_mod_cast hn.trans (by decide : 40 ≤ 99)
    have gap_nonneg : 0 ≤ radialGapDecay s := by unfold radialGapDecay; positivity
    change ‖iteratedFDeriv ℝ n (gPair s ∘ boxToPair.toContinuousLinearMap) z‖ ≤ _
    rw [boxToPair.toContinuousLinearMap.iteratedFDeriv_comp_right (gPairSmooth s).1 z order]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have chartJet : ‖boxToPair.toContinuousLinearMap‖^n ≤ D^40 :=
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) n).trans (pow_le_pow_right₀ one_le_D hn)
    calc
      _ ≤ ((Cg * (Cr * A₁₀₀)) * radialGapDecay s) * D^40 :=
        mul_le_mul (gPairJets s n hn (boxToPair z)) chartJet (pow_nonneg (norm_nonneg _) _)
          (by positivity)
      _ = _ := by dsimp only [Cext]; ring
  have agrees (s : ℕ) (hs : s₀ ≤ s) (ζ υ : Frequency) (hz : (ζ, υ) ∈ K) :
      g s (joinedInputs ζ υ) = normalizedGapRemainder A angular M χ₀ s (joinedInputs ζ υ) := by
    change gPair s (boxToPair (joinedInputs ζ υ)) = _
    rw [boxToPair_joined, gPairEq s hs (ζ, υ) hz]
    simp only [normalizedGapRemainder, firstInput_joined, secondInput_joined, gapRatio, r,
      physicalRadialRatio, angular, Function.comp_apply, boxToPair_joined, angles]
    rfl
  refine ⟨g, gsmooth, gjets, agrees, fun s => ?_⟩
  obtain ⟨coefficient, reconstruct⟩ := series A angular M χ₀ g (Cext * A₁₀₀) (mul_nonneg Cext_nonneg A_nonneg)
    (fun n => (gsmooth n).contDiffOn) (fun s n hn z _ => gjets s n hn z) s
  refine ⟨fun k => ?_, fun hs ζ υ hz j => ?_⟩
  · simpa only [C, mul_assoc] using coefficient k
  · exact reconstruct ζ υ (nonzero (ζ, υ) (hKV hz)).2 (joinedInBall ζ υ hz) (agrees s hs ζ υ hz) j

end AnalysisFormalization.A05.BoxFourier
