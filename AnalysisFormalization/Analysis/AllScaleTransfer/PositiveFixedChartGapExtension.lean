module

public import AnalysisFormalization.Analysis.AllScaleTransfer.FixedAnnularCutoff
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 5000000

noncomputable section

namespace AnalysisFormalization.A05.BoxFourier

open Set Filter AnalysisFormalization.Analysis
open scoped ContDiff Topology Nat

private theorem norm_pair_jet_eq_max
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {V : Set E} (hV : IsOpen V) {f : E → F} {g : E → G}
    (hf : ContDiffOn ℝ 99 f V) (hg : ContDiffOn ℝ 99 g V)
    {x : E} (hx : x ∈ V) {j : ℕ} (hj : j ≤ 99) :
    ‖iteratedFDeriv ℝ j (fun z => (f z, g z)) x‖ =
      max ‖iteratedFDeriv ℝ j f x‖ ‖iteratedFDeriv ℝ j g x‖ := by
  have hOrder : (j : WithTop ℕ∞) ≤ 99 := by exact_mod_cast hj
  have series := ((hf.of_le hOrder).ftaylorSeriesWithin hV.uniqueDiffOn).prodMk
    ((hg.of_le hOrder).ftaylorSeriesWithin hV.uniqueDiffOn)
  rw [← iteratedFDerivWithin_of_isOpen j hV hx, ← iteratedFDerivWithin_of_isOpen (f := f) j hV hx,
    ← iteratedFDerivWithin_of_isOpen (f := g) j hV hx,
    ← series.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hV.uniqueDiffOn hx]
  exact ContinuousMultilinearMap.opNorm_prod _ _

private theorem norm_smul_jet_forty_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Set E}
    (hV : IsOpen V) {f : E → ℝ} {g : E → F}
    (hf : ContDiffOn ℝ 99 f V) (hg : ContDiffOn ℝ 99 g V)
    {x : E} (hx : x ∈ V) {j : ℕ} (hj : j ≤ 40) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (bf : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f x‖ ≤ B)
    (bg : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g x‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (fun z => f z • g z) x‖ ≤ (2 : ℝ)^40 * B * C := by
  have hOrder : (j : WithTop ℕ∞) ≤ 99 := by exact_mod_cast hj.trans (by decide : 40 ≤ 99)
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i f V x‖ * ‖iteratedFDerivWithin ℝ (j - i) g V x‖ := by
      rw [← iteratedFDerivWithin_of_isOpen j hV hx]
      exact norm_iteratedFDerivWithin_smul_le hf hg hV.uniqueDiffOn hx hOrder
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B * C := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [iteratedFDerivWithin_of_isOpen i hV hx, iteratedFDerivWithin_of_isOpen (j - i) hV hx]
      have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (bf i hi') (by positivity))
        (bg (j - i) (Nat.sub_le j i)) (norm_nonneg _) (mul_nonneg (by positivity) hB)
    _ = (2 : ℝ)^j * B * C := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      norm_cast
      rw [Nat.sum_range_choose]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hB) hC

/-- Extend a remainder defined at strictly positive ratios using a cutoff
supported in the chart. The scaled ratio stays in the open ratio interval
throughout the chart once the gap reaches the uniform threshold. -/
theorem exists_fixed_chart_positive_gap_extension {K V : Set FrequencyPair}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    {U : Set LowRatio.Angles} (hU : IsOpen U) (angular : FrequencyPair → LowRatio.Angles)
    (hAngular : ContDiffOn ℝ ∞ angular V) (mapAngular : MapsTo angular V U)
    (B : ℝ) (hB : 0 ≤ B) {b : ℝ} (hb : 0 < b) :
    ∃ (β : FrequencyPair → ℝ) (C : ℝ) (s₀ : ℕ),
      ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ V ∧
      (∀ z ∈ K, β z = 1) ∧ 0 ≤ C ∧
      ∀ (r : FrequencyPair → ℝ) (R : LowRatio.Point → ℂ) (A : ℝ),
        0 ≤ A → ContDiffOn ℝ ∞ r V → (∀ z ∈ V, 0 < r z) →
        (∀ n ≤ 40, ∀ z ∈ V, ‖iteratedFDeriv ℝ n r z‖ ≤ B) →
        ContDiffOn ℝ 99 R (LowRatio.Window U 0 b) →
        (∀ n ≤ 40, ∀ w ∈ LowRatio.Window U 0 b, ‖iteratedFDeriv ℝ n R w‖ ≤ A) →
        ∃ g : ℕ → FrequencyPair → ℂ,
          (∀ s, ContDiff ℝ 99 (g s) ∧ tsupport (g s) ⊆ tsupport β) ∧
          (∀ s n, n ≤ 40 → ∀ z, ‖iteratedFDeriv ℝ n (g s) z‖ ≤ (C * A) * radialGapDecay s) ∧
          (∀ s, s₀ ≤ s → ∀ z ∈ V, radialGapDecay s * r z ∈ Ioo (0 : ℝ) b) ∧
          ∀ s, s₀ ≤ s → ∀ z ∈ K, g s z =
            (radialGapDecay s * r z) • R (angular z, radialGapDecay s * r z) := by
  have order99 : (99 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have order_le (j : ℕ) (hj : j ≤ 40) : (j : WithTop ℕ∞) ≤ 99 := by
    exact_mod_cast hj.trans (by decide : 40 ≤ 99)
  let W := LowRatio.Window U 0 b
  have openW : IsOpen W := hU.prod isOpen_Ioo
  obtain ⟨β, smoothβ, compactβ, supportβ, oneβ⟩ := exists_fixed_annular_cutoff hK hV hKV
  obtain ⟨Kβ, Kβ_nonneg, boundβ⟩ :=
    exists_compact_contDiffOn_jet_bound compactβ isOpen_univ (subset_univ _) smoothβ.contDiffOn 40
  obtain ⟨Kangle, _, boundAngle⟩ :=
    exists_compact_contDiffOn_jet_bound compactβ hV supportβ hAngular 40
  let D := max 1 (max Kangle B)
  have one_le_D : 1 ≤ D := le_max_left _ _
  have D_nonneg := zero_le_one.trans one_le_D
  have gap_limit : Tendsto (fun s : ℕ => radialGapDecay s * B) atTop (𝓝 0) := by
    simpa only [radialGapDecay, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const B
  obtain ⟨s₀, small⟩ := eventually_atTop.mp (gap_limit.eventually (gt_mem_nhds hb))
  let C : ℝ := 2^40 * Kβ * (2^40 * B * ((40 ! : ℕ) * D^40))
  have C_nonneg : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨β, C, s₀, smoothβ, compactβ, supportβ, oneβ, C_nonneg, ?_⟩
  intro r R A A_nonneg smoothr r_pos boundr smoothR boundR
  have gap_pos (s : ℕ) : 0 < radialGapDecay s := by unfold radialGapDecay; positivity
  have gap_nonneg (s : ℕ) : 0 ≤ radialGapDecay s := (gap_pos s).le
  have gap_le_one (s : ℕ) : radialGapDecay s ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  let ρ (s : ℕ) (z : FrequencyPair) := radialGapDecay s * r z
  let Θ (s : ℕ) (z : FrequencyPair) : LowRatio.Point := (angular z, ρ s z)
  let f (s : ℕ) (z : FrequencyPair) := β z • (r z • R (Θ s z))
  let g (s : ℕ) : FrequencyPair → ℂ := if s₀ ≤ s then (radialGapDecay s) • f s else 0
  have ρsmooth (s : ℕ) : ContDiffOn ℝ 99 (ρ s) V := contDiffOn_const.mul (smoothr.of_le order99)
  have Θsmooth (s : ℕ) : ContDiffOn ℝ 99 (Θ s) V :=
    (hAngular.of_le order99).prodMk (ρsmooth s)
  have ratio_mem (s : ℕ) (hs : s₀ ≤ s) (z : FrequencyPair) (hz : z ∈ V) :
      ρ s z ∈ Ioo (0 : ℝ) b := by
    have rz_le : r z ≤ B := by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (r_pos z hz).le] using
        boundr 0 (by decide) z hz
    exact ⟨mul_pos (gap_pos s) (r_pos z hz),
      (mul_le_mul_of_nonneg_left rz_le (gap_nonneg s)).trans_lt (small s hs)⟩
  have Θmaps (s : ℕ) (hs : s₀ ≤ s) : MapsTo (Θ s) V W :=
    fun z hz => ⟨mapAngular hz, ratio_mem s hs z hz⟩
  have compSmooth (s : ℕ) (hs : s₀ ≤ s) : ContDiffOn ℝ 99 (R ∘ Θ s) V :=
    smoothR.comp (Θsmooth s) (Θmaps s hs)
  have fSupport (s : ℕ) : tsupport (f s) ⊆ tsupport β := tsupport_smul_subset_left _ _
  have fSmooth (s : ℕ) (hs : s₀ ≤ s) : ContDiff ℝ 99 (f s) := by
    have onV : ContDiffOn ℝ 99 (f s) V :=
      (smoothβ.of_le order99).contDiffOn.smul ((smoothr.of_le order99).smul (compSmooth s hs))
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : z ∈ V
    · exact onV.contDiffAt (hV.mem_nhds hz)
    · have eventuallyZero : f s =ᶠ[𝓝 z] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (supportβ h))] with w hw
        change β w = 0 at hw
        simp [f, hw]
      exact contDiffAt_const.congr_of_eventuallyEq eventuallyZero
  have fBound (s : ℕ) (hs : s₀ ≤ s) (n : ℕ) (hn : n ≤ 40) (z : FrequencyPair) :
      ‖iteratedFDeriv ℝ n (f s) z‖ ≤ C * A := by
    by_cases hz : z ∈ tsupport β
    · have hzV := supportβ hz
      have ρBound (j : ℕ) (hj : j ≤ 40) : ‖iteratedFDeriv ℝ j (ρ s) z‖ ≤ B := by
        change ‖iteratedFDeriv ℝ j (fun w => radialGapDecay s • r w) z‖ ≤ B
        have sj := ((smoothr.of_le ((order_le j hj).trans order99)).contDiffAt (hV.mem_nhds hzV))
        rw [iteratedFDeriv_const_smul_apply' (a := radialGapDecay s) sj, norm_smul,
          Real.norm_of_nonneg (gap_nonneg s)]
        exact (mul_le_mul_of_nonneg_left (boundr j hj z hzV) (gap_nonneg s)).trans
          (mul_le_of_le_one_left hB (gap_le_one s))
      have ΘBound (j : ℕ) (hj : j ≤ 40) (hpos : 1 ≤ j) :
          ‖iteratedFDeriv ℝ j (Θ s) z‖ ≤ D^j := by
        rw [norm_pair_jet_eq_max hV (hAngular.of_le order99) (ρsmooth s) hzV
          (hj.trans (by decide : 40 ≤ 99))]
        calc
          _ ≤ max Kangle B := max_le_max (boundAngle j hj z hz) (ρBound j hj)
          _ ≤ D := le_max_right _ _
          _ ≤ D^j := (pow_one D).symm.le.trans (pow_le_pow_right₀ one_le_D hpos)
      have compBound (j : ℕ) (hj : j ≤ 40) :
          ‖iteratedFDeriv ℝ j (R ∘ Θ s) z‖ ≤ ((40 ! : ℕ) : ℝ) * D^40 * A := by
        have est := norm_iteratedFDerivWithin_comp_le smoothR (Θsmooth s) (order_le j hj)
          openW.uniqueDiffOn hV.uniqueDiffOn (Θmaps s hs) hzV
          (C := A) (D := D)
          (fun i hi => by
            rw [iteratedFDerivWithin_of_isOpen i openW (Θmaps s hs hzV)]
            exact boundR i (hi.trans hj) _ (Θmaps s hs hzV))
          (fun i hpos hi => by
            rw [iteratedFDerivWithin_of_isOpen i hV hzV]
            exact ΘBound i (hi.trans hj) hpos)
        rw [iteratedFDerivWithin_of_isOpen j hV hzV] at est
        calc
          _ ≤ (j ! : ℕ) * A * D^j := est
          _ ≤ ((40 ! : ℕ) : ℝ) * A * D^40 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) A_nonneg)
              (pow_le_pow_right₀ one_le_D hj) (pow_nonneg D_nonneg _) (by positivity)
          _ = _ := mul_right_comm _ _ _
      let M : ℝ := ((40 ! : ℕ) : ℝ) * D^40 * A
      have M_nonneg : 0 ≤ M := by dsimp only [M]; positivity
      have innerBound (j : ℕ) (hj : j ≤ 40) :
          ‖iteratedFDeriv ℝ j (fun w => r w • R (Θ s w)) z‖ ≤ (2 : ℝ)^40 * B * M :=
        norm_smul_jet_forty_le hV (smoothr.of_le order99) (compSmooth s hs) hzV hj hB M_nonneg
          (fun i hi => boundr i (hi.trans hj) z hzV) (fun i hi => compBound i (hi.trans hj))
      calc
        _ ≤ (2 : ℝ)^40 * Kβ * ((2 : ℝ)^40 * B * M) :=
          norm_smul_jet_forty_le hV (smoothβ.of_le order99).contDiffOn
            ((smoothr.of_le order99).smul (compSmooth s hs)) hzV hn Kβ_nonneg (by positivity)
            (fun i hi => boundβ i (hi.trans hn) z hz) (fun i hi => innerBound i (hi.trans hn))
        _ = C * A := by dsimp only [M, C]; ring
    · have vanish : iteratedFDeriv ℝ n (f s) z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hz (fSupport s (tsupport_iteratedFDeriv_subset n h)))
      rw [vanish, norm_zero]
      exact mul_nonneg C_nonneg A_nonneg
  refine ⟨g, ?_, ?_, ratio_mem, ?_⟩
  · intro s
    by_cases hs : s₀ ≤ s
    · simp only [g, ite_eq_left hs]
      exact ⟨contDiff_const.smul (fSmooth s hs),
        (tsupport_smul_subset_right (fun _ : FrequencyPair => radialGapDecay s) (f s)).trans (fSupport s)⟩
    · simp only [g, ite_eq_right hs]
      exact ⟨contDiff_const, by simp only [tsupport, Function.support_zero, closure_empty, empty_subset]⟩
  · intro s n hn z
    by_cases hs : s₀ ≤ s
    · simp only [g, ite_eq_left hs]
      change ‖iteratedFDeriv ℝ n (fun x => radialGapDecay s • f s x) z‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' (a := radialGapDecay s)
        ((fSmooth s hs).contDiffAt.of_le (order_le n hn)), norm_smul, Real.norm_of_nonneg (gap_nonneg s)]
      exact (mul_le_mul_of_nonneg_left (fBound s hs n hn z) (gap_nonneg s)).trans_eq (mul_comm _ _)
    · simp only [g, ite_eq_right hs]
      change ‖iteratedFDeriv ℝ n (fun _ : FrequencyPair => (0 : ℂ)) z‖ ≤ _
      rw [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg (mul_nonneg C_nonneg A_nonneg) (gap_nonneg s)
  · intro s hs z hz
    simp [g, hs, f, oneβ z hz, Θ, ρ, mul_assoc]

end AnalysisFormalization.A05.BoxFourier
