module

public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualCapAxial
public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualCapRadialSeminorm
public import AnalysisFormalization.Analysis.AllScaleTransfer.EndpointAngularModeJets
public import AnalysisFormalization.Analysis.AllScaleTransfer.RadianTrilinearChange

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3900000

noncomputable section

namespace AnalysisFormalization.A05

open Set Filter MeasureTheory AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A05.BoxFourier (frequencyCoordinates_axis)
open AnalysisFormalization.Analysis CapFourier ProjectiveNullCaps
open scoped ContDiff

/-- A smooth axial window with the same value on the two signed sheets. -/
def axialCapWindow (α : ℝ) (p : E) : ℝ :=
  descendingProfile (-(α^2)) (-((α/2)^2)) (-((endpointDirection p 0)^2))

def axialCapPairWindow (α : ℝ) (p : Joint) : ℝ := axialCapWindow α p.1 * axialCapWindow α p.2

private theorem axialThresholds {α : ℝ} (hα : 0 < α) : -(α^2) < -((α/2)^2) := by
  nlinarith only [sq_pos_of_pos hα]

private theorem unitAxis_abs (p : E) : |endpointDirection p 0| = |p 0| / ‖p‖ := by
  change |‖p‖⁻¹ * p 0| = _
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_eq_div]

theorem axialCapWindow_contDiffOn (α : ℝ) : ContDiffOn ℝ ∞ (axialCapWindow α) {p : E | p ≠ 0} := by
  have head : ContDiff ℝ ∞ (fun p : E => p 0) := frequencyCoordinates.toContinuousLinearMap.contDiff.fst
  have angular : ContDiffOn ℝ ∞ (fun p : E => endpointDirection p 0) {p : E | p ≠ 0} :=
    head.comp_contDiffOn endpointDirection_contDiffOn
  exact (descendingProfile_contDiff _ _).comp_contDiffOn ((angular.pow 2).neg)

theorem axialCapWindow_measurable (α : ℝ) : Measurable (axialCapWindow α) := by
  have direction : Measurable endpointDirection := by unfold endpointDirection; fun_prop
  have head : Continuous (fun p : E => p 0) := frequencyCoordinates.continuous.fst
  exact (descendingProfile_contDiff _ _).continuous.measurable.comp ((head.measurable.comp direction).pow_const 2).neg

theorem axialCapWindow_pos_smul (α : ℝ) (t : ℝ) (ht : 0 < t) (p : E) :
    axialCapWindow α (t • p) = axialCapWindow α p := by
  simp only [axialCapWindow, endpointDirection_pos_smul t ht]

theorem axialCapWindow_direction (α : ℝ) (p : E) :
    axialCapWindow α (endpointDirection p) = axialCapWindow α p := by
  by_cases hp : p = 0
  · simp only [hp, endpointDirection, norm_zero, inv_zero, zero_smul]
  · exact axialCapWindow_pos_smul α ‖p‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hp)) p

theorem axialCapWindow_range (α : ℝ) (p : E) : 0 ≤ axialCapWindow α p ∧ axialCapWindow α p ≤ 1 :=
  descendingProfile_range _ _ _

theorem axialCapWindow_eq_one {α : ℝ} (hα : 0 < α) {p : E} (hp : p ≠ 0)
    (h : α * ‖p‖ ≤ |p 0|) : axialCapWindow α p = 1 := by
  have margin : α ≤ |endpointDirection p 0| := by
    rw [unitAxis_abs p]
    exact (le_div_iff₀ (norm_pos_iff.mpr hp)).mpr h
  have squares := (sq_le_sq₀ hα.le (abs_nonneg _)).mpr margin
  rw [sq_abs] at squares
  exact descendingProfile_eq_one (axialThresholds hα) (neg_le_neg squares)

theorem axialCapWindow_eq_zero {α : ℝ} (hα : 0 < α) {p : E}
    (h : |p 0| ≤ (α/2) * ‖p‖) : axialCapWindow α p = 0 := by
  have margin : |endpointDirection p 0| ≤ α/2 := by
    rw [unitAxis_abs p]
    by_cases hp : p = 0
    · simpa only [hp, norm_zero, div_zero] using (half_pos hα).le
    · exact (div_le_iff₀ (norm_pos_iff.mpr hp)).mpr h
  have squares := (sq_le_sq₀ (abs_nonneg _) (half_pos hα).le).mpr margin
  rw [sq_abs] at squares
  exact descendingProfile_eq_zero (axialThresholds hα) (neg_le_neg squares)

theorem axialCapWindow_nonzero_cone {α : ℝ} (hα : 0 < α) {p : E}
    (h : axialCapWindow α p ≠ 0) : p ≠ 0 ∧ (α/2) * ‖p‖ < |p 0| := by
  have margin : (α/2) * ‖p‖ < |p 0| :=
    lt_of_not_ge fun small => h (axialCapWindow_eq_zero hα small)
  refine ⟨fun zero => ?_, margin⟩
  subst p
  simp at margin

def axialLocalizeRatio (α : ℝ) (M : Joint → ℝ → ℂ) (x : Joint) (ρ : ℝ) : ℂ :=
  (axialCapPairWindow α x : ℂ) * M x ρ

def axialLocalizeEndpoint (α : ℝ) (M₀ : Joint → ℂ) (x : Joint) : ℂ :=
  (axialCapPairWindow α x : ℂ) * M₀ x

theorem axialLocalizeRatio_trace (α : ℝ) (M : Joint → ℝ → ℂ) (x : Joint) :
    axialLocalizeRatio α M x 0 = axialLocalizeEndpoint α (fun y => M y 0) x := rfl

theorem axialLocalizeRatio_eval (α : ℝ) (M : Joint → ℝ → ℂ) (p : Joint) (ρ : ℝ) :
    axialLocalizeRatio α M (endpointDirection p.1,endpointDirection p.2) ρ =
      (axialCapPairWindow α p : ℂ) * M (endpointDirection p.1,endpointDirection p.2) ρ := by
  simp only [axialLocalizeRatio, axialCapPairWindow, axialCapWindow_direction]

theorem axialLocalizeEndpoint_measurable_bounded (α : ℝ) (M₀ : Joint → ℂ)
    (hM : Measurable M₀) (B : ℝ) (hBound : ∀ p, ‖M₀ p‖ ≤ B) :
    Measurable (axialLocalizeEndpoint α M₀) ∧ ∀ p, ‖axialLocalizeEndpoint α M₀ p‖ ≤ B := by
  have measurable_pair : Measurable (axialCapPairWindow α) :=
    ((axialCapWindow_measurable α).comp measurable_fst).mul ((axialCapWindow_measurable α).comp measurable_snd)
  refine ⟨(Complex.continuous_ofReal.measurable.comp measurable_pair).mul hM, fun p => ?_⟩
  obtain ⟨nonneg_p, le_p⟩ := axialCapWindow_range α p.1
  obtain ⟨nonneg_q, le_q⟩ := axialCapWindow_range α p.2
  have pair_le : axialCapWindow α p.1 * axialCapWindow α p.2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right le_p nonneg_q).trans (by simpa only [one_mul] using le_q)
  rw [axialLocalizeEndpoint, norm_mul, Complex.norm_real, axialCapPairWindow,
    Real.norm_of_nonneg (mul_nonneg nonneg_p nonneg_q)]
  exact (mul_le_of_le_one_left (norm_nonneg _) pair_le).trans (hBound p)

theorem axialLocalizeEndpoint_eval (α : ℝ) (M₀ : Joint → ℂ) (p : Joint) :
    axialLocalizeEndpoint α M₀ (endpointDirection p.1,endpointDirection p.2) =
      (axialCapPairWindow α p : ℂ) * M₀ (endpointDirection p.1,endpointDirection p.2) :=
  axialLocalizeRatio_eval α (fun x _ => M₀ x) p 0

private theorem axial_frequency_pair_ne_zero_ae :
    ∀ᵐ p : Joint ∂(volume : Measure Joint), p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  let μ : Measure E := volume
  have nonzero : ∀ᵐ x : E ∂μ, x ≠ 0 := (Set.countable_singleton (0 : E)).ae_notMem μ
  rw [Measure.volume_eq_prod E E]
  exact ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae nonzero).and
    ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae nonzero)

/-- Localize within a cone where the actual parabolic map has a fixed lower bound. -/
theorem exists_actual_cap_axial_window_localization (B tube outer enlarged : ℝ)
    (hB : 0 < B) (hTube : 0 < tube) (hOut : 0 ≤ outer) (hOE : outer < enlarged) :
    ∃ α L : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < L ∧ L = (α/2)/B ∧
      ∀ (m : Form) (u : Vec) (F : NullCapChart m u),
        ‖u‖ = 1 → ‖F.toFrequency.symm.toContinuousLinearMap‖ ≤ B →
        ∀ (δ : ℝ) (hδ : 0 < δ), 4*B*(5*δ) ≤ 1 →
          let A := capFrequencyEquiv F hδ.ne'
          let P := tsupport (enlargedCapMultiplier m δ (tube * δ^2) outer enlarged u)
          (∀ p : E, p ≠ 0 → A p ∈ P → axialCapWindow α p = 1) ∧
          (∀ p : Joint, axialCapPairWindow α p ≠ 0 →
            p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ L * ‖p.1‖ ≤ ‖A p.1‖ ∧ L * ‖p.2‖ ≤ ‖A p.2‖) ∧
          ∀ (f g h : SchwartzMap E ℂ),
            (∀ p, radianFourier f p ≠ 0 → A p ∈ P) →
            (∀ q, radianFourier g q ≠ 0 → A q ∈ P) →
            ∀ s : Joint → ℂ,
              let localized (p : Joint) := (axialCapPairWindow α p : ℂ) * s p
              (∀ p : Joint, (p.1 ≠ 0 ∧ p.2 ≠ 0) ∨ radianWeight (fun _ => 1) f g h p = 0 →
                radianTrilinearWeight localized f g h p = radianTrilinearWeight s f g h p) ∧
              radianTrilinearForm localized f g h = radianTrilinearForm s f g h := by
  obtain ⟨α, α_pos, α_le, margin⟩ := BoxFourier.exists_enlarged_cap_support_axial_margin B tube outer enlarged
    hB hTube hOut hOE
  let L := (α/2)/B
  refine ⟨α, L, α_pos, α_le, div_pos (half_pos α_pos) hB, rfl, ?_⟩
  intro m u F hu inverse δ hδ small A P
  have plateau (p : E) (hp : p ≠ 0) (hP : A p ∈ P) : axialCapWindow α p = 1 :=
    axialCapWindow_eq_one α_pos hp (margin m u F hu inverse δ hδ small p hP)
  have lower (p : E) (hp : axialCapWindow α p ≠ 0) : p ≠ 0 ∧ L * ‖p‖ ≤ ‖A p‖ := by
    obtain ⟨nonzero, axial⟩ := axialCapWindow_nonzero_cone α_pos hp
    refine ⟨nonzero, capFrequencyEquiv_lower_on_axial_cone F hδ.ne' hB inverse ?_⟩
    rw [frequencyCoordinates_axis]
    exact axial.le
  refine ⟨plateau, ?_, ?_⟩
  · intro p hp
    obtain ⟨nonzero_p, lower_p⟩ := lower p.1 (left_ne_zero_of_mul hp)
    obtain ⟨nonzero_q, lower_q⟩ := lower p.2 (right_ne_zero_of_mul hp)
    exact ⟨nonzero_p, nonzero_q, lower_p, lower_q⟩
  · intro f g h hf hg s localized
    have preserves (p : Joint) (hp : (p.1 ≠ 0 ∧ p.2 ≠ 0) ∨ radianWeight (fun _ => 1) f g h p = 0) :
        radianTrilinearWeight localized f g h p = radianTrilinearWeight s f g h p := by
      rcases hp with nonzero | weight_zero
      · by_cases zero_f : radianFourier f p.1 = 0
        · simp only [radianTrilinearWeight, radianWeight, zero_f, mul_zero, zero_mul]
        by_cases zero_g : radianFourier g p.2 = 0
        · simp only [radianTrilinearWeight, radianWeight, zero_g, mul_zero, zero_mul]
        simp only [radianTrilinearWeight, localized, axialCapPairWindow,
          plateau p.1 nonzero.1 (hf p.1 zero_f), plateau p.2 nonzero.2 (hg p.2 zero_g),
          mul_one, Complex.ofReal_one, one_mul]
      · simp only [radianTrilinearWeight, weight_zero, mul_zero]
    refine ⟨preserves, ?_⟩
    unfold radianTrilinearForm
    congr 1
    apply integral_congr_ae
    filter_upwards [axial_frequency_pair_ne_zero_ae] with p hp
    exact preserves p (Or.inl hp)

end AnalysisFormalization.A05
