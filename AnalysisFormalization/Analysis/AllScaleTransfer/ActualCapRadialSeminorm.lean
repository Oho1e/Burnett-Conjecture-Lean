module

public import AnalysisFormalization.Analysis.AllScaleTransfer.CapRadialNormJets
public import AnalysisFormalization.Analysis.AllScaleTransfer.RadialRatioCorrection

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Analysis.CapFourier

open Set AnalysisFormalization.Analysis.ProjectiveNullCaps
open scoped ContDiff

private theorem parabolicDilation_norm_le {δ : ℝ} (hδ : 0 ≤ δ) (hδone : δ ≤ 1)
    (u : NullFrequencyCoordinates) : ‖parabolicDilation δ u‖ ≤ ‖u‖ := by
  have transverse : ‖δ • u.2.2‖ ≤ ‖u.2.2‖ := by
    rw [norm_smul, Real.norm_of_nonneg hδ]
    exact mul_le_of_le_one_left (norm_nonneg _) hδone
  have quadratic : ‖δ ^ 2 * u.2.1‖ ≤ ‖u.2.1‖ := by
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg δ)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hδ hδone)
  simpa only [parabolicDilation, Prod.norm_def] using max_le_max (le_refl ‖u.1‖)
    (max_le_max quadratic transverse)

/-- The parabolic dilation is a contraction in the product norm, so the frequency
map is controlled by the chart and the fixed coordinate change. -/
theorem capFrequencyEquiv_opNorm_le {m : Form} {w : Vec} (F : NullCapChart m w)
    {δ B : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hB : 0 ≤ B)
    (hF : ‖F.toFrequency.toContinuousLinearMap‖ ≤ B) :
    ‖(capFrequencyEquiv F hδ.ne').toContinuousLinearMap‖ ≤
      B * ‖frequencyCoordinates.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB (norm_nonneg _))
  intro p
  change ‖capFrequencyEquiv F hδ.ne' p‖ ≤ _
  rw [capFrequencyEquiv_apply, mul_assoc]
  let u := frequencyCoordinates p
  change ‖F.toFrequency (parabolicDilation δ u)‖ ≤ _
  have inputBound := (parabolicDilation_norm_le hδ.le hδone u).trans
    (frequencyCoordinates.toContinuousLinearMap.le_opNorm p)
  exact (F.toFrequency.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul hF inputBound (norm_nonneg _) hB)

/-- On the axial cone the preserved first coordinate bounds the input norm
from below after applying the chart. -/
theorem capFrequencyEquiv_lower_on_axial_cone {m : Form} {w : Vec} (F : NullCapChart m w)
    {δ B axial : ℝ} (hδ : δ ≠ 0) (hB : 0 < B) (hI : ‖F.toFrequency.symm.toContinuousLinearMap‖ ≤ B)
    {p : Space} (hCone : axial * ‖p‖ ≤ |(frequencyCoordinates p).1|) :
    (axial / B) * ‖p‖ ≤ ‖capFrequencyEquiv F hδ p‖ := by
  rw [capFrequencyEquiv_apply, div_mul_eq_mul_div, div_le_iff₀ hB]
  let u := parabolicDilation δ (frequencyCoordinates p)
  change axial * ‖p‖ ≤ ‖F.toFrequency u‖ * B
  calc
    _ ≤ |(frequencyCoordinates p).1| := hCone
    _ ≤ ‖u‖ := by
      simp only [u, parabolicDilation, Prod.norm_def, ← Real.norm_eq_abs]
      exact le_max_left _ _
    _ = ‖F.toFrequency.symm (F.toFrequency u)‖ := by rw [F.toFrequency.symm_apply_apply]
    _ ≤ ‖F.toFrequency.symm.toContinuousLinearMap‖ * ‖F.toFrequency u‖ :=
      F.toFrequency.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ B * ‖F.toFrequency u‖ := mul_le_mul_of_nonneg_right hI (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- The physical ratio at two annular scales with a dyadic gap. -/
def annularPhysicalRatio (A : Space ≃L[ℝ] Space) (r : ℝ) (s : ℕ) (pq : Space × Space) : ℝ :=
  ‖A ((r / (2 : ℝ)^s) • pq.1)‖ / ‖A (r • pq.2)‖

theorem annularPhysicalRatio_eq_gap_mul (A : Space ≃L[ℝ] Space) {r : ℝ} (hr : 0 < r) (s : ℕ) :
    annularPhysicalRatio A r s =
      fun pq => (1 / (2 : ℝ)^s) * physicalRadialRatio A.toContinuousLinearMap pq := by
  ext pq
  by_cases hq : pq.2 = 0
  · simp [annularPhysicalRatio, physicalRadialRatio, hq]
  · exact physical_ratio_scaled A hr s pq.1 pq.2 hq

/-- The scale factor is the dyadic scale at the integer high index minus the gap. -/
theorem annularPhysicalRatio_eq_dyadic (A : Space ≃L[ℝ] Space) (k : ℤ) (s : ℕ) :
    annularPhysicalRatio A ((2 : ℝ)^k) s =
      fun pq => ‖A (((2 : ℝ)^(k - (s : ℤ))) • pq.1)‖ / ‖A (((2 : ℝ)^k) • pq.2)‖ := by
  have two_ne : (2 : ℝ) ≠ 0 := by norm_num
  funext pq
  simp only [annularPhysicalRatio, zpow_sub₀ two_ne, zpow_natCast]

theorem iteratedFDeriv_annularPhysicalRatio (A : Space ≃L[ℝ] Space) {r : ℝ} (hr : 0 < r)
    (s j : ℕ) {p q : Space} (hp : p ≠ 0) (hq : q ≠ 0) :
    iteratedFDeriv ℝ j (annularPhysicalRatio A r s) (p,q) =
      (1 / (2 : ℝ)^s) • iteratedFDeriv ℝ j (physicalRadialRatio A.toContinuousLinearMap) (p,q) := by
  have nonzero (x : Space) (hx : x ≠ 0) : A.toContinuousLinearMap x ≠ 0 := by
    intro h
    exact hx (A.injective (h.trans A.map_zero.symm))
  have ratioSmooth : ContDiffAt ℝ j (physicalRadialRatio A.toContinuousLinearMap) (p, q) :=
    (physicalRadialRatio_contDiffAt A.toContinuousLinearMap (nonzero p hp) (nonzero q hq)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  rw [annularPhysicalRatio_eq_gap_mul A hr]
  exact iteratedFDeriv_const_smul_apply' (a := 1 / (2 : ℝ)^s) ratioSmooth

/-- Nonzero scaling preserves the topological support of the enlarged multiplier. -/
theorem capFrequencyEquiv_enlarged_tsupport_smul_iff {m : Form} {w : Vec} (F : NullCapChart m w)
    {δ : ℝ} (hδ : δ ≠ 0) (η outer enlarged : ℝ) {r : ℝ} (hr : r ≠ 0) (p : Space) :
    capFrequencyEquiv F hδ (r • p) ∈ tsupport (enlargedCapMultiplier m δ η outer enlarged w) ↔
      capFrequencyEquiv F hδ p ∈ tsupport (enlargedCapMultiplier m δ η outer enlarged w) := by
  let M := enlargedCapMultiplier m δ η outer enlarged w
  let scale : Space ≃ₜ Space := Homeomorph.smulOfNeZero r hr
  have supportPreimage : scale ⁻¹' Function.support M = Function.support M := by
    ext x
    change M (r • x) ≠ 0 ↔ M x ≠ 0
    dsimp only [M]
    rw [enlargedCapMultiplier_degreeZero m δ η outer enlarged w r hr x]
  rw [map_smul]
  change capFrequencyEquiv F hδ p ∈ scale ⁻¹' closure (Function.support M) ↔
    capFrequencyEquiv F hδ p ∈ closure (Function.support M)
  rw [scale.preimage_closure, supportPreimage]

/-- One radial derivative bound holds on the annulus intersected with the
axial cone or the enlarged cap support. -/
theorem exists_uniform_capFrequency_radial_seminorms (B tube outer enlarged axial lo hi : ℝ)
    (hB : 0 < B) (hTube : 0 < tube) (hOut : 0 ≤ outer) (hOE : outer < enlarged)
    (hAxial : 0 < axial) (hlo : 0 < lo) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : Form) (w : Vec) (F : NullCapChart m w),
      ‖w‖ = 1 → ‖F.toFrequency.toContinuousLinearMap‖ ≤ B →
      ‖F.toFrequency.symm.toContinuousLinearMap‖ ≤ B →
      ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 → 4*B*(5*δ) ≤ 1 →
        let A := capFrequencyEquiv F hδ.ne'
        let D : Set Space := radialJetAnnulus lo hi ∩
          ({p : Space | axial * ‖p‖ ≤ |(frequencyCoordinates p).1|} ∪
            (A ⁻¹' tsupport (enlargedCapMultiplier m δ (tube*δ^2) outer enlarged w)))
        (∀ j ≤ n, ∀ p ∈ D,
          ‖iteratedFDeriv ℝ j (capRadialFactor A.toContinuousLinearMap) p‖ ≤ C ∧
          ‖iteratedFDeriv ℝ j (fun x => (capRadialFactor A.toContinuousLinearMap x)⁻¹) p‖ ≤ C) ∧
        (∀ j ≤ n, ∀ p ∈ D, ∀ q ∈ D,
          ‖iteratedFDeriv ℝ j (physicalRadialRatio A.toContinuousLinearMap) (p,q)‖ ≤ C ∧
          ∀ (r : ℝ), 0 < r → ∀ s : ℕ,
            ‖iteratedFDeriv ℝ j (annularPhysicalRatio A r s) (p,q)‖ ≤ C / (2 : ℝ)^s) := by
  obtain ⟨Lcap, _, hLcap, _, compareCap⟩ :=
    exists_uniform_capFrequency_norm_compare B tube outer enlarged hB hTube hOut hOE
  let L := min Lcap (axial / B)
  obtain ⟨C, hC, budget⟩ := exists_uniform_radial_norm_jets
    (B * ‖frequencyCoordinates.toContinuousLinearMap‖) L lo hi
    (lt_min hLcap (div_pos hAxial hB)) hlo n
  refine ⟨C, hC, ?_⟩
  intro m w F hw hF hInv δ hδ hδone hSmall A D
  have lower (p : Space) (hp : p ∈ D) : L * ‖p‖ ≤ ‖A p‖ := by
    rcases hp.2 with cone | cap
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg p)).trans
        (capFrequencyEquiv_lower_on_axial_cone F hδ.ne' hB hInv cone)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg p)).trans
        (compareCap m w F hw hInv δ hδ hSmall p cap).1
  have upper := capFrequencyEquiv_opNorm_le F hδ hδone hB.le hF
  obtain ⟨singleJet, pairJet⟩ := budget A.toContinuousLinearMap upper
  refine ⟨fun j hj p hp => singleJet j hj p hp.1 (lower p hp), ?_⟩
  intro j hj p hp q hq
  have ratioJet := pairJet j hj p hp.1 q hq.1 (lower p hp) (lower q hq)
  refine ⟨ratioJet, fun r hr s => ?_⟩
  have hp_ne := norm_pos_iff.mp (hlo.trans_le hp.1.1)
  have hq_ne := norm_pos_iff.mp (hlo.trans_le hq.1.1)
  rw [iteratedFDeriv_annularPhysicalRatio A hr s j hp_ne hq_ne, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 : ℝ)^s)]
  calc
    _ ≤ (1 / (2 : ℝ)^s) * C := mul_le_mul_of_nonneg_left ratioJet (by positivity)
    _ = C / (2 : ℝ)^s := by rw [one_div, div_eq_mul_inv, mul_comm]

end AnalysisFormalization.Analysis.CapFourier
