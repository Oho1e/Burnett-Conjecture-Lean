module

public import AnalysisFormalization.Analysis.AngularCaps.CapFrequencyCoordinates
public import AnalysisFormalization.Analysis.AngularCaps.ParabolicProfileJets
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-! # Uniform derivatives of radial factors on controlled annuli -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

noncomputable section

namespace AnalysisFormalization.Analysis.CapFourier

open Set Metric AnalysisFormalization.Analysis.ProjectiveNullCaps
open scoped BigOperators ContDiff

abbrev RadialFrequencyMap := Space →L[ℝ] Space

/-- The degree-zero factor relating the two frequency norms. -/
def capRadialFactor (A : RadialFrequencyMap) (p : Space) : ℝ := ‖A p‖ / ‖p‖

/-- The ratio of the two physical frequency norms. -/
def physicalRadialRatio (A : RadialFrequencyMap) (pq : Space × Space) : ℝ :=
  ‖A pq.1‖ / ‖A pq.2‖

def radialJetAnnulus (lo hi : ℝ) : Set Space := {p | lo ≤ ‖p‖ ∧ ‖p‖ ≤ hi}

theorem capRadialFactor_pos_smul (A : RadialFrequencyMap) {r : ℝ} (hr : 0 < r)
    (p : Space) : capRadialFactor A (r • p) = capRadialFactor A p := by
  rw [capRadialFactor, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_div_mul_left _ _ hr.ne'

/-- Separate the ratio of the radii from the two directional factors. -/
theorem physicalRadialRatio_eq_normalized (A : RadialFrequencyMap) {p q : Space}
    (hp : p ≠ 0) (hq : q ≠ 0) (hAq : A q ≠ 0) :
    physicalRadialRatio A (p, q) =
      (‖p‖ / ‖q‖) * (capRadialFactor A (‖p‖⁻¹ • p) / capRadialFactor A (‖q‖⁻¹ • q)) := by
  have p_norm := norm_pos_iff.mpr hp
  have q_norm := norm_pos_iff.mpr hq
  rw [capRadialFactor_pos_smul A (inv_pos.mpr p_norm), capRadialFactor_pos_smul A (inv_pos.mpr q_norm)]
  change ‖A p‖ / ‖A q‖ = (‖p‖ / ‖q‖) * ((‖A p‖ / ‖p‖) / (‖A q‖ / ‖q‖))
  field_simp [p_norm.ne', q_norm.ne', norm_ne_zero_iff.mpr hAq]

private def radialDomain : Set (RadialFrequencyMap × Space) :=
  {z | z.2 ≠ 0 ∧ z.1 z.2 ≠ 0}

private theorem radialDomain_open : IsOpen radialDomain :=
  (isOpen_ne_fun continuous_snd continuous_const).inter
    (isOpen_ne_fun (continuous_fst.clm_apply continuous_snd) continuous_const)

private theorem radialFactor_joint_contDiffOn :
    ContDiffOn ℝ ∞ (fun z : RadialFrequencyMap × Space => capRadialFactor z.1 z.2) radialDomain := by
  have frequency_norm : ContDiffOn ℝ ∞ (fun z : RadialFrequencyMap × Space => ‖z.2‖) radialDomain :=
    contDiff_snd.contDiffOn.norm ℝ (fun _ hz => hz.1)
  have image_norm : ContDiffOn ℝ ∞ (fun z : RadialFrequencyMap × Space => ‖z.1 z.2‖) radialDomain :=
    (contDiff_fst.clm_apply contDiff_snd).contDiffOn.norm ℝ (fun _ hz => hz.2)
  exact image_norm.div frequency_norm (fun _ hz => norm_ne_zero_iff.mpr hz.1)

private theorem radialFactorInv_joint_contDiffOn :
    ContDiffOn ℝ ∞ (fun z : RadialFrequencyMap × Space => (capRadialFactor z.1 z.2)⁻¹) radialDomain :=
  radialFactor_joint_contDiffOn.inv (fun _ hz =>
    div_ne_zero (norm_ne_zero_iff.mpr hz.2) (norm_ne_zero_iff.mpr hz.1))

private def radialPairDomain : Set (RadialFrequencyMap × (Space × Space)) :=
  {z | z.1 z.2.1 ≠ 0 ∧ z.1 z.2.2 ≠ 0}

private theorem radialPairDomain_open : IsOpen radialPairDomain :=
  (isOpen_ne_fun (continuous_fst.clm_apply continuous_snd.fst) continuous_const).inter
    (isOpen_ne_fun (continuous_fst.clm_apply continuous_snd.snd) continuous_const)

private theorem physicalRatio_joint_contDiffOn :
    ContDiffOn ℝ ∞ (fun z : RadialFrequencyMap × (Space × Space) => physicalRadialRatio z.1 z.2)
      radialPairDomain := by
  have numerator : ContDiffOn ℝ ∞ (fun z : RadialFrequencyMap × (Space × Space) => ‖z.1 z.2.1‖)
      radialPairDomain :=
    (contDiff_fst.clm_apply contDiff_snd.fst).contDiffOn.norm ℝ (fun _ hz => hz.1)
  have denominator : ContDiffOn ℝ ∞ (fun z : RadialFrequencyMap × (Space × Space) => ‖z.1 z.2.2‖)
      radialPairDomain :=
    (contDiff_fst.clm_apply contDiff_snd.snd).contDiffOn.norm ℝ (fun _ hz => hz.2)
  exact numerator.div denominator (fun _ hz => norm_ne_zero_iff.mpr hz.2)

theorem physicalRadialRatio_contDiffAt (A : RadialFrequencyMap) {p q : Space}
    (hp : A p ≠ 0) (hq : A q ≠ 0) : ContDiffAt ℝ ∞ (physicalRadialRatio A) (p, q) := by
  have member : (A, (p, q)) ∈ radialPairDomain := ⟨hp, hq⟩
  exact (physicalRatio_joint_contDiffOn.contDiffAt (radialPairDomain_open.mem_nhds member)).comp
    (p, q) (contDiffAt_const.prodMk contDiffAt_id)

/-- The lower norm bound is imposed at the chosen frequency. -/
private def radialData (M L lo hi : ℝ) : Set (RadialFrequencyMap × Space) :=
  {z | ‖z.1‖ ≤ M ∧ z.2 ∈ radialJetAnnulus lo hi ∧ L * ‖z.2‖ ≤ ‖z.1 z.2‖}

private theorem radialData_isCompact (M L lo hi : ℝ) : IsCompact (radialData M L lo hi) := by
  have closed_annulus : IsClosed (radialJetAnnulus lo hi) :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have closed_data : IsClosed (radialData M L lo hi) :=
    (isClosed_le continuous_fst.norm continuous_const).inter
      ((closed_annulus.preimage continuous_snd).inter
        (isClosed_le (continuous_const.mul continuous_snd.norm)
          (continuous_fst.clm_apply continuous_snd).norm))
  exact ((isCompact_closedBall (0 : RadialFrequencyMap) M).prod
    (isCompact_closedBall (0 : Space) hi)).of_isClosed_subset closed_data
    (fun _ hz => ⟨mem_closedBall_zero_iff.mpr hz.1, mem_closedBall_zero_iff.mpr hz.2.1.2⟩)

private theorem radialData_subset_domain {M L lo hi : ℝ} (hL : 0 < L) (hlo : 0 < lo) :
    radialData M L lo hi ⊆ radialDomain := by
  intro z hz
  have frequency_pos : 0 < ‖z.2‖ := hlo.trans_le hz.2.1.1
  have image_pos : 0 < ‖z.1 z.2‖ := (mul_pos hL frequency_pos).trans_le hz.2.2
  exact ⟨norm_pos_iff.mp frequency_pos, norm_pos_iff.mp image_pos⟩

private def radialPairData (M L lo hi : ℝ) : Set (RadialFrequencyMap × (Space × Space)) :=
  {z | (z.1, z.2.1) ∈ radialData M L lo hi ∧ (z.1, z.2.2) ∈ radialData M L lo hi}

private theorem radialPairData_isCompact (M L lo hi : ℝ) : IsCompact (radialPairData M L lo hi) := by
  have closed_one := (radialData_isCompact M L lo hi).isClosed
  have closed_pair : IsClosed (radialPairData M L lo hi) :=
    (closed_one.preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      (closed_one.preimage (continuous_fst.prodMk continuous_snd.snd))
  have compact_box := (isCompact_closedBall (0 : RadialFrequencyMap) M).prod
    ((isCompact_closedBall (0 : Space) hi).prod (isCompact_closedBall (0 : Space) hi))
  exact compact_box.of_isClosed_subset closed_pair (fun _ hz =>
    ⟨mem_closedBall_zero_iff.mpr hz.1.1, mem_closedBall_zero_iff.mpr hz.1.2.1.2,
      mem_closedBall_zero_iff.mpr hz.2.2.1.2⟩)

private theorem radialPairData_subset_domain {M L lo hi : ℝ} (hL : 0 < L) (hlo : 0 < lo) :
    radialPairData M L lo hi ⊆ radialPairDomain :=
  fun _ hz => ⟨(radialData_subset_domain hL hlo hz.1).2, (radialData_subset_domain hL hlo hz.2).2⟩

/-- A common bound for all derivatives through order `n` at frequencies
with controlled images. The map can have a kernel at other frequencies. -/
theorem exists_uniform_radial_norm_jets (M L lo hi : ℝ) (hL : 0 < L) (hlo : 0 < lo)
    (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ A : RadialFrequencyMap, ‖A‖ ≤ M →
      (∀ j ≤ n, ∀ p ∈ radialJetAnnulus lo hi, L * ‖p‖ ≤ ‖A p‖ →
        ‖iteratedFDeriv ℝ j (capRadialFactor A) p‖ ≤ C ∧
        ‖iteratedFDeriv ℝ j (fun x => (capRadialFactor A x)⁻¹) p‖ ≤ C) ∧
      (∀ j ≤ n, ∀ p ∈ radialJetAnnulus lo hi, ∀ q ∈ radialJetAnnulus lo hi,
        L * ‖p‖ ≤ ‖A p‖ → L * ‖q‖ ≤ ‖A q‖ →
        ‖iteratedFDeriv ℝ j (physicalRadialRatio A) (p, q)‖ ≤ C) := by
  have compact_one := radialData_isCompact M L lo hi
  have one_in_domain := radialData_subset_domain (M := M) (hi := hi) hL hlo
  have compact_pair := radialPairData_isCompact M L lo hi
  have pair_in_domain := radialPairData_subset_domain (M := M) (hi := hi) hL hlo
  choose C_factor factor_pos factor_bound using fun j : Fin (n + 1) =>
    exists_uniform_right_slice_iteratedFDeriv radialDomain_open radialFactor_joint_contDiffOn
      compact_one one_in_domain j.val
  choose C_inv inv_pos' inv_bound using fun j : Fin (n + 1) =>
    exists_uniform_right_slice_iteratedFDeriv radialDomain_open radialFactorInv_joint_contDiffOn
      compact_one one_in_domain j.val
  choose C_ratio ratio_pos ratio_bound using fun j : Fin (n + 1) =>
    exists_uniform_right_slice_iteratedFDeriv radialPairDomain_open physicalRatio_joint_contDiffOn
      compact_pair pair_in_domain j.val
  let budget (j : Fin (n + 1)) := C_factor j + C_inv j + C_ratio j
  let C := 1 + ∑ j, budget j
  have budget_nonneg (j : Fin (n + 1)) : 0 ≤ budget j :=
    add_nonneg (add_nonneg (factor_pos j).le (inv_pos' j).le) (ratio_pos j).le
  have each_le (j : Fin (n + 1)) : C_factor j ≤ C ∧ C_inv j ≤ C ∧ C_ratio j ≤ C := by
    have term_le : budget j ≤ ∑ k, budget k :=
      Finset.single_le_sum (fun k _ => budget_nonneg k) (Finset.mem_univ j)
    dsimp only [budget] at term_le
    dsimp only [C]
    exact ⟨by linarith only [term_le, inv_pos' j, ratio_pos j],
      by linarith only [term_le, factor_pos j, ratio_pos j],
      by linarith only [term_le, factor_pos j, inv_pos' j]⟩
  refine ⟨C, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun j _ => budget_nonneg j)), ?_⟩
  intro A norm_A
  constructor
  · intro j hj p p_annulus image_lower
    let k : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have member : (A, p) ∈ radialData M L lo hi := ⟨norm_A, p_annulus, image_lower⟩
    exact ⟨(factor_bound k (A, p) member).trans (each_le k).1,
      (inv_bound k (A, p) member).trans (each_le k).2.1⟩
  · intro j hj p p_annulus q q_annulus image_p image_q
    let k : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have member : (A, (p, q)) ∈ radialPairData M L lo hi :=
      ⟨⟨norm_A, p_annulus, image_p⟩, ⟨norm_A, q_annulus, image_q⟩⟩
    exact (ratio_bound k (A, (p, q)) member).trans (each_le k).2.2

end AnalysisFormalization.Analysis.CapFourier
