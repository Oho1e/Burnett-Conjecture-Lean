module

public import AnalysisFormalization.Analysis.AngularCaps.ProjectiveWedgeCaps
public import Mathlib.Analysis.InnerProductSpace.Continuous

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Set
open scoped BigOperators RealInnerProductSpace

theorem projectiveWedgeSq_nonneg (x y : Vec) : 0 ≤ projectiveWedgeSq x y := by
  unfold projectiveWedgeSq coordinateWedgeSq
  exact div_nonneg
    (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_two)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem triad_third_eq_neg_add {p q r : Vec} (h : p + q + r = 0) : r = -(p + q) := by
  calc
    r = (p + q + r) - (p + q) := by abel
    _ = -(p + q) := by rw [h, zero_sub]

theorem coordinateWedgeSq_third_eq_of_triad {p q r : Vec} (h : p + q + r = 0) :
    coordinateWedgeSq p r = coordinateWedgeSq p q := by
  rw [triad_third_eq_neg_add h]
  refine congrArg (fun a : ℝ => a / 2) (Finset.sum_congr rfl fun i _ => ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.neg_apply, PiLp.add_apply]
  ring

/-- In a signed triad the exterior product changes only in sign when the
second frequency is replaced by the third. The normalization retains their norms. -/
theorem projectiveWedgeSq_third_eq_of_triad {p q r : Vec} (h : p + q + r = 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    projectiveWedgeSq p r = (‖q‖^2 / ‖r‖^2) * projectiveWedgeSq p q := by
  unfold projectiveWedgeSq
  rw [coordinateWedgeSq_third_eq_of_triad h]
  field_simp [norm_ne_zero_iff.mpr hp, norm_ne_zero_iff.mpr hq, norm_ne_zero_iff.mpr hr]

/-- Radial cutoff that designates the first input as the low frequency. -/
def lowSlotWeight (ϑ : ℝ → ℝ) (κ : ℝ) (p q r : Vec) : ℝ :=
  ϑ (‖p‖^2 / (κ^2 * (‖q‖^2 + ‖r‖^2)))

theorem high_norm_diff_of_triad {p q r : Vec} (h : p + q + r = 0) :
    ‖q‖ - ‖p‖ ≤ ‖r‖ ∧ ‖r‖ ≤ ‖p‖ + ‖q‖ := by
  have third : r = -(p + q) := triad_third_eq_neg_add h
  have second : q = -(p + r) :=
    triad_third_eq_neg_add (by simpa only [add_right_comm] using h)
  constructor
  · apply sub_le_iff_le_add.mpr
    rw [second, norm_neg, add_comm ‖r‖ ‖p‖]
    exact norm_add_le p r
  · rw [third, norm_neg]
    exact norm_add_le p q

theorem lowSlotWeight_nonzero_small {ϑ : ℝ → ℝ}
    (hCut : ∀ t : ℝ, 1 ≤ t → ϑ t = 0) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1/16)
    {p q r : Vec} (hTriad : p + q + r = 0) (hq : q ≠ 0)
    (hLow : lowSlotWeight ϑ κ p q r ≠ 0) : ‖p‖ ≤ (2*κ)*‖q‖ := by
  have hDenom : 0 < κ^2 * (‖q‖^2 + ‖r‖^2) :=
    mul_pos (pow_pos hκ 2) (add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hq) 2) (sq_nonneg _))
  have ratio_lt : ‖p‖^2 / (κ^2 * (‖q‖^2 + ‖r‖^2)) < 1 :=
    lt_of_not_ge fun h => hLow (hCut _ h)
  have freq := (div_lt_iff₀ hDenom).mp ratio_lt
  by_contra! large
  have qsmall : κ * ‖q‖ ≤ ‖p‖ / 2 := by linarith only [large]
  have rFromTriad :=
    mul_le_mul_of_nonneg_left (high_norm_diff_of_triad hTriad).2 hκ.le
  have scaledP := mul_le_mul_of_nonneg_right hκ'.le (norm_nonneg p)
  have rsmall : κ * ‖r‖ ≤ 3 * ‖p‖ / 4 := by
    linarith only [rFromTriad, scaledP, qsmall, norm_nonneg p]
  have qSq := pow_le_pow_left₀ (mul_nonneg hκ.le (norm_nonneg q)) qsmall 2
  have rSq := pow_le_pow_left₀ (mul_nonneg hκ.le (norm_nonneg r)) rsmall 2
  nlinarith only [freq, qSq, rSq, sq_nonneg ‖p‖]

theorem farAngularWeight_nonzero_one_edge {ϑ : ℝ → ℝ}
    (hFlat : ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → ϑ t = 1)
    {δ : ℝ} (hδ : 0 < δ) {p q r : Vec}
    (hFar : 1 - angularNearWeight ϑ δ p q r ≠ 0) :
    δ^2 / 4 < projectiveWedgeSq p q ∨ δ^2 / 4 < projectiveWedgeSq p r := by
  have cutoff_one {x : Vec} (hx : projectiveWedgeSq p x ≤ δ^2 / 4) :
      ϑ (projectiveWedgeSq p x / δ^2) = 1 :=
    hFlat _ (div_nonneg (projectiveWedgeSq_nonneg p x) (sq_nonneg δ))
      ((div_le_iff₀ (pow_pos hδ 2)).mpr (hx.trans_eq (by ring)))
  by_contra! near
  apply hFar
  simp [angularNearWeight, cutoff_one near.1, cutoff_one near.2]

/-- Both low–high edges stay separated when the low cutoff and the
complementary angular cutoff are nonzero. -/
theorem lowFarWeight_nonzero_separated {ϑ : ℝ → ℝ}
    (hCut : ∀ t : ℝ, 1 ≤ t → ϑ t = 0)
    (hFlat : ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → ϑ t = 1)
    {κ δ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1/16) (hδ : 0 < δ)
    {p q r : Vec} (hTriad : p + q + r = 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hFar : lowSlotWeight ϑ κ p q r * (1 - angularNearWeight ϑ δ p q r) ≠ 0) :
    ‖p‖ ≤ (2*κ)*‖q‖ ∧ δ^2/16 ≤ projectiveWedgeSq p q ∧ δ^2/16 ≤ projectiveWedgeSq p r := by
  obtain ⟨low, far⟩ := mul_ne_zero_iff.mp hFar
  have low_le := lowSlotWeight_nonzero_small hCut hκ hκ' hTriad hq low
  have triangle := high_norm_diff_of_triad hTriad
  have κq_le := mul_le_mul_of_nonneg_right hκ'.le (norm_nonneg q)
  have r_le : ‖r‖ ≤ 2 * ‖q‖ := by linarith only [triangle.2, low_le, κq_le, norm_nonneg q]
  have q_le : ‖q‖ ≤ 2 * ‖r‖ := by linarith only [triangle.1, low_le, κq_le, norm_nonneg q]
  have rpos : 0 < ‖r‖^2 := pow_pos (norm_pos_iff.mpr hr) 2
  have upper : ‖q‖^2 / ‖r‖^2 ≤ 4 := by
    apply (div_le_iff₀ rpos).mpr
    nlinarith only [pow_le_pow_left₀ (norm_nonneg q) q_le 2]
  have lower : 1 / 4 ≤ ‖q‖^2 / ‖r‖^2 := by
    apply (le_div_iff₀ rpos).mpr
    nlinarith only [pow_le_pow_left₀ (norm_nonneg r) r_le 2]
  have ratio := projectiveWedgeSq_third_eq_of_triad hTriad hp hq hr
  have wedge_nonneg := projectiveWedgeSq_nonneg p q
  have lowerEdge : (1 / 4) * projectiveWedgeSq p q ≤ projectiveWedgeSq p r :=
    ratio.symm ▸ mul_le_mul_of_nonneg_right lower wedge_nonneg
  have upperEdge : projectiveWedgeSq p r ≤ 4 * projectiveWedgeSq p q :=
    ratio.symm ▸ mul_le_mul_of_nonneg_right upper wedge_nonneg
  refine ⟨low_le, ?_⟩
  rcases farAngularWeight_nonzero_one_edge hFlat hδ far with pq | pr
  · constructor <;> linarith only [pq, lowerEdge, sq_nonneg δ]
  · constructor <;> linarith only [pr, upperEdge, sq_nonneg δ]

abbrev WedgeTriadAux.FrequencyTriad := Vec × Vec × Vec

open WedgeTriadAux

def WedgeTriadAux.nonzeroLowFarTriads (ϑ : ℝ → ℝ) (κ δ : ℝ) : Set FrequencyTriad :=
  {z | z.1 + z.2.1 + z.2.2 = 0 ∧ z.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ z.2.2 ≠ 0 ∧
    lowSlotWeight ϑ κ z.1 z.2.1 z.2.2 * (1 - angularNearWeight ϑ δ z.1 z.2.1 z.2.2) ≠ 0}

/-- Closure of the nonzero triads on which the low–far weight is nonzero. -/
def InLowFarTriadSupport (ϑ : ℝ → ℝ) (κ δ : ℝ) (p q r : Vec) : Prop :=
  (p, q, r) ∈ closure (nonzeroLowFarTriads ϑ κ δ)

theorem inLowFarTriadSupport_of_nonzero {ϑ : ℝ → ℝ} {κ δ : ℝ} {p q r : Vec}
    (hSum : p + q + r = 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hFar : lowSlotWeight ϑ κ p q r * (1 - angularNearWeight ϑ δ p q r) ≠ 0) :
    InLowFarTriadSupport ϑ κ δ p q r :=
  subset_closure ⟨hSum, hp, hq, hr, hFar⟩

private theorem continuousAt_projectiveWedgeSq_of {a b : FrequencyTriad → Vec}
    (ha : Continuous a) (hb : Continuous b) {z : FrequencyTriad} (hza : a z ≠ 0) (hzb : b z ≠ 0) :
    ContinuousAt (fun w => projectiveWedgeSq (a w) (b w)) z := by
  have norms : Continuous (fun w => ‖a w‖^2 * ‖b w‖^2) :=
    (ha.norm.pow 2).mul (hb.norm.pow 2)
  have pairing_cont : Continuous (fun w => ⟪a w,b w⟫) :=
    continuous_inner.comp (ha.prodMk hb)
  have denominator_ne : ‖a z‖^2 * ‖b z‖^2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hza)) (pow_ne_zero _ (norm_ne_zero_iff.mpr hzb))
  simp only [projectiveWedgeSq, coordinateWedgeSq_eq_gram]
  exact ((norms.sub (pairing_cont.pow 2)).continuousAt.div norms.continuousAt denominator_ne)

private theorem lower_bound_mem_closure {S : Set FrequencyTriad} {z : FrequencyTriad}
    {f : FrequencyTriad → ℝ} {b : ℝ} (hz : z ∈ closure S) (hc : ContinuousAt f z)
    (h : ∀ x ∈ S, b ≤ f x) : b ≤ f z := by
  have maps : MapsTo f S (Ici b) := fun x hx => h x hx
  have mem := hc.continuousWithinAt.mem_closure hz maps
  rw [isClosed_Ici.closure_eq] at mem
  exact mem

/-- Closure preserves the size and separation bounds where the three
frequencies are nonzero. -/
theorem lowFarTriadSupport_separated {ϑ : ℝ → ℝ}
    (hCut : ∀ t : ℝ, 1 ≤ t → ϑ t = 0)
    (hFlat : ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → ϑ t = 1)
    {κ δ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1/16) (hδ : 0 < δ)
    {p q r : Vec} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hFar : InLowFarTriadSupport ϑ κ δ p q r) :
    ‖p‖ ≤ (2*κ)*‖q‖ ∧ δ^2/16 ≤ projectiveWedgeSq p q ∧ δ^2/16 ≤ projectiveWedgeSq p r := by
  let S := nonzeroLowFarTriads ϑ κ δ
  have atClosure : (p, q, r) ∈ closure S := hFar
  have estimate (z : FrequencyTriad) (hz : z ∈ S) :
      ‖z.1‖ ≤ (2*κ)*‖z.2.1‖ ∧ δ^2/16 ≤ projectiveWedgeSq z.1 z.2.1 ∧
        δ^2/16 ≤ projectiveWedgeSq z.1 z.2.2 := by
    obtain ⟨hzsum, hz₁, hz₂, hz₃, hw⟩ := hz
    exact lowFarWeight_nonzero_separated hCut hFlat hκ hκ' hδ hzsum hz₁ hz₂ hz₃ hw
  let diff : FrequencyTriad → ℝ := fun z => (2*κ)*‖z.2.1‖ - ‖z.1‖
  have diffContinuous : Continuous diff :=
    (continuous_const.mul (continuous_fst.comp continuous_snd).norm).sub continuous_fst.norm
  have hDiff : 0 ≤ diff (p, q, r) :=
    lower_bound_mem_closure atClosure diffContinuous.continuousAt fun z hz => sub_nonneg.mpr (estimate z hz).1
  have pqContinuous : ContinuousAt (fun z : FrequencyTriad => projectiveWedgeSq z.1 z.2.1) (p, q, r) :=
    continuousAt_projectiveWedgeSq_of continuous_fst (continuous_fst.comp continuous_snd) hp hq
  have prContinuous : ContinuousAt (fun z : FrequencyTriad => projectiveWedgeSq z.1 z.2.2) (p, q, r) :=
    continuousAt_projectiveWedgeSq_of continuous_fst (continuous_snd.comp continuous_snd) hp hr
  exact ⟨sub_nonneg.mp hDiff,
    lower_bound_mem_closure atClosure pqContinuous (fun z hz => (estimate z hz).2.1),
    lower_bound_mem_closure atClosure prContinuous (fun z hz => (estimate z hz).2.2)⟩

end AnalysisFormalization.Analysis.ProjectiveNullCaps
