module

public import AnalysisFormalization.Analysis.AllScaleTransfer.RadialRatioCorrection
public import AnalysisFormalization.Analysis.AngularCaps.ComparableTriadAngle
public import AnalysisFormalization.Analysis.AllScaleTransfer.RadianTrilinearChange

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace AnalysisFormalization.Analysis.CapFourier

open Set AnalysisFormalization.Analysis.ProjectiveNullCaps
open AnalysisFormalization.A02.FrequencySplit (Joint)
open scoped ContDiff

private theorem comparableSlotWeight_zero_first {ϑ : ℝ → ℝ}
    (hCut : ∀ t : ℝ, 1 ≤ t → ϑ t = 0)
    (hFlat : ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → ϑ t = 1)
    {κ : ℝ} (hκ : 0 < κ) (hκsmall : κ < 1/16) {v : Space} (hv : v ≠ 0) :
    comparableSlotWeight ϑ κ 0 v (-v) = 0 := by
  have first : lowSlotWeight ϑ κ 0 v (-v) = 1 := by
    unfold lowSlotWeight
    simp only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div]
    exact hFlat 0 (by norm_num) (by norm_num)
  have zeroOther (x : Space) (hx : x ≠ 0) : lowSlotWeight ϑ κ x (-x) 0 = 0 := by
    by_contra active
    have bound := lowSlotWeight_nonzero_small hCut hκ hκsmall
      (by simp : x + (-x) + 0 = 0) (neg_ne_zero.mpr hx) active
    rw [norm_neg] at bound
    have κ_lt : 2 * κ < 1 := by linarith only [hκsmall]
    have strict : (2 * κ) * ‖x‖ < ‖x‖ := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right κ_lt (norm_pos_iff.mpr hx)
    exact strict.not_ge bound
  have third : lowSlotWeight ϑ κ (-v) 0 v = 0 := by
    rw [lowSlotWeight_swap_high ϑ κ (-v) 0 v]
    simpa only [neg_neg] using zeroOther (-v) (neg_ne_zero.mpr hv)
  simp [comparableSlotWeight, first, zeroOther v hv, third]

/-- Nonzero comparable weight gives two-sided norm comparison with the
second slot for the first slot and the signed sum. -/
theorem comparableSlotWeight_signed_triad_bounds {ϑ : ℝ → ℝ}
    (hCut : ∀ t : ℝ, 1 ≤ t → ϑ t = 0)
    (hFlat : ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → ϑ t = 1)
    {κ : ℝ} (hκ : 0 < κ) (hκsmall : κ < 1/16) {p q : Space} (hq : q ≠ 0)
    (hComp : comparableSlotWeight ϑ κ p q (-(p+q)) ≠ 0) :
    ((κ/2)*‖q‖ ≤ ‖p‖ ∧ (κ/2)*‖p‖ ≤ ‖q‖) ∧
      ((κ/2)*‖q‖ ≤ ‖-(p+q)‖ ∧ (κ/2)*‖-(p+q)‖ ≤ ‖q‖) := by
  let w := -(p + q)
  change comparableSlotWeight ϑ κ p q w ≠ 0 at hComp
  have p_ne : p ≠ 0 := by
    intro hp
    apply hComp
    simpa only [hp, w, zero_add] using comparableSlotWeight_zero_first hCut hFlat hκ hκsmall hq
  have rotate : comparableSlotWeight ϑ κ q w p ≠ 0 := by
    rwa [← comparableSlotWeight_rotate ϑ κ p q w]
  have w_ne : w ≠ 0 := by
    intro hw
    have sum_zero : p + q = 0 := neg_eq_zero.mp hw
    have q_eq : q = -p := eq_neg_iff_add_eq_zero.mpr (by simpa only [add_comm q p] using sum_zero)
    apply rotate
    rw [comparableSlotWeight_rotate ϑ κ q w p, hw, q_eq]
    exact comparableSlotWeight_zero_first hCut hFlat hκ hκsmall p_ne
  have swap : comparableSlotWeight ϑ κ q p w ≠ 0 := by
    rwa [← comparableSlotWeight_swap_first ϑ κ p q w]
  have last : comparableSlotWeight ϑ κ w q p ≠ 0 := by
    rwa [← comparableSlotWeight_swap_first ϑ κ q w p]
  have sum : p + q + w = 0 := add_neg_cancel _
  have sum_rot : q + w + p = 0 := by
    calc
      _ = p + q + w := by abel
      _ = 0 := sum
  have sum_last : w + q + p = 0 := by
    rw [add_comm w q]
    exact sum_rot
  have compare {u v z : Space} (hu : u ≠ 0) (hv : v ≠ 0) (hz : z ≠ 0) (hs : u + v + z = 0)
      (active : comparableSlotWeight ϑ κ u v z ≠ 0) : (κ / 2) * ‖v‖ ≤ ‖u‖ :=
    (comparableSlotWeight_nonzero_first_ratio hCut hFlat hκ hκsmall hu hv hz hs active).le
  exact ⟨⟨compare p_ne hq w_ne sum hComp,
      compare hq p_ne w_ne (by simpa only [add_comm q p] using sum) swap⟩,
    ⟨compare w_ne hq p_ne sum_last last,
      compare hq w_ne p_ne sum_rot rotate⟩⟩

def comparableRadialLower (κ L U : ℝ) : ℝ := min (1/2) (κ*L/(4*U))

def comparableRadialUpper (κ L U : ℝ) : ℝ := max 2 (4*U/(κ*L))

private theorem normalized_band_of_physical_compare {κ L U r : ℝ} {A : Space ≃L[ℝ] Space}
    (hκ : 0 < κ) (hL : 0 < L) (hU : 0 < U) (hr : 0 < r) {u q : Space}
    (hq : r/2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2*r)
    (hComp : (κ/2)*‖A q‖ ≤ ‖A u‖ ∧ (κ/2)*‖A u‖ ≤ ‖A q‖)
    (hu : L*‖u‖ ≤ ‖A u‖ ∧ ‖A u‖ ≤ U*‖u‖)
    (hqA : L*‖q‖ ≤ ‖A q‖ ∧ ‖A q‖ ≤ U*‖q‖) :
    ‖u‖ ∈ Icc (comparableRadialLower κ L U*r) (comparableRadialUpper κ L U*r) := by
  have κhalf_pos : 0 < κ / 2 := half_pos hκ
  have lower : ((κ / 2) * (L * (r / 2))) / U ≤ ‖u‖ := by
    apply (div_le_iff₀ hU).mpr
    calc
      _ ≤ (κ / 2) * (L * ‖q‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hq.1 hL.le) κhalf_pos.le
      _ ≤ (κ / 2) * ‖A q‖ := mul_le_mul_of_nonneg_left hqA.1 κhalf_pos.le
      _ ≤ ‖A u‖ := hComp.1
      _ ≤ U * ‖u‖ := hu.2
      _ = _ := mul_comm _ _
  have upper : ‖u‖ ≤ U * (2 * r) / ((κ / 2) * L) := by
    apply (le_div_iff₀ (mul_pos κhalf_pos hL)).mpr
    calc
      _ = (κ / 2) * (L * ‖u‖) := by ring
      _ ≤ (κ / 2) * ‖A u‖ := mul_le_mul_of_nonneg_left hu.1 κhalf_pos.le
      _ ≤ ‖A q‖ := hComp.2
      _ ≤ U * ‖q‖ := hqA.2
      _ ≤ _ := mul_le_mul_of_nonneg_left hq.2 hU.le
  constructor
  · calc
      _ ≤ (κ * L / (4 * U)) * r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
      _ = ((κ / 2) * (L * (r / 2))) / U := by
        field_simp [hU.ne']
        ring
      _ ≤ _ := lower
  · calc
      _ ≤ U * (2 * r) / ((κ / 2) * L) := upper
      _ = (4 * U / (κ * L)) * r := by
        field_simp [hκ.ne', hL.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le

/-- Push the physical norm comparisons back through the chart to get a
common normalized band for all three frequencies. -/
theorem comparable_normalized_triad_annulus {ϑ : ℝ → ℝ}
    (hCut : ∀ t : ℝ, 1 ≤ t → ϑ t = 0)
    (hFlat : ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → ϑ t = 1)
    (A : Space ≃L[ℝ] Space) {κ L U r : ℝ}
    (hκ : 0 < κ) (hκsmall : κ < 1/16) (hL : 0 < L) (hU : 0 < U) (hr : 0 < r) {p q : Space}
    (hq : r/2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2*r)
    (hComp : comparableSlotWeight ϑ κ (A p) (A q) (A (-(p+q))) ≠ 0)
    (hpA : L*‖p‖ ≤ ‖A p‖ ∧ ‖A p‖ ≤ U*‖p‖)
    (hqA : L*‖q‖ ≤ ‖A q‖ ∧ ‖A q‖ ≤ U*‖q‖)
    (hwA : L*‖-(p+q)‖ ≤ ‖A (-(p+q))‖ ∧ ‖A (-(p+q))‖ ≤ U*‖-(p+q)‖) :
    let I := Icc (comparableRadialLower κ L U*r) (comparableRadialUpper κ L U*r)
    ‖p‖ ∈ I ∧ ‖q‖ ∈ I ∧ ‖-(p+q)‖ ∈ I := by
  have q_pos : 0 < ‖q‖ := (half_pos hr).trans_le hq.1
  have Aq_ne : A q ≠ 0 := norm_pos_iff.mp ((mul_pos hL q_pos).trans_le hqA.1)
  obtain ⟨p_compare, w_compare⟩ :=
    comparableSlotWeight_signed_triad_bounds hCut hFlat hκ hκsmall Aq_ne
      (by simpa only [map_neg, map_add] using hComp)
  have last : (κ/2)*‖A q‖ ≤ ‖A (-(p+q))‖ ∧ (κ/2)*‖A (-(p+q))‖ ≤ ‖A q‖ := by
    simpa only [map_neg, map_add] using w_compare
  refine ⟨normalized_band_of_physical_compare hκ hL hU hr hq p_compare hpA hqA, ?_,
    normalized_band_of_physical_compare hκ hL hU hr hq last hwA hqA⟩
  constructor
  · calc
      _ ≤ (1 / 2 : ℝ) * r := mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le
      _ = r / 2 := by ring
      _ ≤ ‖q‖ := hq.1
  · exact hq.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)

/-- A radial window with a plateau containing the whole comparable band. -/
def comparableThirdCutoff (a b r : ℝ) (x : Space) : ℝ :=
  radialLowCutoff (b*r) x - radialLowCutoff (a*r/2) x

theorem comparableThirdCutoff_eq_one {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    {x : Space} (hx : ‖x‖ ∈ Icc (a*r) (b*r)) : comparableThirdCutoff a b r x = 1 := by
  have inner : 2 * (a * r / 2) ≤ ‖x‖ := by linarith only [hx.1]
  unfold comparableThirdCutoff
  rw [radialLowCutoff_eq_one (mul_pos hb hr) hx.2, radialLowCutoff_eq_zero (by positivity) inner, sub_zero]

theorem comparableThirdCutoff_smooth_support {a b r : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hr : 0 < r) :
    ContDiff ℝ ∞ (comparableThirdCutoff a b r) ∧
      tsupport (comparableThirdCutoff a b r) ⊆ {x | ‖x‖ ∈ Icc (a*r/2) (2*b*r)} := by
  have smooth (s : ℝ) : ContDiff ℝ ∞ (radialLowCutoff s) := by
    have scale : ContDiff ℝ ∞ (fun x : Space => s⁻¹ • x) := contDiff_id.const_smul _
    exact radialBallBump.contDiff.comp scale
  refine ⟨(smooth _).sub (smooth _), closure_minimal ?_ ?_⟩
  · intro x hx
    change comparableThirdCutoff a b r x ≠ 0 at hx
    have b_pos : 0 < b := ha.trans_le hab
    have radii := mul_le_mul_of_nonneg_right hab hr.le
    constructor
    · by_contra! lower
      have half_le : a * r / 2 ≤ a * r := by linarith only [mul_pos ha hr]
      have outer := lower.le.trans (half_le.trans radii)
      apply hx
      rw [comparableThirdCutoff, radialLowCutoff_eq_one (mul_pos b_pos hr) outer,
        radialLowCutoff_eq_one (by positivity) lower.le, sub_self]
    · by_contra! upper
      have outer : 2 * (b * r) ≤ ‖x‖ := by simpa only [mul_assoc] using upper.le
      have inner : 2 * (a * r / 2) ≤ ‖x‖ := by
        linarith only [radii, outer, mul_pos b_pos hr]
      apply hx
      rw [comparableThirdCutoff, radialLowCutoff_eq_zero (mul_pos b_pos hr) outer,
        radialLowCutoff_eq_zero (by positivity) inner, sub_self]
  · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

def comparableRadialSymbol (ϑ : ℝ → ℝ) (κ r : ℝ) (A : Space ≃L[ℝ] Space)
    (m : Joint → ℂ) (x : Joint) : ℂ :=
  m x * (comparableSlotWeight ϑ κ (A x.1) (A x.2) (A (-(x.1+x.2))) : ℂ) *
    (radialAnnularCutoff r x.2 : ℂ)

/-- The inserted third window equals one wherever the selected source symbol
and comparable radial weight are both active. -/
theorem radianTrilinearForm_comparableThirdCutoff_eq {ϑ : ℝ → ℝ}
    (hCut : ∀ t : ℝ, 1 ≤ t → ϑ t = 0)
    (hFlat : ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → ϑ t = 1)
    (A : Space ≃L[ℝ] Space) {κ L U r : ℝ}
    (hκ : 0 < κ) (hκsmall : κ < 1/16) (hL : 0 < L) (hU : 0 < U) (hr : 0 < r)
    (m : Joint → ℂ)
    (hm : ∀ z : Joint, m z ≠ 0 →
      (L*‖z.1‖ ≤ ‖A z.1‖ ∧ ‖A z.1‖ ≤ U*‖z.1‖) ∧
      (L*‖z.2‖ ≤ ‖A z.2‖ ∧ ‖A z.2‖ ≤ U*‖z.2‖) ∧
      (L*‖-(z.1+z.2)‖ ≤ ‖A (-(z.1+z.2))‖ ∧ ‖A (-(z.1+z.2))‖ ≤ U*‖-(z.1+z.2)‖))
    (f g w : SchwartzMap Space ℂ) :
    let b := comparableRadialSymbol ϑ κ r A m
    let χ := comparableThirdCutoff (comparableRadialLower κ L U) (comparableRadialUpper κ L U) r
    radianTrilinearForm (fun z => b z * (χ (-(z.1+z.2)) : ℂ)) f g w = radianTrilinearForm b f g w := by
  dsimp only
  congr 1
  funext z
  by_cases source_zero : m z = 0
  · simp only [comparableRadialSymbol, source_zero, zero_mul]
  by_cases cmp_zero : comparableSlotWeight ϑ κ (A z.1) (A z.2) (A (-(z.1+z.2))) = 0
  · simp only [comparableRadialSymbol, cmp_zero, Complex.ofReal_zero, mul_zero, zero_mul]
  by_cases annulus_zero : radialAnnularCutoff r z.2 = 0
  · simp only [comparableRadialSymbol, annulus_zero, Complex.ofReal_zero, mul_zero, zero_mul]
  obtain ⟨lo, hi⟩ := radialAnnularCutoff_nonzero hr annulus_zero
  obtain ⟨p_cmp, q_cmp, w_cmp⟩ := hm z source_zero
  have band := comparable_normalized_triad_annulus hCut hFlat A hκ hκsmall hL hU hr
    ⟨lo.le, hi.le⟩ cmp_zero p_cmp q_cmp w_cmp
  have lower_pos : 0 < comparableRadialLower κ L U := lt_min (by norm_num) (by positivity)
  have upper_pos : 0 < comparableRadialUpper κ L U :=
    (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  rw [comparableThirdCutoff_eq_one lower_pos upper_pos hr band.2.2, Complex.ofReal_one, mul_one]

/-- Uniform chart bounds on the three actual cap supports yield the
comparable third cutoff before the chart and scale are chosen. -/
theorem exists_uniform_cap_comparableThirdCutoff (B a outer enlarged : ℝ)
    (hB : 0 < B) (ha : 0 < a) (hOut : 0 ≤ outer) (hOE : outer < enlarged) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧
      ∀ (metric : Form) (u : Vec) (F : NullCapChart metric u), ‖u‖ = 1 →
        ‖F.toFrequency.symm.toContinuousLinearMap‖ ≤ B →
        ∀ (δ : ℝ) (hδ : 0 < δ), 4*B*(5*δ) ≤ 1 →
        ∀ (ϑ : ℝ → ℝ), (∀ t : ℝ, 1 ≤ t → ϑ t = 0) →
          (∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → ϑ t = 1) →
          ∀ κ : ℝ, 0 < κ → κ < 1/16 → ∀ r : ℝ, 0 < r → ∀ m : Joint → ℂ,
            let A := capFrequencyEquiv F hδ.ne'
            let S := tsupport (enlargedCapMultiplier metric δ (a*δ^2) outer enlarged u)
            (∀ z : Joint, m z ≠ 0 → A z.1 ∈ S ∧ A z.2 ∈ S ∧ A (-(z.1+z.2)) ∈ S) →
            ∀ f g w : SchwartzMap Space ℂ,
              let b := comparableRadialSymbol ϑ κ r A m
              let χ := comparableThirdCutoff (comparableRadialLower κ L U) (comparableRadialUpper κ L U) r
              radianTrilinearForm (fun z => b z * (χ (-(z.1+z.2)) : ℂ)) f g w =
                radianTrilinearForm b f g w := by
  obtain ⟨L, U, L_pos, U_pos, compare⟩ :=
    exists_uniform_capFrequency_norm_compare B a outer enlarged hB ha hOut hOE
  refine ⟨L, U, L_pos, U_pos, ?_⟩
  intro m u F hUnit inverseNorm δ hδ small ϑ hCut hFlat κ hκ κsmall r hr symbol A S support f g w
  have capCompare := compare m u F hUnit inverseNorm δ hδ small
  apply radianTrilinearForm_comparableThirdCutoff_eq hCut hFlat A hκ κsmall L_pos U_pos hr symbol _ f g w
  intro z hz
  obtain ⟨hz₁, hz₂, hz₃⟩ := support z hz
  exact ⟨capCompare z.1 hz₁, capCompare z.2 hz₂, capCompare (-(z.1+z.2)) hz₃⟩

theorem radianTrilinearForm_comparableThirdCutoff_eq_identity {ϑ : ℝ → ℝ}
    (hCut : ∀ t : ℝ, 1 ≤ t → ϑ t = 0)
    (hFlat : ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → ϑ t = 1)
    {κ r : ℝ} (hκ : 0 < κ) (hκsmall : κ < 1/16) (hr : 0 < r)
    (m : Joint → ℂ) (f g w : SchwartzMap Space ℂ) :
    let b := comparableRadialSymbol ϑ κ r (ContinuousLinearEquiv.refl ℝ Space) m
    let χ := comparableThirdCutoff (comparableRadialLower κ 1 1) (comparableRadialUpper κ 1 1) r
    radianTrilinearForm (fun z => b z * (χ (-(z.1+z.2)) : ℂ)) f g w = radianTrilinearForm b f g w := by
  exact radianTrilinearForm_comparableThirdCutoff_eq hCut hFlat (ContinuousLinearEquiv.refl ℝ Space)
    hκ hκsmall zero_lt_one zero_lt_one hr m (by intro z _; simp) f g w

end AnalysisFormalization.Analysis.CapFourier
