module

public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.RadianFrequency
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-! # A thick annular cutoff for the signed third frequency -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.CapFourier

open MeasureTheory Set Metric AnalysisFormalization.A02.FrequencySplit
open scoped ContDiff

def radialBallBump : ContDiffBump (0 : E) := ⟨1,2,by norm_num,by norm_num⟩

def radialLowCutoff (r : ℝ) (ξ : E) : ℝ := radialBallBump (r⁻¹ • ξ)

def radialAnnularCutoff (r : ℝ) (ξ : E) : ℝ := radialLowCutoff r ξ - radialLowCutoff (r/2) ξ

private theorem scaled_norm {r : ℝ} (hr : 0<r) (ξ : E) : ‖r⁻¹ • ξ‖ = ‖ξ‖/r := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), div_eq_inv_mul]

theorem radialLowCutoff_eq_one {r : ℝ} (hr : 0 < r) {ξ : E} (hξ : ‖ξ‖ ≤ r) : radialLowCutoff r ξ = 1 := by
  apply radialBallBump.one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, scaled_norm hr]
  exact (div_le_one hr).mpr hξ

theorem radialLowCutoff_eq_zero {r : ℝ} (hr : 0 < r) {ξ : E} (hξ : 2*r ≤ ‖ξ‖) : radialLowCutoff r ξ = 0 := by
  apply radialBallBump.zero_of_le_dist
  rw [dist_zero_right, scaled_norm hr]
  exact (le_div_iff₀ hr).mpr hξ

theorem radialAnnularCutoff_nonzero {r : ℝ} (hr : 0 < r) {ξ : E} (hξ : radialAnnularCutoff r ξ ≠ 0) :
    r/2 < ‖ξ‖ ∧ ‖ξ‖ < 2*r := by
  have half_pos : 0<r/2 := by positivity
  have inside : r/2 < ‖ξ‖ := by
    by_contra! small
    apply hξ
    unfold radialAnnularCutoff
    rw [radialLowCutoff_eq_one hr (by linarith), radialLowCutoff_eq_one half_pos small, sub_self]
  have outside : ‖ξ‖ < 2*r := by
    by_contra! large
    apply hξ
    unfold radialAnnularCutoff
    rw [radialLowCutoff_eq_zero hr large, radialLowCutoff_eq_zero half_pos (by linarith), sub_self]
  exact ⟨inside, outside⟩

theorem radialLowCutoff_scale_le {r : ℝ} (hr : 0 < r) {s : ℕ} (hs : 3 ≤ s) : 2 * (r/(2 : ℝ)^s) ≤ r/4 := by
  have lower : (8:ℝ) ≤ (2:ℝ)^s := calc
    8 = (2:ℝ)^3 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hs
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (pow_pos (by norm_num : (0:ℝ)<2) _)).mpr
  nlinarith [mul_nonneg hr.le (sub_nonneg.mpr lower)]

theorem signed_productFrequency_mem_annulus {r : ℝ} {p q : E} (hp : ‖p‖ ≤ r/4)
    (hq : r/2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2*r) : r/4 ≤ ‖-(p+q)‖ ∧ ‖-(p+q)‖ ≤ (9/4)*r := by
  rw [norm_neg]
  have lower : ‖q‖ ≤ ‖p+q‖+‖p‖ := by simpa only [add_sub_cancel_left] using norm_sub_le (p+q) p
  have upper := norm_add_le p q
  exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

def RadialThirdCutoffAux.productOuterBump : ContDiffBump (0 : E) := ⟨3,4,by norm_num,by norm_num⟩

open RadialThirdCutoffAux

def thickProductCutoff (r : ℝ) (ξ : E) : ℝ := productOuterBump (r⁻¹ • ξ) - radialLowCutoff (r/8) ξ

private theorem outer_one {r : ℝ} (hr : 0<r) {ξ : E} (hξ : ‖ξ‖ ≤ 3*r) : productOuterBump (r⁻¹ • ξ) = 1 := by
  apply productOuterBump.one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, scaled_norm hr]
  exact (div_le_iff₀ hr).mpr hξ

private theorem outer_zero {r : ℝ} (hr : 0<r) {ξ : E} (hξ : 4*r ≤ ‖ξ‖) : productOuterBump (r⁻¹ • ξ) = 0 := by
  apply productOuterBump.zero_of_le_dist
  rw [dist_zero_right, scaled_norm hr]
  exact (le_div_iff₀ hr).mpr hξ

theorem thickProductCutoff_eq_one {r : ℝ} (hr : 0 < r) {ξ : E} (hlo : r/4 ≤ ‖ξ‖) (hhi : ‖ξ‖ ≤ 3*r) :
    thickProductCutoff r ξ = 1 := by
  unfold thickProductCutoff
  rw [outer_one hr hhi, radialLowCutoff_eq_zero (by positivity) (by linarith), sub_zero]

theorem thickProductCutoff_smooth (r : ℝ) : ContDiff ℝ ∞ (thickProductCutoff r) := by
  have scaled (t : ℝ) : ContDiff ℝ ∞ (fun ξ : E => t⁻¹ • ξ) := by fun_prop
  exact (productOuterBump.contDiff.comp (scaled r)).sub (radialBallBump.contDiff.comp (scaled (r/8)))

theorem tsupport_thickProductCutoff_subset {r : ℝ} (hr : 0 < r) :
    tsupport (thickProductCutoff r) ⊆ {ξ | r/8 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4*r} := by
  apply closure_minimal _ ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  intro ξ hξ
  change thickProductCutoff r ξ ≠ 0 at hξ
  have low : r/8 ≤ ‖ξ‖ := by
    by_contra! small
    apply hξ
    unfold thickProductCutoff
    rw [outer_one hr (by linarith), radialLowCutoff_eq_one (by positivity) small.le, sub_self]
  have high : ‖ξ‖ ≤ 4*r := by
    by_contra! large
    apply hξ
    unfold thickProductCutoff
    rw [outer_zero hr large.le, radialLowCutoff_eq_zero (by positivity) (by linarith), sub_self]
  exact ⟨low, high⟩

theorem radianWeight_mul_thickProductCutoff_eq {r : ℝ} (hr : 0 < r) (low high : E → ℝ)
    (hlow : ∀ p, low p ≠ 0 → ‖p‖ ≤ r/4) (hhigh : ∀ q, high q ≠ 0 → r/2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2*r)
    (f g w : SchwartzMap E ℂ) :
    radianWeight (fun x => low x.1 * high x.2 * thickProductCutoff r (-(x.1+x.2))) f g w =
      radianWeight (fun x => low x.1 * high x.2) f g w := by
  have pointwise (x : Joint) : low x.1 * high x.2 * thickProductCutoff r (-(x.1+x.2)) = low x.1 * high x.2 := by
    by_cases lz : low x.1 = 0
    · simp [lz]
    by_cases hz : high x.2 = 0
    · simp [hz]
    have bound := signed_productFrequency_mem_annulus (hlow _ lz) (hhigh _ hz)
    rw [thickProductCutoff_eq_one hr bound.1 (by linarith [bound.2]), mul_one]
  exact congrArg (fun weight : Joint → ℝ => radianWeight weight f g w) (funext pointwise)

theorem radianTrilinear_dyadic_thirdCutoff_eq {r : ℝ} (hr : 0 < r) {s : ℕ} (hs : 3 ≤ s)
    (low : E → ℝ) (hlow : ∀ p, low p ≠ 0 → ‖p‖ ≤ 2*(r/(2 : ℝ)^s)) (m : Joint → ℂ) (f g w : SchwartzMap E ℂ) :
    ((tau^8)⁻¹ • ∫ x, m x *
      radianWeight (fun y => low y.1 * radialAnnularCutoff r y.2 * thickProductCutoff r (-(y.1+y.2))) f g w x) =
    ((tau^8)⁻¹ • ∫ x, m x * radianWeight (fun y => low y.1 * radialAnnularCutoff r y.2) f g w x) := by
  have low_bound (p : E) (hp : low p ≠ 0) : ‖p‖ ≤ r/4 := (hlow p hp).trans (radialLowCutoff_scale_le hr hs)
  have high_bound (q : E) (hq : radialAnnularCutoff r q ≠ 0) : r/2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2*r := by
    obtain ⟨a,b⟩ := radialAnnularCutoff_nonzero hr hq
    exact ⟨a.le,b.le⟩
  exact congrArg (fun weight : Joint → ℂ => (tau^8)⁻¹ • ∫ x, m x * weight x)
    (radianWeight_mul_thickProductCutoff_eq hr low (radialAnnularCutoff r) low_bound high_bound f g w)

end AnalysisFormalization.Analysis.CapFourier
