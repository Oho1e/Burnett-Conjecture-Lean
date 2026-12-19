module

public import AnalysisFormalization.Analysis.GeometricHminusRemainders
public import AnalysisFormalization.Analysis.Cubic.Distribution

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace AnalysisFormalization.CoordinateOscillations
open MeasureTheory Filter
open scoped ContDiff Topology
open CubicExplicit

open Analysis.GeometricHminusRemainders Analysis.HminusStrongL2
open X02.SobolevTestJet (D J)

def partialAt (v : Space) (f : Space → ℝ) (x : Space) := fderiv ℝ f x v

theorem product_rule {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (a b x : Space) :
    f x * partialAt a (partialAt b f) x =
    partialAt a (fun y => f y * partialAt b f y) x - partialAt a f x * partialAt b f x := by
  have hb : ContDiff ℝ ∞ (partialAt b f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  unfold partialAt at *
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hb.differentiable (by simp) x)]
  simp [smul_eq_mul]
  ring

/-- Localized divergence tends to zero in the norm of the dual test space.
Only the first derivative in direction b is bounded on the test support. -/
theorem product_divergence {f : ℕ → Space → ℝ}
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hu : TendstoUniformly f (fun _ => 0) atTop)
    (a b : Space) (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n, ∀ x ∈ tsupport χ, |partialAt b (f n) x| ≤ C) :
    ∃ F : ℕ → Hminus,
      (∀ n (φ : D), F n (X02.GraphDual.testMap J φ) =
        ∫ y, (φ : Space → ℝ) y * (χ y *
          partialAt a (fun z => f n z * partialAt b (f n) z) y)) ∧
      Tendsto F atTop (𝓝 0) := by
  let u := fun n x => f n x * partialAt b (f n) x
  have hs (n : ℕ) : ContDiff ℝ ∞ (u n) :=
    (hf n).mul (((hf n).fderiv_right (by simp)).clm_apply contDiff_const)
  have ht : TendstoUniformlyOn u (fun _ => 0) atTop (tsupport χ) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformly_iff.mp hu (ε / (C+1)) (by positivity)] with n hn
    intro x hx
    have hh := hn x
    rw [dist_zero_left, Real.norm_eq_abs] at hh
    rw [dist_zero_left, Real.norm_eq_abs]
    calc
      |u n x| = |f n x| * |partialAt b (f n) x| := abs_mul _ _
      _ ≤ |f n x| * (C+1) := mul_le_mul_of_nonneg_left (by linarith [hb n x hx]) (abs_nonneg _)
      _ < ε := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp hh
  exact localized_partial_has_strong_realization isOpen_univ hχ hc (Set.subset_univ _)
    (fun n => (hs n).contDiffOn) ht a

theorem fixed_test_estimate (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (a b : Space) (f : Space → ℝ)
    {A B : ℝ} (hA : 0 ≤ A)
    (hf : ∀ x ∈ tsupport χ, |f x| ≤ A)
    (hb : ∀ x ∈ tsupport χ, |partialAt b f x| ≤ B) :
    |∫ x, partialAt a χ x * f x * partialAt b f x| ≤ (∫ x, |partialAt a χ x|) * A * B := by
  have hd : ContDiff ℝ ∞ (partialAt a χ) := (hχ.fderiv_right (by simp)).clm_apply contDiff_const
  have hda := hd.continuous
  have hi : Integrable (fun x => |partialAt a χ x|) := (hda.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ a)).abs
  rw [← Real.norm_eq_abs, ← integral_mul_const, ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hi.mul_const A).mul_const B)
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  by_cases hx : x ∈ tsupport χ
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (hf x hx) (abs_nonneg _))
      (hb x hx) (abs_nonneg _) (by positivity)
  · have hz : partialAt a χ x = 0 := image_eq_zero_of_notMem_tsupport
      (show x ∉ tsupport (partialAt a χ) from
        fun h => hx (Analysis.LocalWeakDerivative.tsupport_directional_subset χ a h))
    simp [hz]

end AnalysisFormalization.CoordinateOscillations
