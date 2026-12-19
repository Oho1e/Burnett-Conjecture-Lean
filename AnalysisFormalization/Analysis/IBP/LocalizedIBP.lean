module

public import AnalysisFormalization.Analysis.IBP.CompactIBP

@[expose] public section

/-! # Localization of a directional derivative and a divergence -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.X02.LocalizedIBP

open CompactIBP MeasureTheory
open scoped ContDiff

theorem integral_localized_directional {χ φ F : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hφ : ContDiff ℝ ∞ φ) (hF : ContDiff ℝ ∞ F) (v : Space) :
    (∫ x, χ x * fderiv ℝ F x v * φ x) =
      (∫ x, -(fderiv ℝ χ x v * F x) * φ x) - (∫ x, (χ x * F x) * fderiv ℝ φ x v) := by
  let a (x : Space) := (fderiv ℝ χ x v * F x) * φ x
  let b (x : Space) := (χ x * F x) * fderiv ℝ φ x v
  have a_integrable : Integrable a :=
    (((continuous_directional hχ v).mul hF.continuous).mul hφ.continuous).integrable_of_hasCompactSupport
      (hcχ.fderiv_apply ℝ v).mul_right.mul_right
  have b_integrable : Integrable b :=
    ((hχ.continuous.mul hF.continuous).mul (continuous_directional hφ v)).integrable_of_hasCompactSupport
      hcχ.mul_right.mul_right
  have dtest (x : Space) : fderiv ℝ (fun y => χ y * φ y) x v = fderiv ℝ χ x v * φ x + χ x * fderiv ℝ φ x v := by
    rw [fderiv_fun_mul (hχ.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  calc
    _ = ∫ x, (χ x * φ x) * fderiv ℝ F x v := by
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = -(∫ x, fderiv ℝ (fun y => χ y * φ y) x v * F x) :=
      integral_test_directional (hχ.mul hφ) hcχ.mul_right hF v
    _ = -(∫ x, a x + b x) := by
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      rw [dtest]
      dsimp [a, b]
      ring
    _ = (∫ x, -a x) - (∫ x, b x) := by rw [integral_add a_integrable b_integrable, integral_neg]; ring
    _ = _ := by simp only [a, b, neg_mul]

theorem integral_localized_divergence {χ φ : Space → ℝ} {F : Fin 4 → Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hφ : ContDiff ℝ ∞ φ) (hF : ∀ i, ContDiff ℝ ∞ (F i)) :
    (∫ x, χ x * (∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) * φ x) =
      (∫ x, (-(∑ i, fderiv ℝ χ x (EuclideanSpace.single i 1) * F i x)) * φ x) -
      ∑ i, (∫ x, (χ x * F i x) * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
  let a (i : Fin 4) (x : Space) := -(fderiv ℝ χ x (EuclideanSpace.single i 1) * F i x) * φ x
  let b (i : Fin 4) (x : Space) := (χ x * F i x) * fderiv ℝ φ x (EuclideanSpace.single i 1)
  let c (i : Fin 4) (x : Space) := χ x * fderiv ℝ (F i) x (EuclideanSpace.single i 1) * φ x
  have a_integrable (i : Fin 4) : Integrable (a i) :=
    (((continuous_directional hχ _).mul (hF i).continuous).neg.mul hφ.continuous).integrable_of_hasCompactSupport
      (((hcχ.fderiv_apply ℝ _).mul_right).neg.mul_right)
  have c_integrable (i : Fin 4) : Integrable (c i) :=
    ((hχ.continuous.mul (continuous_directional (hF i) _)).mul hφ.continuous).integrable_of_hasCompactSupport
      hcχ.mul_right.mul_right
  have a_sum (x : Space) : ∑ i, a i x = (-(∑ i, fderiv ℝ χ x (EuclideanSpace.single i 1) * F i x)) * φ x := by
    dsimp only [a]
    rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  calc
    _ = ∫ x, ∑ i, c i x := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [c, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i, ∫ x, c i x := integral_finsetSum _ (fun i _ => c_integrable i)
    _ = ∑ i, ((∫ x, a i x) - (∫ x, b i x)) :=
      Finset.sum_congr rfl (fun i _ => integral_localized_directional hχ hcχ hφ (hF i) _)
    _ = (∫ x, ∑ i, a i x) - ∑ i, ∫ x, b i x := by
      rw [Finset.sum_sub_distrib, integral_finsetSum _ (fun i _ => a_integrable i)]
    _ = _ := by simp_rw [a_sum]; rfl

end AnalysisFormalization.X02.LocalizedIBP
