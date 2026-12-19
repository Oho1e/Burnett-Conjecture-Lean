module

public import AnalysisFormalization.Analysis.GaugeProjection.InfraredConvolution
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

namespace AnalysisFormalization.P01

open MeasureTheory
open AnalysisFormalization.A02.FrequencySplit (E)
open AnalysisFormalization.A07 (coordinateDerivative)
open scoped NNReal ContDiff

abbrev InfraredCommutatorAux.direction (b : Fin 4) : E := EuclideanSpace.single b 1

open InfraredCommutatorAux

/-- Actual differentiated commutator kernel of the fixed infrared factor.
The sign is for \(J=I-K*\) and \([J,f]=Jf-fJ\). -/
def projectionInfraredCommutatorKernel (b : Fin 4) (f : E → ℂ) (x y : E) : ℂ :=
  coordinateDerivative b projectionLowKernel (x - y) * (f x - f y) +
    projectionLowKernel (x - y) * fderiv ℝ f y (direction b)

theorem projectionInfraredCommutatorKernel_continuous (b : Fin 4) (f : E → ℂ)
    (hf : ContDiff ℝ 1 f) :
    Continuous (Function.uncurry (projectionInfraredCommutatorKernel b f)) := by
  have hf' : Continuous fun y => fderiv ℝ f y (direction b) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hK := projectionLowKernel.continuous
  have hDK := (coordinateDerivative b projectionLowKernel).continuous
  have hc := hf.continuous
  unfold Function.uncurry projectionInfraredCommutatorKernel
  fun_prop

theorem norm_projectionInfraredCommutatorKernel_le (b : Fin 4) (f : E → ℂ) (L : ℝ≥0)
    (hf : LipschitzWith L f) (x y : E) :
    ‖projectionInfraredCommutatorKernel b f x y‖ ≤ (L : ℝ) * projectionLowMoment b (x - y) := by
  have hd : ‖fderiv ℝ f y (direction b)‖ ≤ (L : ℝ) := by
    have h := (fderiv ℝ f y).le_opNorm (direction b)
    have hUnit : ‖direction b‖ = 1 := by simp only [direction, EuclideanSpace.single, PiLp.norm_single, norm_one]
    rw [hUnit, mul_one] at h
    exact h.trans (norm_fderiv_le_of_lipschitz ℝ hf)
  have hc : ‖f x - f y‖ ≤ (L : ℝ) * ‖x - y‖ := hf.norm_sub_le x y
  unfold projectionInfraredCommutatorKernel projectionLowMoment
  calc
    _ ≤ ‖coordinateDerivative b projectionLowKernel (x - y) * (f x - f y)‖ +
        ‖projectionLowKernel (x - y) * fderiv ℝ f y (direction b)‖ := norm_add_le _ _
    _ ≤ ‖coordinateDerivative b projectionLowKernel (x - y)‖ * ((L : ℝ) * ‖x - y‖) +
        ‖projectionLowKernel (x - y)‖ * (L : ℝ) := by
      simp only [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
    _ = _ := by ring

private theorem integrable_mul_schwartz {g : E → ℂ} (hg : Integrable g)
    (u : SchwartzMap E ℂ) : Integrable (fun y => g y * u y) := by
  exact hg.mul_bdd (c := SchwartzMap.seminorm ℝ 0 0 u) u.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall (u.norm_le_seminorm ℝ))

private theorem sourceDerivative_projectionLowKernel (x y : E) :
    HasFDerivAt (fun z => projectionLowKernel (x - z))
      (-fderiv ℝ (projectionLowKernel : E → ℂ) (x - y)) y := by
  have hy : HasFDerivAt (fun z => x - z) (-(ContinuousLinearMap.id ℝ E)) y := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
    rw [zero_sub] at h
    exact h
  let D : E →L[ℝ] ℂ := fderiv ℝ (projectionLowKernel : E → ℂ) (x - y)
  have hMap : D ∘SL (-(ContinuousLinearMap.id ℝ E)) = -D := by
    ext z
    simp
  have h : HasFDerivAt (fun z => projectionLowKernel (x - z))
      (D ∘SL (-(ContinuousLinearMap.id ℝ E))) y :=
    (projectionLowKernel.differentiableAt (x := x - y)).hasFDerivAt.comp y hy
  rw [hMap] at h
  exact h

private def projectionLowDifference (f : E → ℂ) (x : E) : E → ℂ :=
  fun y => projectionLowKernel (x - y) * (f x - f y)

private theorem projectionLowDifference_differentiable {f : E → ℂ}
    (hf : Differentiable ℝ f) (x : E) : Differentiable ℝ (projectionLowDifference f x) := by
  have hsub : Differentiable ℝ (fun y : E => x - y) :=
    (differentiable_const x).sub differentiable_id
  have hdiff : Differentiable ℝ (fun y : E => f x - f y) := (differentiable_const (f x)).sub hf
  exact (projectionLowKernel.differentiable.comp hsub).mul hdiff

private theorem projectionLowDifference_derivative (b : Fin 4) {f : E → ℂ}
    (hf : Differentiable ℝ f) (x y : E) :
    fderiv ℝ (projectionLowDifference f x) y (direction b) =
      -projectionInfraredCommutatorKernel b f x y := by
  have hdiff : HasFDerivAt (fun z : E => f x - f z) (-fderiv ℝ f y) y := by
    have hs := (hasFDerivAt_const (𝕜 := ℝ) (f x) y).sub (hf y).hasFDerivAt
    rw [zero_sub] at hs
    exact hs
  have hproduct : HasFDerivAt (projectionLowDifference f x)
      (projectionLowKernel (x - y) • (-fderiv ℝ f y) +
        (f x - f y) • (-fderiv ℝ (projectionLowKernel : E → ℂ) (x - y))) y :=
    (sourceDerivative_projectionLowKernel x y).fun_mul hdiff
  have hKernel : fderiv ℝ (projectionLowKernel : E → ℂ) (x - y) (direction b) =
      coordinateDerivative b projectionLowKernel (x - y) := by
    rw [coordinateDerivative, LineDeriv.lineDerivOpCLM_apply,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [hproduct.fderiv]
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, hKernel,
    projectionInfraredCommutatorKernel]
  ring

private theorem projectionLowDifference_integrable {f : E → ℂ} {L : ℝ≥0}
    (hf : Differentiable ℝ f) (hL : LipschitzWith L f) (x : E) :
    Integrable (projectionLowDifference f x) := by
  let weight : E → ℝ := fun z => ‖z‖ * ‖projectionLowKernel z‖
  have hWeight : Integrable weight := by
    simpa only [weight, pow_one] using projectionLowKernel.integrable_pow_mul volume 1
  have hBound : Integrable (fun y : E => (L : ℝ) * weight (x - y)) :=
    (((volume : Measure E).measurePreserving_sub_left x).integrable_comp_of_integrable
      hWeight).const_mul (L : ℝ)
  refine hBound.mono' (projectionLowDifference_differentiable hf x).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  change ‖projectionLowKernel (x - y) * (f x - f y)‖ ≤
    (L : ℝ) * (‖x - y‖ * ‖projectionLowKernel (x - y)‖)
  rw [norm_mul]
  calc
    _ ≤ ‖projectionLowKernel (x - y)‖ * ((L : ℝ) * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (hL.norm_sub_le x y) (norm_nonneg _)
    _ = _ := by ring

/-- Integration by parts for the fixed infrared action with a Lipschitz coefficient. -/
theorem projectionInfraredKernelAction_commutator_derivative (b : Fin 4) (f : E → ℂ)
    (L : ℝ≥0) (hf : ContDiff ℝ 1 f) (hL : LipschitzWith L f)
    (w : SchwartzMap E ℂ) (x : E) :
    projectionInfraredKernelAction (fun y => f y * coordinateDerivative b w y) x -
      f x * projectionInfraredKernelAction (coordinateDerivative b w) x =
    ∫ y, projectionInfraredCommutatorKernel b f x y * w y := by
  let K : SchwartzMap E ℂ := projectionLowKernel
  let v : SchwartzMap E ℂ := coordinateDerivative b w
  let H : E → ℂ := projectionLowDifference f x
  let C : E → ℂ := projectionInfraredCommutatorKernel b f x
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hHdiff : Differentiable ℝ H := projectionLowDifference_differentiable hfd x
  have hD (y : E) : fderiv ℝ H y (direction b) = -C y :=
    projectionLowDifference_derivative b hfd x y
  have hI : Integrable H := projectionLowDifference_integrable hfd hL x
  have hC : Continuous C := by
    let U : E × E → ℂ := Function.uncurry (projectionInfraredCommutatorKernel b f)
    have hU : Continuous U := projectionInfraredCommutatorKernel_continuous b f hf
    have hPair : Continuous (fun y : E => (x, y)) := by fun_prop
    have hSection : Continuous (U ∘ (fun y : E => (x, y))) := hU.comp hPair
    have hEq : C = U ∘ (fun y : E => (x, y)) := rfl
    rw [hEq]
    exact hSection
  let mp : MeasurePreserving (fun y : E => x - y) volume volume :=
    (volume : Measure E).measurePreserving_sub_left x
  have hCI : Integrable C := by
    have hb : Integrable (fun y : E => (L : ℝ) * projectionLowMoment b (x - y)) :=
      (mp.integrable_comp_of_integrable (projectionLowMoment_integrable b)).const_mul (L : ℝ)
    exact hb.mono' hC.aestronglyMeasurable (Filter.Eventually.of_forall
      (norm_projectionInfraredCommutatorKernel_le b f L hL x))
  have hKV : Integrable (fun y => K (x - y) * v y) :=
    integrable_mul_schwartz (mp.integrable_comp_of_integrable K.integrable) v
  have hHV : Integrable (fun y => H y * v y) := integrable_mul_schwartz hI v
  have q (y : E) : K (x - y) * (f y * v y) = f x * (K (x - y) * v y) - H y * v y := by
    unfold H projectionLowDifference
    ring
  calc
    _ = ∫ y, H y * v y := by
      unfold projectionInfraredKernelAction
      change f x * v x - (∫ y, K (x - y) * (f y * v y)) -
        f x * (v x - ∫ y, K (x - y) * v y) = _
      simp_rw [q]
      rw [integral_sub (hKV.const_mul (f x)) hHV, integral_const_mul]
      ring
    _ = _ := by
      have hi : Integrable (fun y => fderiv ℝ H y (direction b) * w y) := by
        simp_rw [hD, neg_mul]
        exact (integrable_mul_schwartz hCI w).neg
      have hvDeriv (y : E) : v y = fderiv ℝ (w : E → ℂ) y (direction b) := by
        rw [show v = coordinateDerivative b w from rfl, coordinateDerivative,
          LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have hwD : Integrable (fun y => H y * fderiv ℝ (w : E → ℂ) y (direction b)) := by
        simp_rw [← hvDeriv]
        exact hHV
      have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (μ := (volume : Measure E)) (f := H) (g := (w : E → ℂ)) (v := direction b)
        hi hwD (integrable_mul_schwartz hI w) (fun y _ => hHdiff y)
        (fun y _ => w.differentiable y)
      simp_rw [← hvDeriv] at ibp
      simp_rw [hD, neg_mul, integral_neg, neg_neg] at ibp
      exact ibp

end AnalysisFormalization.P01
