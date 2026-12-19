module

public import AnalysisFormalization.Counterexamples.RotatingNull.ScaledCutoffs
public import AnalysisFormalization.Counterexamples.RotatingNull.SpacetimeSplit
public import AnalysisFormalization.Counterexamples.RotatingNull.TimeIntegral

@[expose] public section

/-! # Separated spacetime cutoffs and their differentiated integrals -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section

namespace AnalysisFormalization.RotatingNullMoments.SpacetimeCutoffs

open Set MeasureTheory
open scoped ContDiff Topology BigOperators
open AnalysisFormalization.RotatingNullMoments.ScaledCutoffs
open CubicExplicit (D basis coord)

abbrev Base := CubicExplicit.Space
abbrev Spatial := EuclideanSpace ℝ (Fin 3)

def splitL : Base ≃L[ℝ] ℝ × Spatial :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).trans
    ((Fin.consLinearEquiv ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearEquiv.trans
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm))

theorem splitL_apply (x : Base) : splitL x = (x 0, WithLp.toLp 2 (fun j : Fin 3 => x j.succ)) := rfl

def rest : Base →L[ℝ] Spatial :=
  (ContinuousLinearMap.snd ℝ ℝ Spatial).comp splitL.toContinuousLinearMap

theorem rest_apply (x : Base) : rest x = WithLp.toLp 2 (fun j : Fin 3 => x j.succ) := rfl

theorem rest_basis_time : rest (basis 0) = 0 := by
  ext j
  simp [rest_apply, CubicExplicit.basis_apply, Fin.succ_ne_zero]

theorem rest_basis_spatial (j : Fin 3) :
    rest (basis j.succ) = EuclideanSpace.single j 1 := by
  ext k
  simp [rest_apply, CubicExplicit.basis_apply, PiLp.single_apply]

def separated (χ : ℝ → ℝ) (η : Spatial → ℝ) (x : Base) : ℝ := χ (x 0) * η (rest x)

theorem separated_smooth (χ : ℝ → ℝ) (η : Spatial → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (separated χ η) :=
  (hχ.comp (coord 0).contDiff).mul (hη.comp rest.contDiff)

theorem separated_compactSupport (χ : ℝ → ℝ) (η : Spatial → ℝ)
    (hχ : HasCompactSupport χ) (hη : HasCompactSupport η) : HasCompactSupport (separated χ η) := by
  have product : HasCompactSupport (fun p : ℝ × Spatial => χ p.1 * η p.2) := by
    apply HasCompactSupport.intro (hχ.prod hη)
    intro p outside
    by_cases time : p.1 ∈ tsupport χ
    · have space : p.2 ∉ tsupport η := fun h => outside ⟨time, h⟩
      rw [image_eq_zero_of_notMem_tsupport space, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport time, zero_mul]
  exact product.comp_homeomorph splitL.toHomeomorph

theorem separated_time_support (χ : ℝ → ℝ) (η : Spatial → ℝ) (I : Set ℝ)
    (hχ : tsupport χ ⊆ I) : tsupport (separated χ η) ⊆ {x | x 0 ∈ I} := by
  have support : tsupport (separated χ η) ⊆ (fun x : Base => x 0) ⁻¹' tsupport χ := by
    apply closure_minimal _ ((isClosed_tsupport χ).preimage (coord 0).continuous)
    intro x hx
    by_contra ht
    change x 0 ∉ tsupport χ at ht
    exact hx (by unfold separated; rw [image_eq_zero_of_notMem_tsupport ht, zero_mul])
  exact fun _ hx => hχ (support hx)

theorem separated_integrable (χ : ℝ → ℝ) (η : Spatial → ℝ)
    (hχ : Integrable χ) (hη : Integrable η) : Integrable (separated χ η) :=
  RotatingNullSpacetime.integrable_separated χ η hχ hη

theorem separated_integral (χ : ℝ → ℝ) (η : Spatial → ℝ) :
    (∫ x, separated χ η x) = (∫ t, χ t) * ∫ y, η y :=
  RotatingNullSpacetime.integral_separated χ η

private theorem separated_hasFDerivAt (χ : ℝ → ℝ) (η : Spatial → ℝ)
    (hχ : Differentiable ℝ χ) (hη : Differentiable ℝ η) (x : Base) :
    HasFDerivAt (separated χ η)
      (χ (x 0) • (fderiv ℝ η (rest x)).comp rest +
        η (rest x) • (fderiv ℝ χ (x 0)).comp (coord 0)) x := by
  have time : HasFDerivAt (fun y : Base => χ (y 0))
      ((fderiv ℝ χ (x 0)).comp (coord 0)) x :=
    (hχ (x 0)).hasFDerivAt.comp x (coord 0).hasFDerivAt
  have space : HasFDerivAt (fun y : Base => η (rest y))
      ((fderiv ℝ η (rest x)).comp rest) x :=
    (hη (rest x)).hasFDerivAt.comp x rest.hasFDerivAt
  exact time.mul space

theorem separated_D_time (χ : ℝ → ℝ) (η : Spatial → ℝ)
    (hχ : Differentiable ℝ χ) (hη : Differentiable ℝ η) (x : Base) :
    D 0 (separated χ η) x = deriv χ (x 0) * η (rest x) := by
  unfold D
  rw [(separated_hasFDerivAt χ η hχ hη x).fderiv]
  simp [ContinuousLinearMap.comp_apply, rest_basis_time, mul_comm]

theorem separated_D_spatial (χ : ℝ → ℝ) (η : Spatial → ℝ)
    (hχ : Differentiable ℝ χ) (hη : Differentiable ℝ η) (j : Fin 3) (x : Base) :
    D j.succ (separated χ η) x = χ (x 0) * directional j η (rest x) := by
  unfold D
  rw [(separated_hasFDerivAt χ η hχ hη x).fderiv]
  simp [ContinuousLinearMap.comp_apply, rest_basis_spatial, directional, Ne.symm (Fin.succ_ne_zero j)]

def phi (χ : ℝ → ℝ) (R : ℝ) : Base → ℝ := separated χ (scale R spatialBump)

def beta (χ : ℝ → ℝ) (C R : ℝ) (x : Base) : ℝ :=
  χ (x 0) * (C/R) * scale R majorantBump (rest x)

theorem phi_smooth (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (R : ℝ) : ContDiff ℝ ∞ (phi χ R) :=
  separated_smooth χ _ hχ (smooth_scale R _ spatialBump.contDiff)

theorem phi_compactSupport (χ : ℝ → ℝ) (hc : HasCompactSupport χ) (R : ℝ) (hR : 0 < R) :
    HasCompactSupport (phi χ R) :=
  separated_compactSupport χ _ hc (compactSupport_scale R hR.ne' _ spatialBump.hasCompactSupport)

theorem phi_time_support (χ : ℝ → ℝ) (I : Set ℝ) (hχ : tsupport χ ⊆ I) (R : ℝ) :
    tsupport (phi χ R) ⊆ {x | x 0 ∈ I} :=
  separated_time_support χ _ I hχ

theorem beta_eq_separated (χ : ℝ → ℝ) (C R : ℝ) :
    beta χ C R = separated (fun t => χ t * (C/R)) (scale R majorantBump) := rfl

theorem beta_smooth (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (C R : ℝ) :
    ContDiff ℝ ∞ (beta χ C R) := by
  rw [beta_eq_separated]
  exact separated_smooth _ _ (hχ.mul contDiff_const) (smooth_scale R _ majorantBump.contDiff)

theorem beta_compactSupport (χ : ℝ → ℝ) (hc : HasCompactSupport χ) (C R : ℝ) (hR : 0 < R) :
    HasCompactSupport (beta χ C R) := by
  rw [beta_eq_separated]
  exact separated_compactSupport _ _ hc.mul_right (compactSupport_scale R hR.ne' _ majorantBump.hasCompactSupport)

theorem beta_nonneg (χ : ℝ → ℝ) (hn : ∀ t, 0 ≤ χ t)
    (C : ℝ) (hC : 0 ≤ C) (R : ℝ) (hR : 0 < R) (x : Base) : 0 ≤ beta χ C R x :=
  mul_nonneg (mul_nonneg (hn _) (div_nonneg hC hR.le)) majorantBump.nonneg

theorem phi_D_time (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (R : ℝ) (x : Base) :
    D 0 (phi χ R) x = deriv χ (x 0) * scale R spatialBump (rest x) :=
  separated_D_time χ _ (hχ.differentiable (by simp))
    ((smooth_scale R _ spatialBump.contDiff).differentiable (by simp)) x

theorem phi_spatial_majorant (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hn : ∀ t, 0 ≤ χ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ x : Base,
      (∑ j : Fin 3, |D j.succ (phi χ R) x|) ≤ beta χ C R x := by
  obtain ⟨C, positive, bound⟩ := scaled_spatial_derivative_majorant
  refine ⟨C, positive, fun R hR x => ?_⟩
  unfold phi
  simp_rw [separated_D_spatial χ _ (hχ.differentiable (by simp))
    ((smooth_scale R _ spatialBump.contDiff).differentiable (by simp)), abs_mul, abs_of_nonneg (hn (x 0))]
  rw [← Finset.mul_sum]
  calc
    χ (x 0) * derivativeSum (scale R spatialBump) (rest x) ≤
        χ (x 0) * ((C/R) * scale R majorantBump (rest x)) :=
      mul_le_mul_of_nonneg_left (bound R hR (rest x)) (hn _)
    _ = beta χ C R x := by unfold beta; ring

theorem phi_integrable (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (R : ℝ) (hR : 0 < R) : Integrable (phi χ R) :=
  (phi_smooth χ hχ R).continuous.integrable_of_hasCompactSupport (phi_compactSupport χ hc R hR)

theorem beta_integrable (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C R : ℝ) (hR : 0 < R) : Integrable (beta χ C R) :=
  (beta_smooth χ hχ C R).continuous.integrable_of_hasCompactSupport (beta_compactSupport χ hc C R hR)

theorem beta_time_support (χ : ℝ → ℝ) (I : Set ℝ) (hχ : tsupport χ ⊆ I) (C R : ℝ) :
    tsupport (beta χ C R) ⊆ {x | x 0 ∈ I} := by
  rw [beta_eq_separated]
  exact separated_time_support _ _ I (tsupport_mul_subset_left.trans hχ)

private theorem phi_mul_timeFactor (χ g : ℝ → ℝ) (R : ℝ) :
    (fun x : Base => phi χ R x * g (x 0)) =
      separated (fun t => χ t * g t) (scale R spatialBump) := by
  funext x
  unfold phi separated
  ring

theorem phi_cos_two_integrable (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (R : ℝ) (hR : 0 < R) :
    Integrable (fun x : Base => phi χ R x * Real.cos (2 * x 0)) := by
  rw [phi_mul_timeFactor χ (fun t => Real.cos (2*t)) R]
  have continuousWeight : Continuous (fun t : ℝ => Real.cos (2*t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  exact separated_integrable _ _ ((hχ.continuous.mul continuousWeight).integrable_of_hasCompactSupport hc.mul_right)
    (integrable_scale R hR.ne' _ spatialBump.contDiff spatialBump.hasCompactSupport)

theorem phi_cos_two_integral (χ : ℝ → ℝ) (R : ℝ) (hR : 0 < R) :
    (∫ x : Base, phi χ R x * Real.cos (2*x 0)) =
      R^3 * (∫ y : Spatial, spatialBump y) * (∫ t : ℝ, χ t * Real.cos (2*t)) := by
  rw [phi_mul_timeFactor χ (fun t => Real.cos (2*t)) R, separated_integral, integral_scale R hR.le]
  ring

theorem beta_integral (χ : ℝ → ℝ) (C R : ℝ) (hR : 0 < R) :
    (∫ x : Base, beta χ C R x) =
      (C/R) * R^3 * (∫ y : Spatial, majorantBump y) * (∫ t : ℝ, χ t) := by
  rw [beta_eq_separated, separated_integral, integral_scale R hR.le, integral_mul_const]
  ring

private theorem phi_temporal_factorization (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (R : ℝ) :
    (fun x : Base => D 0 (phi χ R) x * (Real.cos (x 0) * Real.sin (x 0))) =
      separated (fun t => deriv χ t * (Real.cos t * Real.sin t)) (scale R spatialBump) := by
  funext x
  rw [phi_D_time χ hχ]
  unfold separated
  ring

theorem phi_temporal_integrable (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (R : ℝ) (hR : 0 < R) :
    Integrable (fun x : Base => D 0 (phi χ R) x * (Real.cos (x 0) * Real.sin (x 0))) := by
  rw [phi_temporal_factorization χ hχ R]
  have time : Integrable (fun t : ℝ => deriv χ t * (Real.cos t * Real.sin t)) :=
    ((hχ.continuous_deriv (by simp)).mul (Real.continuous_cos.mul Real.continuous_sin)).integrable_of_hasCompactSupport
      hc.deriv.mul_right
  exact separated_integrable _ _ time
    (integrable_scale R hR.ne' _ spatialBump.contDiff spatialBump.hasCompactSupport)

theorem phi_temporal_integral (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (R : ℝ) (hR : 0 < R) :
    (∫ x : Base, D 0 (phi χ R) x * (Real.cos (x 0) * Real.sin (x 0))) =
      -(R^3 * (∫ y : Spatial, spatialBump y) * (∫ t : ℝ, χ t * Real.cos (2*t))) := by
  rw [phi_temporal_factorization χ hχ R, separated_integral, integral_scale R hR.le,
    RotatingNullTime.time_integral_identity χ hχ hc]
  ring

end AnalysisFormalization.RotatingNullMoments.SpacetimeCutoffs
