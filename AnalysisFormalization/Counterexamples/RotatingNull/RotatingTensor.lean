module

public import AnalysisFormalization.Algebra.MinkowskiNull
public import AnalysisFormalization.Analysis.Cubic.Explicit

@[expose] public section

/-! # A rotating tensor formed from two null directions -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.RotatingNullMoments

open AnalysisFormalization.RicciSymbol
open CubicExplicit (D basis coord)
open scoped BigOperators ContDiff

def direction (t : ℝ) : Covector :=
  fun a => if a = 1 then Real.cos t else if a = 2 then Real.sin t else 0

def ray (sign t : ℝ) : Covector :=
  fun a => if a = 0 then -1 else sign * direction t a

def tensor (c t : ℝ) : Tensor2 :=
  fun a b => c * (ray 1 t a * ray 1 t b + ray (-1) t a * ray (-1) t b)

theorem direction_unit (t : ℝ) : ∑ a, (direction t a)^2 = 1 := by
  simp [direction, Fin.sum_univ_succ, Real.cos_sq_add_sin_sq]

theorem ray_null (sign t : ℝ) (hs : sign^2 = 1) :
    symbolNorm NullScreen.minkowskiInverse (ray sign t) = 0 := by
  rw [MinkowskiNull.symbolNorm_eq_coordinates]
  simp [ray, direction, mul_pow, hs]
  nlinarith only [Real.sin_sq_add_cos_sq t]

theorem ray_ne_zero (sign t : ℝ) : ray sign t ≠ 0 := by
  intro zeroRay
  simpa [ray] using congrFun zeroRay 0

theorem tensor_components (c t : ℝ) (a b : Index) :
    tensor c t a b = if a = 0 ∧ b = 0 then 2*c
      else if a = 0 ∨ b = 0 then 0 else 2*c * direction t a * direction t b := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [tensor, ray, ha, hb] <;> ring

theorem tensor_symmetric (c t : ℝ) : ∀ a b, tensor c t a b = tensor c t b a := by
  intro a b
  simp only [tensor, mul_comm (ray 1 t a), mul_comm (ray (-1) t a)]

theorem tensor_trace_free (c t : ℝ) : metricTrace NullScreen.minkowskiInverse (tensor c t) = 0 := by
  simp [metricTrace, NullScreen.minkowskiInverse, tensor_components, direction, Fin.sum_univ_succ]
  nlinarith only [congrArg (fun z : ℝ => 2*c*z) (Real.sin_sq_add_cos_sq t)]

theorem tensor_quadratic (c t : ℝ) (u : Covector) :
    (∑ a, ∑ b, tensor c t a b * u a * u b) =
      c * ((∑ a, ray 1 t a * u a)^2 + (∑ a, ray (-1) t a * u a)^2) := by
  simp [tensor, Fin.sum_univ_succ]
  ring

theorem tensor_positive_semidefinite (c t : ℝ) (hc : 0 ≤ c) (u : Covector) :
    0 ≤ ∑ a, ∑ b, tensor c t a b * u a * u b := by
  rw [tensor_quadratic]
  exact mul_nonneg hc (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem direction_component_smooth (a : Index) :
    ContDiff ℝ ∞ (fun t => direction t a) := by
  unfold direction
  split_ifs <;> fun_prop

theorem ray_component_smooth (sign : ℝ) (a : Index) :
    ContDiff ℝ ∞ (fun t => ray sign t a) := by
  by_cases h : a = 0
  · simpa only [ray, ite_eq_left h] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (-1 : ℝ)))
  · have constant : ContDiff ℝ ∞ (fun _ : ℝ => sign) := contDiff_const
    simpa [ray, h] using constant.mul (direction_component_smooth a)

theorem tensor_component_smooth (c : ℝ) (a b : Index) :
    ContDiff ℝ ∞ (fun t => tensor c t a b) :=
  contDiff_const.mul (((ray_component_smooth 1 a).mul (ray_component_smooth 1 b)).add
    ((ray_component_smooth (-1) a).mul (ray_component_smooth (-1) b)))

theorem tensor_spacetime_smooth (c : ℝ) :
    ContDiff ℝ ∞ (fun x : CubicExplicit.Space => tensor c (x 0)) := by
  apply contDiff_pi.mpr
  intro a
  apply contDiff_pi.mpr
  intro b
  exact (tensor_component_smooth c a b).comp (coord 0).contDiff

def divergence (c : ℝ) (x : CubicExplicit.Space) (b : Index) : ℝ :=
  -D 0 (fun y => tensor c (y 0) 0 b) x +
    D 1 (fun y => tensor c (y 0) 1 b) x +
    D 2 (fun y => tensor c (y 0) 2 b) x +
    D 3 (fun y => tensor c (y 0) 3 b) x

theorem spatial_D_timeOnly (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (i : Index) (hi : i ≠ 0) (x : CubicExplicit.Space) :
    D i (fun y => f (y 0)) x = 0 := by
  change fderiv ℝ (f ∘ coord 0) x (basis i) = 0
  rw [fderiv_comp x (hf (x 0)) (coord 0).differentiableAt]
  simp [ContinuousLinearMap.comp_apply, Ne.symm hi]

theorem tensor_divergence_free (c : ℝ) (x : CubicExplicit.Space) (b : Index) :
    divergence c x b = 0 := by
  have spatial (i : Index) (hi : i ≠ 0) : D i (fun y => tensor c (y 0) i b) x = 0 :=
    spatial_D_timeOnly (fun t => tensor c t i b)
      ((tensor_component_smooth c i b).differentiable (by simp)) i hi x
  have timeComponent : (fun y : CubicExplicit.Space => tensor c (y 0) 0 b) =
      (fun _ => if b = 0 then 2*c else 0) := by
    funext y
    simp [tensor_components]
  unfold divergence
  rw [spatial 1 (by decide), spatial 2 (by decide), spatial 3 (by decide), timeComponent]
  simp [D]

def perpendicular (t : ℝ) (ξ : Covector) : ℝ :=
  -Real.sin t * ξ 1 + Real.cos t * ξ 2

def parallelComponent (t : ℝ) (ξ : Covector) : ℝ :=
  Real.cos t * ξ 1 + Real.sin t * ξ 2

theorem perpendicular_decomposition (t : ℝ) (ξ : Covector) :
    ξ 1 = Real.cos t * parallelComponent t ξ - Real.sin t * perpendicular t ξ ∧
    ξ 2 = Real.sin t * parallelComponent t ξ + Real.cos t * perpendicular t ξ := by
  have coordinate (i : Index) :=
    congrArg (fun z : ℝ => z * ξ i) (Real.sin_sq_add_cos_sq t)
  unfold parallelComponent perpendicular
  exact ⟨by nlinarith only [coordinate 1], by nlinarith only [coordinate 2]⟩

theorem parallel_perpendicular_square (t : ℝ) (ξ : Covector) :
    (parallelComponent t ξ)^2 + (perpendicular t ξ)^2 = (ξ 1)^2 + (ξ 2)^2 := by
  calc
    _ = (Real.sin t ^ 2 + Real.cos t ^ 2) * ((ξ 1)^2 + (ξ 2)^2) := by
      unfold parallelComponent perpendicular
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

theorem null_perpendicular_eq_ray (t : ℝ) (ξ : Covector)
    (hn : symbolNorm NullScreen.minkowskiInverse ξ = 0)
    (hp : perpendicular t ξ = 0) (hz : ξ 3 = 0) :
    ξ = (-ξ 0) • ray 1 t ∨ ξ = (-ξ 0) • ray (-1) t := by
  have components := perpendicular_decomposition t ξ
  have squares := parallel_perpendicular_square t ξ
  rw [MinkowskiNull.symbolNorm_eq_coordinates] at hn
  have parallel : (parallelComponent t ξ)^2 = (ξ 0)^2 := by nlinarith only [hn, hp, hz, squares]
  simp only [hp, mul_zero, sub_zero, add_zero] at components
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp parallel with sign | sign
  · right
    rw [sign] at components
    funext i
    fin_cases i <;> simp [ray, direction, Pi.smul_apply, smul_eq_mul]
    · nlinarith only [components.1]
    · nlinarith only [components.2]
    · exact hz
  · left
    rw [sign] at components
    funext i
    fin_cases i <;> simp [ray, direction, Pi.smul_apply, smul_eq_mul]
    · nlinarith only [components.1]
    · nlinarith only [components.2]
    · exact hz

end AnalysisFormalization.RotatingNullMoments
