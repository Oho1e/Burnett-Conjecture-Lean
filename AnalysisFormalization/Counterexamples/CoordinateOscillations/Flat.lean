module

public import AnalysisFormalization.Counterexamples.CoordinateOscillations.Stretch
public import AnalysisFormalization.Counterexamples.HarmonicShear.Geometry
public import AnalysisFormalization.Algebra.RicciSymbol
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace AnalysisFormalization.CoordinateOscillations
open MeasureTheory Filter
open scoped ContDiff Topology
open CubicExplicit

open HarmonicShear
open Geometry.ConnectionDifference Geometry.BackgroundConnection Geometry.CurvatureDifference
open Geometry.FlatRigidity

def changeAxis (f : ℝ → ℝ) (x : Space) : Space :=
  point (x 0) (f (x 1)) (x 2) (x 3)

theorem smooth_axis {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (changeAxis f) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact contDiff_coordinate 0
  · exact hf.comp (contDiff_coordinate 1)
  · exact contDiff_coordinate 2
  · exact contDiff_coordinate 3

theorem left_axis {f g : ℝ → ℝ} (h : Function.LeftInverse g f) :
    Function.LeftInverse (changeAxis g) (changeAxis f) := by
  intro x
  ext i
  fin_cases i
  · rfl
  · exact h (x 1)
  · rfl
  · rfl

def chart (n : ℕ) := changeAxis (stretch n)

theorem flat_pullback {n : ℕ} (hn : 3 ≤ n) :
    ContDiff ℝ ∞ (chart n) ∧
    (∃ G : Space → Space, ContDiff ℝ ∞ G ∧ Function.LeftInverse G (chart n) ∧
      Function.RightInverse G (chart n)) ∧
    (∀ x, (metricPullback (chart n) x).Nondegenerate) ∧
    ∀ x i j, coordinateRiemann (computedConnection (metricPullback (chart n))) x i j = 0 := by
  obtain ⟨e,he,hf,hg⟩ := global_stretch hn
  unfold chart
  rw [← he]
  have h := left_axis e.left_inv
  exact ⟨smooth_axis hf, ⟨_,smooth_axis hg,h,left_axis e.right_inv⟩,
    metricPullback_nondegenerate (smooth_axis hf) (smooth_axis hg) h,
    metricPullback_riemann_zero (smooth_axis hf) (smooth_axis hg) h⟩

theorem pullback_formula {n : ℕ} (hn : 3 ≤ n) (x v w : Space) :
    metricPullback (chart n) x v w =
      minkowski v w + component n (x 1) * v 1 * w 1 := by
  have hf := ((flat_pullback hn).1.differentiable (by simp) x)
  have hd (i : Fin 4) (u : Space) :
      fderiv ℝ (fun y => chart n y i) x u = fderiv ℝ (chart n) x u i := by
    change fderiv ℝ ((coord i) ∘ chart n) x u = _
    rw [fderiv_comp x (coord i |>.differentiable _) hf, ContinuousLinearMap.fderiv]
    rfl
  have h₁ (u : Space) : fderiv ℝ (chart n) x u 1 = speed n (x 1) * u 1 := by
    rw [← hd]
    change fderiv ℝ (stretch n ∘ coord 1) x u = _
    rw [((stretch_deriv hn (x 1)).comp_hasFDerivAt x (coord 1).hasFDerivAt).fderiv]
    rfl
  have he (i : Fin 4) (hi : i ≠ 1) (u : Space) : fderiv ℝ (chart n) x u i = u i := by
    rw [← hd]
    have h : (fun y => chart n y i) = coord i := by
      funext y
      fin_cases i <;> first | rfl | exact (hi rfl).elim
    rw [h, ContinuousLinearMap.fderiv]
    rfl
  simp only [metricPullback, LinearMap.BilinForm.comp_apply, ContinuousLinearMap.coe_coe,
    minkowski, LinearMap.mk₂_apply, minkowskiPair, h₁, he 0 (by decide), he 2 (by decide),
    he 3 (by decide), component]
  ring

theorem component_partial {n : ℕ} (hn : 3 ≤ n) (x : Space) (i : Fin 4) :
    coordPartial i (fun y : Space => component n (y 1)) x =
      gradient n (x 1) * (if i = 1 then 1 else 0) := by
  have hc : ContDiff ℝ ∞ (component n) := by unfold component speed; fun_prop
  rw [coordPartial_comp i hc (contDiff_coordinate 1),coordPartial_coordinate]
  exact congrArg (fun t => t * (if i = 1 then 1 else 0)) (component_deriv hn (x 1)).deriv

/-- Both spacelike rays carry only a longitudinal tensor. -/
theorem longitudinal (s a : ℝ) (hs : s ^ 2 = 1) :
    let ξ : RicciSymbol.Covector := fun i => s * basis 1 i
    let h : RicciSymbol.Tensor2 := fun i j => a * basis 1 i * basis 1 j
    RicciSymbol.symbolNorm (fun i j => minkowskiMatrix i j) ξ = 1 ∧
    (∃ v, h = RicciSymbol.pureGauge ξ v) ∧
    ∀ i j, RicciSymbol.quadraticSymbol (fun k l => minkowskiMatrix k l) ξ h i j = 0 := by
  intro ξ h
  let v : RicciSymbol.Covector := fun i => s * a / 2 * basis 1 i
  have hg : h = RicciSymbol.pureGauge ξ v := by
    funext i j
    unfold h ξ v RicciSymbol.pureGauge
    linear_combination -(a * basis 1 i * basis 1 j) * hs
  refine ⟨?_, ⟨v,hg⟩,?_⟩
  · norm_num [RicciSymbol.symbolNorm, ξ, Fin.sum_univ_four, minkowskiMatrix,
      Matrix.diagonal_apply, sign, basis_apply, ← sq,hs]
  · rw [hg]
    exact RicciSymbol.quadraticSymbol_pureGauge _ _ _

end AnalysisFormalization.CoordinateOscillations
