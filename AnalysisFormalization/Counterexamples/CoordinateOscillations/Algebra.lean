module

public import AnalysisFormalization.Analysis.Cubic.Distribution

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace AnalysisFormalization.CoordinateOscillations
open MeasureTheory Filter
open scoped ContDiff Topology
open CubicExplicit

/-- A constant covariant tensor in Minkowski coordinates. -/
def stress (i j : Fin 4) (_x : Space) : ℝ :=
  if i = j then (if i = 0 then 3 else if i = 1 then -1 else 2) else 0

def evaluation (x v : Space) : ℝ := ∑ i, ∑ j, stress i j x * v i * v j

theorem weakEnergy_no_positive_moment (x : Space) :
    (∀ i j, stress i j x = stress j i x) ∧
    (∑ i, (if i = 0 then (-1 : ℝ) else 1) * stress i i x) = 0 ∧
    (∀ j, (∑ i, (if i = 0 then (-1 : ℝ) else 1) *
      fderiv ℝ (stress i j) x (basis i)) = 0) ∧
    (∀ v : Space, v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 < v 0 ^ 2 → 0 < evaluation x v) ∧
    ¬ ∃ μ : Measure Space, ∀ v : Space,
      evaluation x v = ∫ ξ, (∑ i, ξ i * v i) ^ 2 ∂μ := by
  have formula (v : Space) : evaluation x v =
      3 * v 0 ^ 2 - v 1 ^ 2 + 2 * v 2 ^ 2 + 2 * v 3 ^ 2 := by
    norm_num [evaluation, Fin.sum_univ_four, stress]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = j
    · subst j; rfl
    · simp [stress, h, Ne.symm h]
  · norm_num [Fin.sum_univ_four, stress]
  · intro j
    apply Finset.sum_eq_zero
    intro i _
    unfold stress
    simp
  · intro v h
    rw [formula]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 2), sq_nonneg (v 3)]
  · rintro ⟨μ,h⟩
    have hn : 0 ≤ evaluation x (basis 1) := by
      rw [h]
      exact integral_nonneg fun _ => sq_nonneg _
    norm_num [formula, basis_apply] at hn

/-- A null ray in four dimensions cut at two different Euclidean radii.
The quadratic test is the time-time stress component. -/
theorem unweighted_section_failure :
    ∃ (p : Space) (F : Space → Space) (q : Space → ℝ),
      p 0 ^ 2 = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ∧ p ≠ 0 ∧
      (∀ x, F x = (2 : ℝ)⁻¹ • x) ∧
      (∀ (t : ℝ) x, q (t • x) = t ^ 2 * q x) ∧
      (∫ x, q x ∂(Measure.dirac p).map F) ≠ (∫ x, q x ∂Measure.dirac p) ∧
      (∫ x, q x ∂((4 : ENNReal) • Measure.dirac p).map F) =
        (∫ x, q x ∂Measure.dirac p) := by
  let p := basis 0 + basis 1
  let F := fun x : Space => (2 : ℝ)⁻¹ • x
  have hm : Measurable F := by unfold F; fun_prop
  refine ⟨p,F,fun x => x 0 ^ 2, ?_,?_,fun _ => rfl,?_,?_,?_⟩
  · norm_num [p, basis_apply]
  · intro h
    have := congrArg (fun x : Space => x 0) h
    norm_num [p, basis_apply] at this
  · intro t x
    simp [mul_pow]
  · rw [Measure.map_dirac' hm]
    norm_num [F,p,basis_apply]
  · rw [Measure.map_smul,Measure.map_dirac' hm,integral_smul_measure]
    · norm_num [F,p,basis_apply]
    · exact hm.aemeasurable

end AnalysisFormalization.CoordinateOscillations
