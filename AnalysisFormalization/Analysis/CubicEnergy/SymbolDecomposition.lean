module

public import AnalysisFormalization.Analysis.CubicEnergy.LowSymbol
public import AnalysisFormalization.Analysis.CubicEnergy.HomogeneousBounds

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace AnalysisFormalization.A02.FrequencySplit
open Set AnalysisFormalization.RicciSymbol
open scoped ContDiff BigOperators

/-- The joint Cartesian derivative estimates for an order-zero bilinear multiplier symbol. -/
def CoifmanMeyerSymbol (f : E × E → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f {p | p ≠ 0} ∧ ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ η ξ : E, (η,ξ) ≠ 0 → ‖iteratedFDeriv ℝ n f (η,ξ)‖*(‖η‖+‖ξ‖)^n ≤ C

/-- For a real, smooth degree-one symbol the three bilinear symbols have all
Cartesian order-zero bounds, the linear output factor has the corresponding
one-frequency bounds, and the four-dimensional splitting is an exact identity. -/
theorem commutator_symbol_decomposition (b : E → ℝ) (hb : ContDiffOn ℝ ∞ b {x | x ≠ 0})
    (hhom : ∀ t : ℝ, 0<t → ∀ z, b (t • z)=t*b z) :
    (∀ j : Index,
      CoifmanMeyerSymbol (fun p => lowSymbol b j p.1 p.2) ∧
      CoifmanMeyerSymbol (fun p => productSymbol j p.1 p.2) ∧
      CoifmanMeyerSymbol (fun p => inputSymbol j p.1 p.2) ∧
      (ContDiffOn ℝ ∞ (angularComponent b j) {x | x ≠ 0} ∧
        ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, x ≠ 0 →
          ‖iteratedFDeriv ℝ n (angularComponent b j) x‖ * ‖x‖^n ≤ C)) ∧
    ∀ η ξ : E, b (η+ξ) - b ξ =
      (∑ j, η j * lowSymbol b j η ξ) +
      (∑ j, angularComponent b j (η+ξ) * productSymbol j η ξ * ‖η‖) -
      ∑ j, inputSymbol j η ξ * ‖η‖ * angularComponent b j ξ := by
  have joint (f : E × E → ℝ) (smooth : ContDiffOn ℝ ∞ f {p | p ≠ 0})
      (scale : ∀ (s : ℝ), 0 < s → ∀ p, f (s • p) = f p) : CoifmanMeyerSymbol f :=
    ⟨smooth, joint_derivative_bounds f smooth scale⟩
  refine ⟨?_, commutator_symbol_eq b hb (homogeneous_value_zero hhom)⟩
  intro j
  have output := angularComponent_contDiffOn b hb j
  refine ⟨joint _ (lowSymbol_contDiffOn b hb j) ?_, joint _ (productSymbol_contDiffOn j) ?_,
    joint _ (inputSymbol_contDiffOn j) ?_,
    output, degreeZero_derivative_bounds _ output (angularComponent_scale hhom j)⟩
  · rintro s hs ⟨η, ξ⟩
    exact lowSymbol_scale hb hhom j s hs η ξ
  · rintro s hs ⟨η, ξ⟩
    exact (highSymbols_scale j s hs η ξ).1
  · rintro s hs ⟨η, ξ⟩
    exact (highSymbols_scale j s hs η ξ).2

end AnalysisFormalization.A02.FrequencySplit
