module

public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.MikhlinGradient

@[expose] public section

/-! # Control of the radial multiplier by the Fréchet derivative -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open AnalysisFormalization.RicciSymbol
open Finset MeasureTheory LineDeriv
open scoped ENNReal ContDiff

theorem mikhlin_radial_gradient_bound (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : SchwartzMap E ℂ,
      eLpNorm (radianAction (fun ξ => ‖ξ‖) f) (ENNReal.ofReal p) volume ≤
        C * eLpNorm (fderiv ℝ (f : E → ℂ)) (ENNReal.ofReal p) volume := by
  let P := ENNReal.ofReal p
  choose C finite_C bound using fun j : Index => homogeneous_multiplier_Schwartz_bound _ (mikhlinRiesz_regular j).1
    (mikhlinRiesz_regular j).2 p hp
  refine ⟨∑ j, C j, ENNReal.sum_lt_top.mpr (fun j _ => finite_C j), ?_⟩
  intro f
  let g (j : Index) := mikhlinDerivative j f
  have grad (j : Index) :
      eLpNorm (g j : E → ℂ) P volume ≤ eLpNorm (fderiv ℝ (f : E → ℂ)) P volume := by
    refine eLpNorm_mono (g j).continuous.measurable.aestronglyMeasurable fun x => ?_
    change ‖mikhlinDerivative j f x‖ ≤ _
    simp only [mikhlinDerivative, smul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    simpa using (fderiv ℝ (f : E → ℂ) x).le_opNorm (EuclideanSpace.single j (1 : ℝ))
  rw [mikhlin_radial_derivative_identity, Finset.sum_mul]
  have one_le : 1 ≤ P := by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  apply (eLpNorm_sum_le one_le).trans
  exact sum_le_sum (fun j _ => (bound j (g j)).trans (mul_le_mul_right (grad j) _))

end AnalysisFormalization.A02.FrequencySplit
