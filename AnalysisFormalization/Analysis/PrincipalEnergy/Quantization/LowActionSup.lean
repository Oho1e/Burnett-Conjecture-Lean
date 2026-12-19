module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Quantization.LowFrequencyCommutator

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.FirstOrderDyadic

open MeasureTheory Filter AnalysisFormalization.Microlocal.AngularDyadicKernel

/-- The actual low-frequency action has a uniform pointwise estimate on
bounded Schwartz inputs, using the same integrable spatial kernel majorant. -/
theorem exists_lowAction_sup_bound {a : E → E → ℂ} (ha : FrequencyOrderOne a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (r : SchwartzMap E ℂ) (U : ℝ), 0 ≤ U →
      (∀ y, ‖r y‖ ≤ U) → ∀ x, ‖firstOrderLowAction a r x‖ ≤ D*U := by
  obtain ⟨C,hC,hI,hBound⟩ := exists_lowKernel_integrable_profile ha
  let env (z : E) := C*((1+‖z‖^2)^3)⁻¹
  refine ⟨∫ z, env z,integral_nonneg (fun z => by dsimp [env]; positivity),?_⟩
  intro r U hU hr x
  rw [firstOrderLowAction_eq_kernel ha r r.integrable]
  let shift (y : E) : E := x-y
  have ht : MeasurePreserving shift (volume : Measure E) (volume : Measure E) :=
    (volume : Measure E).measurePreserving_sub_left x
  have hEnv : Integrable env (volume : Measure E) := hI
  have hI' : Integrable (env ∘ shift) (volume : Measure E) := ht.integrable_comp_of_integrable hEnv
  have hMeas : AEStronglyMeasurable env ((volume : Measure E).map shift) := by
    rw [ht.map_eq]
    exact hEnv.aestronglyMeasurable
  have hEq : (∫ y, env (x-y)) = ∫ z, env z := by
    calc
      _ = ∫ z, env z ∂((volume : Measure E).map shift) :=
        (integral_map ht.measurable.aemeasurable hMeas).symm
      _ = _ := by rw [ht.map_eq]
  calc
    _ ≤ ∫ y, ‖firstOrderLowKernel a x (x-y)*r y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, U*env (x-y) := integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _) (hI'.const_mul U)
      (Eventually.of_forall fun y => by
        change ‖firstOrderLowKernel a x (x-y) * r y‖ ≤ U * env (x-y)
        rw [norm_mul,mul_comm U]
        exact mul_le_mul (hBound x (x-y)) (hr y) (norm_nonneg _) (by dsimp [env]; positivity))
    _ = _ := by rw [integral_const_mul,hEq,mul_comm]

end AnalysisFormalization.Analysis.FirstOrderDyadic
