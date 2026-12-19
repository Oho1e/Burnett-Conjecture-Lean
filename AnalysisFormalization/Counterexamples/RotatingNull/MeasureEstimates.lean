module

public import AnalysisFormalization.Counterexamples.RotatingNull.AngularHamilton
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-! # Integral bounds from the flat Hamilton derivative -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.RotatingNullMoments.MeasureEstimates

open MeasureTheory Filter
open AnalysisFormalization.RicciSymbol
open CubicExplicit (D)
open scoped ContDiff Topology BigOperators

abbrev Phase := CubicExplicit.Space × Covector

def hamiltonValue (φ : CubicExplicit.Space → ℝ) (p : Phase) : ℝ :=
  flatHamilton (separatedTest φ) p.1 p.2

def temporalValue (φ : CubicExplicit.Space → ℝ) (p : Phase) : ℝ :=
  p.2 1 * p.2 2 * D 0 φ p.1

def weightedValue (β : CubicExplicit.Space → ℝ) (p : Phase) : ℝ :=
  (p.2 0)^2 * β p.1

theorem measurable_hamiltonValue (φ : CubicExplicit.Space → ℝ)
    (hs : ContDiff ℝ ∞ φ) : Measurable (hamiltonValue φ) := by
  have dContinuous : Continuous (fderiv ℝ φ) := hs.continuous_fderiv (by simp)
  have derivative (i : Index) : Measurable (fun p : Phase => D i φ p.1) :=
    ((dContinuous.clm_apply (continuous_const (y := CubicExplicit.basis i))).comp
      continuous_fst).measurable
  have coordinate (i : Index) : Measurable (fun p : Phase => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have angular : Measurable oddAngular := by
    unfold oddAngular euclideanSquare
    fun_prop
  have formula : hamiltonValue φ = fun p : Phase => oddAngular p.2 *
      (-p.2 0 * D 0 φ p.1 + p.2 1 * D 1 φ p.1 + p.2 2 * D 2 φ p.1 + p.2 3 * D 3 φ p.1) :=
    funext fun p => flatHamilton_separated_coordinates φ (hs.differentiable (by simp)) p.1 p.2
  rw [formula]
  exact (angular.comp measurable_snd).mul
    ((((coordinate 0).neg.mul (derivative 0)).add ((coordinate 1).mul (derivative 1))).add
      ((coordinate 2).mul (derivative 2)) |>.add ((coordinate 3).mul (derivative 3)))

theorem integrable_and_integral_error_bound
    (μ : Measure Phase) (φ β : CubicExplicit.Space → ℝ) (hs : ContDiff ℝ ∞ φ)
    (hn : ∀ᵐ p ∂μ, p.2 ≠ 0 ∧ symbolNorm NullScreen.minkowskiInverse p.2 = 0)
    (hβ : ∀ x, (∑ j : Fin 3, |D j.succ φ x|) ≤ β x)
    (ht : Integrable (temporalValue φ) μ) (hb : Integrable (weightedValue β) μ) :
    Integrable (hamiltonValue φ) μ ∧
      |(∫ p, hamiltonValue φ p ∂μ) - (∫ p, temporalValue φ p ∂μ)| ≤ ∫ p, weightedValue β p ∂μ := by
  have bound : ∀ᵐ p ∂μ, ‖hamiltonValue φ p - temporalValue φ p‖ ≤ weightedValue β p := by
    filter_upwards [hn] with p hp
    rw [Real.norm_eq_abs]
    exact (flatHamilton_spatial_error_bound φ (hs.differentiable (by simp)) p.1 p.2 hp.1 hp.2).trans
      (mul_le_mul_of_nonneg_left (hβ p.1) (sq_nonneg _))
  have integrableDifference : Integrable (fun p => hamiltonValue φ p - temporalValue φ p) μ :=
    hb.mono' ((measurable_hamiltonValue φ hs).aestronglyMeasurable.sub ht.aestronglyMeasurable) bound
  have integrable : Integrable (hamiltonValue φ) μ :=
    (integrableDifference.add ht).congr (Eventually.of_forall fun _ => sub_add_cancel _ _)
  refine ⟨integrable, ?_⟩
  rw [← integral_sub integrable ht]
  calc
    _ ≤ ∫ p, ‖hamiltonValue φ p - temporalValue φ p‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun p => hamiltonValue φ p - temporalValue φ p)
    _ ≤ _ := integral_mono_ae integrableDifference.norm hb bound

theorem temporal_integral_bound_of_transport
    (μ : Measure Phase) (φ β : CubicExplicit.Space → ℝ) (hs : ContDiff ℝ ∞ φ)
    (hn : ∀ᵐ p ∂μ, p.2 ≠ 0 ∧ symbolNorm NullScreen.minkowskiInverse p.2 = 0)
    (hβ : ∀ x, (∑ j : Fin 3, |D j.succ φ x|) ≤ β x)
    (ht : Integrable (temporalValue φ) μ) (hb : Integrable (weightedValue β) μ)
    (htransport : (∫ p, hamiltonValue φ p ∂μ) = 0) :
    |∫ p, temporalValue φ p ∂μ| ≤ ∫ p, weightedValue β p ∂μ := by
  simpa only [htransport, zero_sub, abs_neg] using
    (integrable_and_integral_error_bound μ φ β hs hn hβ ht hb).2

end AnalysisFormalization.RotatingNullMoments.MeasureEstimates
