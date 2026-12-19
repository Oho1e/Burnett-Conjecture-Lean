module

public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonExceptional
public import Mathlib.MeasureTheory.Covering.DensityTheorem

@[expose] public section

/-! # Almost everywhere domination by the centered maximal function -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Metric Filter
open scoped ENNReal Topology

theorem ae_enorm_le_centeredMax (f : Space → ℂ) (hf : Integrable f) :
    ∀ᵐ x ∂volume, ‖f x‖ₑ ≤ centeredMax (fun y => ‖f y‖ₑ) x := by
  let _ : IsUnifLocDoublingMeasure (volume : Measure Space) := by
    refine ⟨16, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr x
    have positive : 0<r := hr
    rw [Measure.addHaar_closedBall_mul volume x (by norm_num : (0:ℝ) ≤ 2) positive.le,
      Measure.addHaar_closedBall_center volume x]
    norm_num [show Module.finrank ℝ Space = 4 from finrank_euclideanSpace_fin]
  have differentiation := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := (volume : Measure Space))
    hf.norm.locallyIntegrable 1
  filter_upwards [differentiation] with x hx
  have contains_center : ∀ᶠ r : ℝ in 𝓝[>] 0, x ∈ closedBall x (1*r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mem_closedBall_self (by simpa using (show 0<r from hr).le)
  have average_limit := hx (fun _ : ℝ => x) id tendsto_id contains_center
  have average_le (r : ℝ) (hr : 0<r) :
      ENNReal.ofReal (⨍ y in closedBall x r, ‖f y‖) ≤ centeredMax (fun y => ‖f y‖ₑ) x := by
    rw [ofReal_setAverage hf.norm.integrableOn (Filter.Eventually.of_forall fun y => norm_nonneg (f y))]
    simp only [ofReal_norm]
    exact le_iSup (fun s : {s : ℝ // 0<s} => (∫⁻ y in closedBall x s, ‖f y‖ₑ) / volume (closedBall x s)) ⟨r,hr⟩
  rw [← ofReal_norm]
  apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp average_limit)
  filter_upwards [self_mem_nhdsWithin] with r hr using average_le r hr

end AnalysisFormalization.Analysis.SignedFourierWindow
