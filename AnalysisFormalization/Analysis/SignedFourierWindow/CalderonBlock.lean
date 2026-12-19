module

public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonDifferentiation

@[expose] public section

/-! # Cancellation and integral bounds of a single bad block -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Set
open scoped ENNReal

def badBlock (f : Space → ℂ) (Q : Set Space) : Space → ℂ :=
  Q.indicator (fun z => f z - ⨍ y in Q, f y)

theorem bad_block_integral (f : Space → ℂ) (hf : Integrable f) (Q : Set Space) (hQ : MeasurableSet Q)
    (hfin : volume Q < ⊤) :
    Integrable (badBlock f Q) ∧ (∫ z, badBlock f Q z) = 0 ∧
      (∫ z, ‖badBlock f Q z‖) ≤ 2*∫ z in Q, ‖f z‖ := by
  let mean := ⨍ y in Q, f y
  let _ : Fact (volume Q < ⊤) := ⟨hfin⟩
  have constant_integrable : IntegrableOn (fun _ : Space => mean) Q := integrable_const _
  have centered_integrable : IntegrableOn (fun z => f z - mean) Q := hf.integrableOn.sub constant_integrable
  have mean_integral : volume.real Q • mean = ∫ z in Q, f z := measure_smul_setAverage f hfin.ne
  have mean_bound : volume.real Q * ‖mean‖ ≤ ∫ z in Q, ‖f z‖ := by
    rw [← Real.norm_of_nonneg (measureReal_nonneg : 0 ≤ volume.real Q), ← norm_smul, mean_integral]
    exact norm_integral_le_integral_norm _
  refine ⟨(integrable_indicator_iff hQ).mpr centered_integrable, ?_, ?_⟩
  · rw [badBlock, integral_indicator hQ]
    exact setAverage_sub_setAverage hfin.ne f
  · have magnitude (z : Space) : ‖badBlock f Q z‖ = Q.indicator (fun y => ‖f y - mean‖) z := by
      by_cases hz : z ∈ Q <;> simp [badBlock, hz, mean]
    simp_rw [magnitude]
    rw [integral_indicator hQ]
    calc
      _ ≤ ∫ z in Q, ‖f z‖+‖mean‖ := integral_mono centered_integrable.norm
        (hf.norm.integrableOn.add constant_integrable.norm) (fun z : Space => norm_sub_le (f z) mean)
      _ = (∫ z in Q, ‖f z‖) + volume.real Q * ‖mean‖ := by
        rw [integral_add hf.norm.integrableOn constant_integrable.norm, setIntegral_const, smul_eq_mul]
      _ ≤ _ := by linarith

theorem bounded_region_average (f : Space → ℂ) (Q : Set Space) (hpos : 0 < volume Q) (hfin : volume Q < ⊤)
    (a : ℝ≥0∞) (h : (∫⁻ y in Q, ‖f y‖ₑ) ≤ a*(256*volume Q)) :
    ‖⨍ y in Q, f y‖ₑ ≤ a*256 := by
  let mean := ⨍ y in Q, f y
  have scale : ‖mean‖ₑ * volume Q = ‖∫ y in Q, f y‖ₑ := by
    rw [← measure_smul_setAverage f hfin.ne]
    change ‖mean‖ₑ * volume Q = ‖volume.real Q • mean‖ₑ
    rw [← ofReal_norm (volume.real Q • mean), norm_smul, Real.norm_of_nonneg measureReal_nonneg,
      ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, ENNReal.ofReal_toReal hfin.ne, ofReal_norm, mul_comm]
  have mass := (eNorm_integral_le_lintegral_eNorm (μ := volume.restrict Q) f).trans h
  rw [← scale, ← mul_assoc] at mass
  exact (ENNReal.mul_le_mul_iff_left hpos.ne' hfin.ne).mp mass

end AnalysisFormalization.Analysis.SignedFourierWindow
