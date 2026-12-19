module

public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonGood

@[expose] public section

/-! # The total L¹ mass of the mean-zero blocks -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Set Function
open scoped ENNReal

theorem bad_blocks_total {ι : Type*} [Countable ι] (f : Space → ℂ) (hf : Integrable f)
    (Q : ι → Set Space) (hm : ∀ i, MeasurableSet (Q i)) (hd : Pairwise (Disjoint on Q))
    (hfin : ∀ i, volume (Q i) < ⊤) :
    (∑' i, ∫⁻ x, ‖badBlock f (Q i) x‖ₑ) ≤ 2*∫⁻ x in ⋃ i,Q i, ‖f x‖ₑ := by
  have block_mass (i : ι) : (∫⁻ x, ‖badBlock f (Q i) x‖ₑ) ≤ 2*∫⁻ x in Q i, ‖f x‖ₑ := by
    obtain ⟨integrable_block, _, bound⟩ := bad_block_integral f hf (Q i) (hm i) (hfin i)
    have e_bound := ENNReal.ofReal_le_ofReal bound
    rw [ofReal_integral_norm_eq_lintegral_eNorm integrable_block, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ofReal_integral_norm_eq_lintegral_eNorm hf.integrableOn] at e_bound
    simpa using e_bound
  rw [lintegral_iUnion hm hd, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum block_mass

end AnalysisFormalization.Analysis.SignedFourierWindow
