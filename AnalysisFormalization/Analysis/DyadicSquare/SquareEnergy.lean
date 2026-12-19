module

public import AnalysisFormalization.Analysis.DyadicSquare.SquareShell

@[expose] public section

/-! # A square estimate for dyadic annular multipliers -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.DyadicSquare

open MeasureTheory Finset AnalysisFormalization.Fourier
open scoped BigOperators

private theorem symbol_energy (a : BoundedSymbol Space) (v : ComplexL2 Space) :
    ‖symbolL2 a v‖^2 = ∫ ξ, ‖a ξ‖^2 * ‖v ξ‖^2 := by
  rw [l2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [symbolL2_ae a v] with ξ h
  rw [h, norm_mul, mul_pow]

private theorem integrable_energy (a : BoundedSymbol Space) (v : ComplexL2 Space) :
    Integrable (fun ξ => ‖a ξ‖^2 * ‖v ξ‖^2) := by
  have product := symbol_product_memLp a v
  simpa only [norm_mul, mul_pow] using
    (memLp_two_iff_integrable_sq_norm product.aestronglyMeasurable).mp product

/-- Finite overlap bounds the sum of annular multiplier energies uniformly in the number of bands. -/
theorem annular_square_L2 (m : BoundedSymbol Space)
    (hcut : ∀ ξ, m ξ ≠ 0 → 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 2) (t : ℝ) (ht : 0 < t) (I : Finset ℕ)
    (u : ComplexL2 Space) :
    (∑ k ∈ I, ‖fourierMultiplier (rescaleSymbol m ((2:ℝ)^k*t) (mul_pos (by positivity) ht)) u‖^2) ≤
      (2*m.bound^2)*‖u‖^2 := by
  let A (k : ℕ) := rescaleSymbol m ((2 : ℝ)^k * t) (mul_pos (by positivity) ht)
  let v := fourierL2Equiv u
  let energy (ξ : Space) := ‖v ξ‖^2
  have energy_integrable : Integrable energy :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have band_integrable (k : ℕ) : Integrable (fun ξ => ‖A k ξ‖^2 * energy ξ) :=
    integrable_energy (A k) v
  change (∑ k ∈ I, ‖fourierMultiplier (A k) u‖^2) ≤ _
  calc
    (∑ k ∈ I, ‖fourierMultiplier (A k) u‖^2) = ∑ k ∈ I, ∫ ξ, ‖A k ξ‖^2 * energy ξ := by
      apply sum_congr rfl
      intro k _
      rw [fourierMultiplier_apply, LinearIsometryEquiv.norm_map]
      exact symbol_energy (A k) v
    _ = ∫ ξ, (∑ k ∈ I, ‖A k ξ‖^2) * energy ξ := by
      rw [← integral_finsetSum I (fun k _ => band_integrable k)]
      simp only [Finset.sum_mul]
    _ ≤ ∫ ξ, (2 * m.bound^2) * energy ξ := by
      have left : Integrable (fun ξ => (∑ k ∈ I, ‖A k ξ‖^2) * energy ξ) := by
        simpa only [Finset.sum_mul] using integrable_finsetSum I (fun k _ => band_integrable k)
      apply integral_mono left (energy_integrable.const_mul _)
      intro ξ
      exact mul_le_mul_of_nonneg_right (two_annular_scales m hcut t ht ξ I) (sq_nonneg _)
    _ = (2 * m.bound^2) * ‖u‖^2 := by
      rw [integral_const_mul]
      change (2 * m.bound^2) * (∫ ξ, ‖v ξ‖^2) = _
      rw [← l2_norm_sq_integral, show ‖v‖ = ‖u‖ from fourierL2Equiv.norm_map u]

end AnalysisFormalization.Analysis.DyadicSquare
