module

public import AnalysisFormalization.Analysis.DyadicSquare.SquareEnergy
public import AnalysisFormalization.Analysis.Fourier.SharpProjection

@[expose] public section

/-! # Uniform L² bounds for finite signed sums of annular multipliers -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.DyadicSquare
open MeasureTheory Finset Set Filter AnalysisFormalization.Fourier
open scoped BigOperators

def SignedBandsAux.openShell : Set Space := {ξ | 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 2}

open SignedBandsAux

private theorem measurable_openShell : MeasurableSet openShell := by
  change MeasurableSet ({ξ : Space | 1/2 < ‖ξ‖} ∩ {ξ : Space | ‖ξ‖ < 2})
  exact (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isOpen_lt continuous_norm continuous_const).measurableSet

private def shellMask : BoundedSymbol Space := sharpSymbol openShell measurable_openShell

private theorem mask_support (ξ : Space) (h : shellMask ξ ≠ 0) : 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 2 := by
  by_contra hn
  exact h (sharpSymbol_apply_notMem measurable_openShell hn)

theorem SignedBandsAux.signed_symbol_bound (m : BoundedSymbol Space)
    (cut : ∀ ξ, m ξ ≠ 0 → ξ ∈ openShell) (t : ℝ) (ht : 0 < t)
    (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) (ξ : Space) (I : Finset ℕ) :
    ‖∑ k ∈ I, c k * m (((2:ℝ)^k*t) • ξ)‖ ≤ 2 * m.bound := by
  let z (k : ℕ) := ((2 : ℝ)^k * t) • ξ
  have term (k : ℕ) : ‖c k * m (z k)‖ ≤ ‖shellMask (z k)‖^2 * m.bound := by
    by_cases hk : z k ∈ openShell
    · have hm : shellMask (z k) = 1 := sharpSymbol_apply_mem measurable_openShell hk
      rw [hm, norm_one, one_pow, one_mul, norm_mul]
      exact (mul_le_mul (hc k) (m.norm_le (z k)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · have hm : m (z k) = 0 := by
        by_contra neZero
        exact hk (cut (z k) neZero)
      rw [hm, mul_zero, norm_zero]
      exact mul_nonneg (sq_nonneg _) m.bound_nonneg
  have overlap : ∑ k ∈ I, ‖shellMask (z k)‖^2 ≤ 2 := by
    simpa only [z, shellMask, sharpSymbol, one_pow, mul_one] using
      two_annular_scales shellMask mask_support t ht ξ I
  calc
    ‖∑ k ∈ I, c k * m (z k)‖ ≤ ∑ k ∈ I, ‖c k * m (z k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ I, ‖shellMask (z k)‖^2 * m.bound := sum_le_sum (fun k _ => term k)
    _ = (∑ k ∈ I, ‖shellMask (z k)‖^2) * m.bound := (sum_mul _ _ _).symm
    _ ≤ 2 * m.bound := mul_le_mul_of_nonneg_right overlap m.bound_nonneg

/-- A finite signed sum with coefficients in the closed complex unit disk. -/
def signedBandsSymbol (m : BoundedSymbol Space)
    (cut : ∀ ξ, m ξ ≠ 0 → 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 2) (t : ℝ) (ht : 0<t)
    (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) (I : Finset ℕ) : BoundedSymbol Space where
  toFun ξ := ∑ k ∈ I, c k * m (((2:ℝ)^k*t) • ξ)
  measurable := I.aestronglyMeasurable_fun_sum fun k _ => aestronglyMeasurable_const.mul
    (rescaleSymbol m ((2:ℝ)^k*t) (mul_pos (by positivity) ht)).measurable
  bound := 2*m.bound
  bound_nonneg := mul_nonneg (by norm_num) m.bound_nonneg
  norm_le ξ := signed_symbol_bound m cut t ht c hc ξ I

private theorem signed_spectral_sum (m : BoundedSymbol Space) (t : ℝ) (ht : 0 < t)
    (c : ℕ → ℂ) (I : Finset ℕ) (u : ComplexL2 Space) :
    (fun ξ => (∑ k ∈ I, c k • symbolL2 (rescaleSymbol m ((2:ℝ)^k*t) (mul_pos (by positivity) ht)) u) ξ) =ᵐ[volume]
      fun ξ => (∑ k ∈ I, c k * m (((2:ℝ)^k*t) • ξ)) * u ξ := by
  let B (k : ℕ) := rescaleSymbol m ((2:ℝ)^k*t) (mul_pos (by positivity) ht)
  have terms (k : ℕ) : ∀ᵐ ξ ∂(volume : Measure Space),
      (c k • symbolL2 (B k) u : ComplexL2 Space) ξ = (c k * m (((2:ℝ)^k*t) • ξ)) * u ξ := by
    filter_upwards [Lp.coeFn_smul (c k) (symbolL2 (B k) u), symbolL2_ae (B k) u] with ξ hs hm
    rw [hs, Pi.smul_apply, smul_eq_mul, hm, mul_assoc]
    rfl
  filter_upwards [Lp.coeFn_fun_finsetSum I (fun k => c k • symbolL2 (B k) u),
    (I.eventually_all).mpr (fun k _ => terms k)] with ξ hsum hterms
  change (∑ k ∈ I, c k • symbolL2 (B k) u) ξ = _
  rw [hsum, sum_mul]
  exact sum_congr rfl hterms

theorem signed_annular_sum_L2 (m : BoundedSymbol Space)
    (cut : ∀ ξ, m ξ ≠ 0 → 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 2) (t : ℝ) (ht : 0<t)
    (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) (I : Finset ℕ) (u : ComplexL2 Space) :
    ‖∑ k ∈ I, c k • fourierMultiplier (rescaleSymbol m ((2:ℝ)^k*t) (mul_pos (by positivity) ht)) u‖ ≤
      (2*m.bound) * ‖u‖ := by
  let B := signedBandsSymbol m cut t ht c hc I
  have sum_eq : (∑ k ∈ I, c k • fourierMultiplier (rescaleSymbol m ((2:ℝ)^k*t)
      (mul_pos (by positivity) ht)) u) = fourierMultiplier B u := by
    apply fourierL2Equiv.injective
    simp only [map_sum, map_smul, fourier_fourierMultiplier]
    apply Lp.ext
    exact (signed_spectral_sum m t ht c I (fourierL2Equiv u)).trans (symbolL2_ae B _).symm
  rw [sum_eq]
  exact fourierMultiplier_norm_le B u

end AnalysisFormalization.Analysis.SignedFourierWindow
