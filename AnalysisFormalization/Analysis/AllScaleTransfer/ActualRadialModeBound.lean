module

public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualRadialWindowSum
public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualRadialWindowFourier

@[expose] public section

/-! # Uniform finite sums of separated radial Fourier forms -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

namespace AnalysisFormalization.A05

open AnalysisFormalization.Analysis.ShiftedFourierWindow
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.Analysis.CapFourier (radianTrilinearForm)
open scoped ENNReal

/-- A uniform bound for every finite selection of the Fourier forms
of a separated radial mode, with its original third frequency. -/
theorem integer_radial_mode_trilinear_bound
    (a b d : SchwartzMap E ℂ) (ha : HasCompactSupport (a : E → ℂ))
    (hb : HasCompactSupport (b : E → ℂ)) (ca : ∀ ξ, a ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2)
    (cb : ∀ ξ, b ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (t u : ℝ), 0 < t → 0 < u → ∀ (q v : E) (n : ℕ) (j : Fin n ↪ ℤ)
      (sc : Fin n → ℝ), (∀ i, 0 < sc i) → ∀ (f g h : SchwartzMap E ℂ),
        ‖∑ i : Fin n, radianTrilinearForm
          (radianSeparatedWindowSymbol a b d ((2 : ℝ) ^ (-j i) * t) ((2 : ℝ) ^ (-j i) * u) (sc i) q v)
          f g h‖ₑ ≤
          C * ENNReal.ofReal (1 + ‖q‖) * ENNReal.ofReal (1 + ‖v‖) * triLpMass f g h 3 3 3 := by
  obtain ⟨C, finite_C, estimate⟩ := integer_radial_window_trilinear_bound a b d ha hb ca cb
  refine ⟨C, finite_C, ?_⟩
  intro t u ht hu q v n j sc hsc f g h
  have spatial_bound := (estimate t u ht hu q v n j sc hsc f g h).2
  dsimp only at spatial_bound
  have fourier_sum :
      (∑ i : Fin n, ∫ x, shiftedWindowOperator a f ((2 : ℝ) ^ (-j i) * t) q x *
        shiftedWindowOperator b g ((2 : ℝ) ^ (-j i) * u) v x *
        shiftedWindowOperator d h (sc i) 0 x) =
      ∑ i : Fin n, radianTrilinearForm
        (radianSeparatedWindowSymbol a b d ((2 : ℝ) ^ (-j i) * t) ((2 : ℝ) ^ (-j i) * u) (sc i) q v)
        f g h := by
    exact Finset.sum_congr rfl fun i _ => shiftedWindowProduct_radianTrilinear _ _ _ _ _ _ _ _ _ (hsc i) _ _
  exact fourier_sum ▸ spatial_bound

end AnalysisFormalization.A05
