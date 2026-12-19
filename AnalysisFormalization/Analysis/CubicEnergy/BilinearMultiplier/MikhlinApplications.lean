module

public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.MikhlinSchwartz
public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.MikhlinExtension

@[expose] public section

/-! # Bounded realizations of homogeneous multipliers on Lᵖ -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open AnalysisFormalization.Fourier AnalysisFormalization.RicciSymbol
open MeasureTheory
open scoped ENNReal ContDiff

/-- A bounded Lᵖ realization agreeing with the L² multiplier on the intersection and
with the radian integral on Schwartz functions. -/
def MikhlinRealization (m : E → ℝ) (p : ℝ) (hp : 1 < p) : Prop :=
  let P := ENNReal.ofReal p
  letI : Fact (1 ≤ P) := ⟨by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le⟩
  ∃ (M : BoundedSymbol E) (S : Lp ℂ P (volume : Measure E) →L[ℂ] Lp ℂ P volume) (C : ℝ),
    (∀ ξ, M ξ = (m ξ : ℂ)) ∧ (∀ f, ‖S f‖ ≤ C * ‖f‖) ∧
    (∀ (f : E → ℂ) (h₂ : MemLp f 2 volume) (hp' : MemLp f P volume),
      (S (hp'.toLp f) : E → ℂ) =ᵐ[volume] (fourierMultiplier M (h₂.toLp f) : E → ℂ)) ∧
    (∀ f : SchwartzMap E ℂ, (S (f.toLp P volume) : E → ℂ) =ᵐ[volume] radianAction m f)

theorem homogeneous_multiplier_all_Lp (m : E → ℝ) (hm : ContDiffOn ℝ ∞ m {ξ | ξ ≠ 0})
    (hh : ∀ t : ℝ, 0 < t → ∀ ξ, m (t • ξ) = m ξ) (p : ℝ) (hp : 1 < p) :
    MikhlinRealization m p hp := by
  let P := ENNReal.ofReal p
  let : Fact (1 ≤ P) := ⟨by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨M, symbol⟩ := mikhlin_bounded_symbol m hm hh
  obtain ⟨C, finite_C, bound⟩ := homogeneous_multiplier_intersection_bound m hm hh M symbol p hp
  obtain ⟨S, continuous_bound, agreement⟩ :=
    mikhlin_extend_from_intersection P ENNReal.ofReal_ne_top (fourierMultiplier M) C finite_C bound
  refine ⟨M, S, C.toReal, symbol, continuous_bound, agreement, fun f => ?_⟩
  exact (agreement f (f.memLp 2 volume) (f.memLp P volume)).trans (mikhlin_action_test m M symbol hh f)

/-- The real angular component and the real Riesz factor have bounded Lᵖ realizations. -/
theorem angularComponent_riesz_all_Lp (b : E → ℝ) (hb : ContDiffOn ℝ ∞ b {ξ | ξ ≠ 0})
    (hh : ∀ t : ℝ, 0 < t → ∀ ξ, b (t • ξ) = t * b ξ) (j : Index) (p : ℝ) (hp : 1 < p) :
    MikhlinRealization (angularComponent b j) p hp ∧ MikhlinRealization (mikhlinRiesz j) p hp :=
  ⟨homogeneous_multiplier_all_Lp _ (angularComponent_contDiffOn b hb j) (angularComponent_scale hh j) p hp,
   homogeneous_multiplier_all_Lp _ (mikhlinRiesz_regular j).1 (mikhlinRiesz_regular j).2 p hp⟩

end AnalysisFormalization.A02.FrequencySplit
