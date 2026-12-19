module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformClassicalLeftGap
public import AnalysisFormalization.Analysis.TransportWard.Weyl.Amplitude.ScaledMixedJetConversion

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A03

open Function Set AnalysisFormalization.A02.FrequencySplit
open scoped ContDiff

/-- Physical joint derivatives of the amplitude on the bounded frequency ball.
The order 16 covers eight spatial and eight frequency derivatives of the diagonal. -/
def RadianAmplitudeLowFrequencyJetBudget (H : ℝ) (amp : E → E → E → ℂ) (M : ℝ) : Prop :=
  ∀ k : ℕ, k ≤ 16 → ∀ x y ξ : E, ‖ξ‖ ≤ H →
    ‖iteratedFDeriv ℝ k (fun p : E × E × E => amp p.1 p.2.1 p.2.2) (x,y,ξ)‖ ≤ M

/-- The order-zero weight on the bounded frequency ball costs at most
`(1 + max H 0)^8`. Pullback by the diagonal has operator norm at most one. -/
theorem exists_radian_diagonal_low_frequency_budget (H M : ℝ) :
    ∃ Blo : ℝ, 0 ≤ Blo ∧ ∀ amp : E → E → E → ℂ,
      ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2) →
      RadianAmplitudeLowFrequencyJetBudget H amp M →
      RadianFiniteSymbolBudgetOn {ξ | ‖ξ‖ ≤ H} (fun x ξ => amp x x ξ) Blo := by
  let W := 1 + max H 0
  have hW : 1 ≤ W := le_add_of_nonneg_right (le_max_right _ _)
  refine ⟨W^8 * max M 0, mul_nonneg (pow_nonneg (zero_le_one.trans hW) _) (le_max_right _ _), ?_⟩
  intro amp hAmp hM n hn m hm x ξ hξ
  let F : E × E × E → ℂ := fun p => amp p.1 p.2.1 p.2.2
  let a (x ξ : E) := amp x x ξ
  let D : E × E →L[ℝ] E × E × E :=
    (ContinuousLinearMap.fst ℝ E E).prod (ContinuousLinearMap.id ℝ (E × E))
  have hD : ‖D‖ ≤ 1 := by
    refine D.opNorm_le_bound zero_le_one ?_
    intro p
    rw [one_mul, show D p = (p.1, p) from rfl, norm_prod_le_iff]
    exact ⟨norm_fst_le p, le_rfl⟩
  have smooth : ContDiff ℝ ∞ (uncurry a) := hAmp.comp D.contDiff
  have jets := radian_mixed_jet_norm_le_joint a smooth m n x ξ
  have joint : ‖iteratedFDeriv ℝ (n+m) (uncurry a) (x,ξ)‖ ≤ M := by
    change ‖iteratedFDeriv ℝ (n+m) (F ∘ D) (x,ξ)‖ ≤ M
    rw [D.iteratedFDeriv_comp_right hAmp (x,ξ) (by exact_mod_cast (le_top : ((n+m : ℕ) : ℕ∞) ≤ ⊤))]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hD)).trans
      (hM (n+m) (by omega) x x ξ hξ)
  have freq : (1+‖ξ‖)^n ≤ W^8 :=
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (hξ.trans (le_max_left H 0)) 1) n).trans
      (pow_le_pow_right₀ hW hn)
  exact mul_le_mul freq ((jets.trans joint).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)

end AnalysisFormalization.A03
