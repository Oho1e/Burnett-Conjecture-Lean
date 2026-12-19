module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformAffineDiagonalBudget
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformAmplitudeRemainder

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A03

open Filter Metric Set AnalysisFormalization.A02.FrequencySplit
open scoped ContDiff Topology

/-- At each total order the qualitative directional estimates admit a common
numerical budget. The finite sum uses only indices with `n + j ≤ N`. -/
theorem exists_finite_directional_amplitude_budget
    (amp : E → E → E → ℂ) (directions : RadianOrdinaryDirectionalAmplitudeBounds amp) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ RadianFiniteDirectionalAmplitudeBudget amp N M := by
  classical
  choose C hC estimate using directions
  let I := (n : Fin (N+1)) × (Fin (N+1-n.val) × Finset (Fin n.val))
  let F (i : I) := C i.1.val i.2.1.val i.2.2
  have hF (i : I) : 0 ≤ F i := hC _ _ _
  refine ⟨∑ i : I, F i, Finset.sum_nonneg (fun i _ => hF i), ?_⟩
  intro n j hnj s p y
  let i : I := ⟨⟨n,by omega⟩,⟨j,by dsimp; omega⟩,s⟩
  have le : F i ≤ ∑ t : I, F t := Finset.single_le_sum (fun t _ => hF t) (Finset.mem_univ i)
  exact (estimate n j s p y).trans (mul_le_mul_of_nonneg_right le (radian_frequency_weight_pos _).le)

/-- The physical low-frequency joint budget is finite for every smooth amplitude
with the prescribed compact input and output supports. -/
theorem exists_amplitude_low_frequency_jet_budget
    (amp : E → E → E → ℂ) (Rx Ry H : ℝ) (h : CompactRadianTwoPointOrderOne amp Rx Ry) :
    ∃ M : ℝ, 0 ≤ M ∧ RadianAmplitudeLowFrequencyJetBudget H amp M := by
  let F : E × E × E → ℂ := fun p => amp p.1 p.2.1 p.2.2
  let S := closedBall (0 : E) Rx ×ˢ (closedBall (0 : E) Ry ×ˢ closedBall (0 : E) H)
  have compact : IsCompact S :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have bounded (k : Fin 17) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ S, ‖iteratedFDeriv ℝ k.val F p‖ ≤ B := by
    have cont : Continuous (iteratedFDeriv ℝ k.val F) :=
      h.jointSmooth.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (k.val : ℕ∞) ≤ ⊤))
    obtain ⟨B, hB⟩ := compact.exists_bound_of_continuousOn cont.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun p hp => (hB p hp).trans (le_max_left _ _)⟩
  choose B hB onSupport using bounded
  refine ⟨∑ k, B k, Finset.sum_nonneg (fun k _ => hB k), ?_⟩
  intro k hk x y ξ hξ
  let i : Fin 17 := ⟨k,by omega⟩
  let base : Set (E × E × E) := {p | p.1 ∈ closedBall (0 : E) Rx ∧ p.2.1 ∈ closedBall (0 : E) Ry}
  by_cases hxy : (x,y,ξ) ∈ base
  · have hξ' : ξ ∈ closedBall (0 : E) H := by simpa only [mem_closedBall, dist_zero_right] using hξ
    exact (onSupport i (x,y,ξ) ⟨hxy.1,hxy.2,hξ'⟩).trans
      (Finset.single_le_sum (fun t _ => hB t) (Finset.mem_univ i))
  · have closed : IsClosed base := (isClosed_closedBall.preimage continuous_fst).inter
        (isClosed_closedBall.preimage (continuous_fst.comp continuous_snd))
    have vanishes : F =ᶠ[𝓝 (x,y,ξ)] (fun _ : E × E × E => 0) := by
      filter_upwards [closed.isOpen_compl.mem_nhds hxy] with p hp
      by_cases hx : p.1 ∈ closedBall (0 : E) Rx
      · exact h.inputSupport _ _ _ (fun hy => hp ⟨hx,hy⟩)
      · exact h.outputSupport _ _ _ hx
    change ‖iteratedFDeriv ℝ k F (x,y,ξ)‖ ≤ _
    rw [(vanishes.iteratedFDeriv ℝ k).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact Finset.sum_nonneg (fun t _ => hB t)

end AnalysisFormalization.A03
