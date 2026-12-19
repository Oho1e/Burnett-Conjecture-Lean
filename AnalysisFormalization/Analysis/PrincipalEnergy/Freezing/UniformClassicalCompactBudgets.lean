module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformClassicalLeftGap

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3400000

noncomputable section

namespace AnalysisFormalization.A03

open Filter Function MeasureTheory Metric Set AnalysisFormalization.A02.FrequencySplit
open scoped ContDiff Topology

private theorem mixed_jet_zero_off_compact_base (r : E → E → ℂ) (R : ℝ)
    (support : ∀ x ξ, x ∉ closedBall (0 : E) R → r x ξ = 0)
    (n m : ℕ) (x ξ : E) (out : x ∉ closedBall (0 : E) R) :
    iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (r y) ξ) x = 0 := by
  have h : (fun y => iteratedFDeriv ℝ n (r y) ξ) =ᶠ[𝓝 x] (fun _ : E => 0) := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds out] with y hy
    have eq : r y = (fun _ : E => (0 : ℂ)) := funext fun ζ => support y ζ hy
    simp only [eq, iteratedFDeriv_fun_zero, Pi.zero_apply]
  calc
    _ = iteratedFDeriv ℝ m (fun _ : E => (0 :
      ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℂ)) x :=
      (h.iteratedFDeriv ℝ m).self_of_nhds
    _ = 0 := by simp only [iteratedFDeriv_fun_zero, Pi.zero_apply]

private theorem common_eight_jet_budget {Q : ℕ → ℕ → ℝ → Prop}
    (h : ∀ n m : Fin 9, ∃ C : ℝ, 0 ≤ C ∧ Q n.val m.val C)
    (mono : ∀ n m C D, C ≤ D → Q n m C → Q n m D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, n ≤ 8 → ∀ m : ℕ, m ≤ 8 → Q n m M := by
  choose B hB estimate using h
  let weights (i : Fin 9 × Fin 9) : ℝ := B i.1 i.2
  let M : ℝ := ∑ i, weights i
  have hNonneg (i : Fin 9 × Fin 9) : 0 ≤ weights i := hB i.1 i.2
  have hOne (i : Fin 9 × Fin 9) : weights i ≤ M :=
    Finset.single_le_sum (f := weights) (fun j _ => hNonneg j) (Finset.mem_univ i)
  refine ⟨M, Finset.sum_nonneg (fun i _ => hNonneg i), ?_⟩
  intro n hn m hm
  let i : Fin 9 := ⟨n, by omega⟩
  let j : Fin 9 := ⟨m, by omega⟩
  have hQ : Q n m (weights (i, j)) := estimate i j
  exact mono n m (weights (i, j)) M (hOne (i, j)) hQ

/-- The bounded-frequency numerical seminorm is finite for every smooth
symbol with fixed compact base support. -/
theorem exists_finite_symbol_budget_on_bounded_frequency (R H : ℝ) (b : E → E → ℂ)
    (smooth : ContDiff ℝ ∞ (uncurry b))
    (support : ∀ x ξ, x ∉ closedBall (0 : E) R → b x ξ = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ RadianFiniteSymbolBudgetOn {ξ | ‖ξ‖ ≤ H} b M := by
  apply common_eight_jet_budget (Q := fun n m C => ∀ x ξ : E, ‖ξ‖ ≤ H →
    (1+‖ξ‖)^n * ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (b y) ξ) x‖ ≤ C)
  · intro n m
    let g (p : E × E) := (1+‖p.2‖)^n.val *
      ‖iteratedFDeriv ℝ m.val (fun y => iteratedFDeriv ℝ n.val (b y) p.2) p.1‖
    have cont : Continuous g := ((continuous_const.add continuous_snd.norm).pow n.val).mul
      (smooth_mixed_symbol_jet b smooth n.val m.val).continuous.norm
    obtain ⟨U,hU⟩ := ((isCompact_closedBall (0 : E) R).prod (isCompact_closedBall (0 : E) H)).bddAbove_image
      cont.continuousOn
    refine ⟨max U 0, le_max_right _ _, ?_⟩
    intro x ξ hξ
    by_cases hx : x ∈ closedBall (0 : E) R
    · have hf : ξ ∈ closedBall (0 : E) H := by simpa only [mem_closedBall,dist_zero_right] using hξ
      exact (hU (mem_image_of_mem g (show (x,ξ) ∈ closedBall (0 : E) R ×ˢ closedBall (0 : E) H
        from ⟨hx,hf⟩))).trans (le_max_left _ _)
    · rw [mixed_jet_zero_off_compact_base b R support n.val m.val x ξ hx, norm_zero, mul_zero]
      exact le_max_right _ _
  · intro n m C D hCD h x ξ hξ
    exact (h x ξ hξ).trans hCD

/-- Only a bounded set of the tail's mixed seminorms is needed at the
numerical stage. The threshold can be any real number. -/
theorem RadianOrderZeroSymbolTail.exists_finite_budget {H : ℝ} {r : E → E → ℂ}
    (tail : RadianOrderZeroSymbolTail H r) :
    ∃ M : ℝ, 0 ≤ M ∧ RadianFiniteSymbolBudgetOn {ξ | H < ‖ξ‖} r M := by
  apply common_eight_jet_budget (Q := fun n m C => ∀ x ξ : E, H < ‖ξ‖ →
    (1+‖ξ‖)^n * ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (r y) ξ) x‖ ≤ C)
  · exact fun n m => tail n.val m.val
  · intro n m C D hCD h x ξ hξ
    exact (h x ξ hξ).trans hCD

/-- The joint kernel derivative is controlled on the same compact
product as the kernel itself. -/
theorem exists_compact_kernel_c1_budget (R : ℝ) (K : E → E → ℂ)
    (smooth : ContDiff ℝ 1 (uncurry K))
    (support : ∀ x y, x ∉ closedBall (0 : E) R ∨ y ∉ closedBall (0 : E) R → K x y = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ CompactKernelC1Budget K M := by
  let S := closedBall (0 : E) R ×ˢ closedBall (0 : E) R
  have c : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let g (p : E × E) := max ‖K p.1 p.2‖ ‖fderiv ℝ (uncurry K) p‖
  have cont : Continuous g := smooth.continuous.norm.max (smooth.continuous_fderiv (by norm_num)).norm
  obtain ⟨U,hU⟩ := c.bddAbove_image cont.continuousOn
  have supp : tsupport (uncurry K) ⊆ S := by
    refine closure_minimal ?_ c.isClosed
    intro p hp
    by_contra hn
    exact hp (support p.1 p.2 (not_and_or.mp hn))
  refine ⟨max U 0, le_max_right _ _, ?_⟩
  intro x y
  by_cases h : (x,y) ∈ S
  · have bound := (hU (mem_image_of_mem g h)).trans (le_max_left U 0)
    exact ⟨(le_max_left _ _).trans bound, (le_max_right _ _).trans bound⟩
  · rw [support x y (not_and_or.mp h), fderiv_of_notMem_tsupport ℝ (fun hp => h (supp hp)), norm_zero, norm_zero]
    exact ⟨le_max_right _ _, le_max_right _ _⟩

end AnalysisFormalization.A03
