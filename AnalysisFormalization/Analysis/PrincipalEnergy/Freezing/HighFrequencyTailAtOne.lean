module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformAffineDiagonalBudget
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformClassicalPrincipalCutoff

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A03

open Filter Function Metric Set AnalysisFormalization.A02.FrequencySplit
open scoped ContDiff Topology NNReal

private theorem finite_symbol_budget_sub {s : Set E} {f g : E → E → ℂ} {U V : ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hg : ContDiff ℝ ∞ (uncurry g))
    (fb : RadianFiniteSymbolBudgetOn s f U) (gb : RadianFiniteSymbolBudgetOn s g V) :
    RadianFiniteSymbolBudgetOn s (fun x ξ => f x ξ - g x ξ) (U + V) := by
  have derivSub {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (d : ℕ) (f g : E → F) (x : E) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      iteratedFDeriv ℝ d (fun y => f y - g y) x =
        iteratedFDeriv ℝ d f x - iteratedFDeriv ℝ d g x := by
    change iteratedFDeriv ℝ d (f-g) x = _
    rw [sub_eq_add_neg f g, iteratedFDeriv_add_apply (g := -g) (i := d) (x := x)
      (hf.of_le (by exact_mod_cast (le_top : (d : ℕ∞) ≤ ⊤))).contDiffAt
      (hg.neg.of_le (by exact_mod_cast (le_top : (d : ℕ∞) ≤ ⊤))).contDiffAt,
      iteratedFDeriv_neg_apply, sub_eq_add_neg]
  intro n hn m hm x ξ hξ
  have jf := compact_base_frequency_jets_of_joint_smooth f hf
  have jg := compact_base_frequency_jets_of_joint_smooth g hg
  have diff : (fun y => iteratedFDeriv ℝ n (fun q => f y q - g y q) ξ) =
      fun y => iteratedFDeriv ℝ n (f y) ξ - iteratedFDeriv ℝ n (g y) ξ :=
    funext fun y => derivSub n (f y) (g y) ξ
      (contDiffOn_univ.mp (jf.frequencySmooth y)) (contDiffOn_univ.mp (jg.frequencySmooth y))
  rw [diff, derivSub m _ _ x (jf.baseJetSmooth n ξ (mem_univ _)) (jg.baseJetSmooth n ξ (mem_univ _))]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans
    (by rw [mul_add]; exact add_le_add (fb n hn m hm x ξ hξ) (gb n hn m hm x ξ hξ))

private def tailDiagonalMap : E × E →L[ℝ] E × E × E :=
  (ContinuousLinearMap.fst ℝ E E).prod (ContinuousLinearMap.id ℝ (E × E))

private theorem diagonal_joint_jet_le {amp : E → E → E → ℂ} {H L : ℝ}
    (hAmp : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (low : RadianAmplitudeLowFrequencyJetBudget H amp L) (j : ℕ) (hj : j ≤ 16)
    (x ξ : E) (hξ : ‖ξ‖ ≤ H) :
    ‖iteratedFDeriv ℝ j (fun p : E × E => amp p.1 p.1 p.2) (x, ξ)‖ ≤ L := by
  let F := fun p : E × E × E => amp p.1 p.2.1 p.2.2
  have hD : ‖tailDiagonalMap‖ ≤ 1 := by
    refine tailDiagonalMap.opNorm_le_bound zero_le_one fun p => ?_
    rw [one_mul, show tailDiagonalMap p = (p.1, p) from rfl, norm_prod_le_iff]
    exact ⟨norm_fst_le p, le_rfl⟩
  change ‖iteratedFDeriv ℝ j (F ∘ tailDiagonalMap) (x, ξ)‖ ≤ L
  rw [tailDiagonalMap.iteratedFDeriv_comp_right hAmp (x, ξ)
    (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hD)).trans
    (low j hj x x ξ hξ)

private theorem raw_joint_jet_le_on_annulus {Rb H : ℝ} {cut : SchwartzMap E ℂ}
    {a : E → E → ℝ} {P : ℝ≥0}
    (hHigh : ∀ ξ, 1 < ‖ξ‖ → fixedRadianProfile cut ξ = 0)
    (haSupport : ∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0)
    (raw : RawPrincipalLowFrequencyJetBudget Rb cut H a P)
    (j : ℕ) (hj : j ≤ 16) (x ξ : E) (hξ : 1 < ‖ξ‖) (hHξ : ‖ξ‖ ≤ H) :
    ‖iteratedFDeriv ℝ j (fun p : E × E => (a p.1 p.2 : ℂ)) (x, ξ)‖ ≤ P := by
  by_cases hx : x ∈ closedBall (0 : E) Rb
  · have hs : ξ ∈ tsupport (fun q : E => 1 - fixedRadianProfile cut q) := by
      apply subset_tsupport
      change 1 - fixedRadianProfile cut ξ ≠ 0
      simp [hHigh ξ hξ]
    exact raw j hj x ξ hx hs hHξ
  · have localZero : (fun p : E × E => (a p.1 p.2 : ℂ)) =ᶠ[𝓝 (x, ξ)] (fun _ => 0) := by
      filter_upwards [(continuous_fst.tendsto (x, ξ)).eventually
        (isClosed_closedBall.isOpen_compl.mem_nhds hx)] with p hp
      simp only [haSupport p.1 p.2 hp, Complex.ofReal_zero]
    rw [(localZero.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact P.2

private theorem finite_annulus_budget_of_joint_jets {H M : ℝ} (f : E → E → ℂ)
    (smooth : ContDiff ℝ ∞ (uncurry f))
    (joint : ∀ j : ℕ, j ≤ 16 → ∀ x ξ, 1 < ‖ξ‖ → ‖ξ‖ ≤ H →
      ‖iteratedFDeriv ℝ j (uncurry f) (x, ξ)‖ ≤ M) :
    RadianFiniteSymbolBudgetOn {ξ | 1 < ‖ξ‖ ∧ ‖ξ‖ ≤ H} f ((1 + max H 0)^8 * M) := by
  intro n hn m hm x ξ hξ
  have hW : 1 ≤ 1 + max H 0 := le_add_of_nonneg_right (le_max_right H 0)
  have weight : (1 + ‖ξ‖)^n ≤ (1 + max H 0)^8 :=
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (hξ.2.trans (le_max_left H 0)) 1) n).trans
      (pow_le_pow_right₀ hW hn)
  have jets := (radian_mixed_jet_norm_le_joint f smooth m n x ξ).trans
    (joint (n+m) (by omega) x ξ hξ.1 hξ.2)
  exact mul_le_mul weight jets (norm_nonneg _) (pow_nonneg (zero_le_one.trans hW) _)

/-- Normalize the diagonal remainder to frequencies above one. The original
tail budget applies above `H`; on the intervening annulus the diagonal and
principal joint jets cost `L + P` before multiplication by the order-zero weight. -/
theorem high_frequency_tail_at_one (W Rb H : ℝ) (cut : SchwartzMap E ℂ)
    (amp : E → E → E → ℂ) (a : E → E → ℝ) (Mtail L P : ℝ≥0)
    (hH : 1 ≤ H)
    (hLow : ∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1)
    (hHigh : ∀ ξ, 1 < ‖ξ‖ → fixedRadianProfile cut ξ = 0)
    (hAmp : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (hbSupport : ∀ x ξ, x ∉ closedBall (0 : E) W → amp x x ξ = 0)
    (haSmooth : ContDiffOn ℝ ∞ (fun p : E × E => (a p.1 p.2 : ℂ)) radianPuncturedSymbolDomain)
    (haSupport : ∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0)
    (tail : RadianOrderZeroSymbolTail H (fun x ξ => amp x x ξ - (a x ξ : ℂ)))
    (tailBudget : RadianFiniteSymbolBudgetOn {ξ | H < ‖ξ‖} (fun x ξ => amp x x ξ - (a x ξ : ℂ)) Mtail)
    (lowBudget : RadianAmplitudeLowFrequencyJetBudget H amp L)
    (rawBudget : RawPrincipalLowFrequencyJetBudget Rb cut H a P) :
    RadianOrderZeroSymbolTail 1 (fun x ξ => amp x x ξ - (a x ξ : ℂ)) ∧
    RadianFiniteSymbolBudgetOn {ξ | 1 < ‖ξ‖} (fun x ξ => amp x x ξ - (a x ξ : ℂ))
      (max (Mtail : ℝ) ((1 + max H 0)^8 * ((L : ℝ) + P))) ∧
    RawPrincipalLowFrequencyJetBudget Rb cut 1 a P := by
  let b (x ξ : E) : ℂ := amp x x ξ
  let g (x ξ : E) : ℂ := fixedInfraredSymbol cut 0 (a x) ξ
  have bs : ContDiff ℝ ∞ (uncurry b) := hAmp.comp tailDiagonalMap.contDiff
  have gs : ContDiff ℝ ∞ (uncurry g) := compact_principal_fixed_infrared_joint_smooth cut a haSmooth hLow
  have highOpen : IsOpen {q : E | 1 < ‖q‖} := isOpen_lt continuous_const continuous_norm
  have agree (y q : E) (hq : 1 < ‖q‖) : g y q = (a y q : ℂ) :=
    congrArg (fun t : ℝ => (t : ℂ)) (fixedInfraredSymbol_outside cut 0 (a y) q (hHigh q hq)
      (by simp [fixedRadianProfile]))
  have jets_eq (n : ℕ) (ξ : E) (hξ : 1 < ‖ξ‖) :
      (fun y => iteratedFDeriv ℝ n (fun q => b y q - (a y q : ℂ)) ξ) =
      fun y => iteratedFDeriv ℝ n (fun q => b y q - g y q) ξ := by
    funext y
    have eq : (fun q => b y q - (a y q : ℂ)) =ᶠ[𝓝 ξ] (fun q => b y q - g y q) := by
      filter_upwards [highOpen.mem_nhds hξ] with q hq
      rw [agree y q hq]
    exact (eq.iteratedFDeriv ℝ n).self_of_nhds
  refine ⟨?_, ?_, fun j hj x ξ hx hs hξ => rawBudget j hj x ξ hx hs (hξ.trans hH)⟩
  · have semis := classical_full_left_symbol_remainder_order_zero b a (max W Rb) H bs haSmooth
      (fun x ξ hx => hbSupport x ξ fun h => hx (closedBall_subset_closedBall (le_max_left W Rb) h))
      (fun x ξ hx => haSupport x ξ fun h => hx (closedBall_subset_closedBall (le_max_right W Rb) h))
      tail cut hLow (fun ξ hξ => hHigh ξ (hH.trans_lt hξ))
    intro n m
    obtain ⟨C, hC, bound⟩ := semis.estimate n m
    refine ⟨C, hC, fun x ξ hξ => ?_⟩
    rw [jets_eq n ξ hξ]
    exact bound x ξ
  · have bBound := finite_annulus_budget_of_joint_jets b bs
      (fun j hj x ξ _ hξ => diagonal_joint_jet_le hAmp lowBudget j hj x ξ hξ)
    have gBound := finite_annulus_budget_of_joint_jets g gs (M := (P : ℝ)) (H := H) (by
      intro j hj x ξ above below
      have eq : uncurry g =ᶠ[𝓝 (x, ξ)] (fun p : E × E => (a p.1 p.2 : ℂ)) := by
        filter_upwards [(continuous_snd.tendsto (x, ξ)).eventually (highOpen.mem_nhds above)] with p hp
        exact agree p.1 p.2 hp
      rw [(eq.iteratedFDeriv ℝ j).self_of_nhds]
      exact raw_joint_jet_le_on_annulus hHigh haSupport rawBudget j hj x ξ above below)
    have annulus := finite_symbol_budget_sub bs gs bBound gBound
    rw [← mul_add] at annulus
    intro n hn m hm x ξ above
    by_cases high : H < ‖ξ‖
    · exact (tailBudget n hn m hm x ξ high).trans (le_max_left _ _)
    · rw [jets_eq n ξ above]
      exact (annulus n hn m hm x ξ ⟨above, le_of_not_gt high⟩).trans (le_max_right _ _)

end AnalysisFormalization.A03
