module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformClassicalCompactBudgets
public import AnalysisFormalization.Analysis.TransportWard.Weyl.Amplitude.ScaledMixedJetConversion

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

/-- The ordinary joint derivatives of the original principal symbol on
the bounded frequencies where the regularized principal can be nonzero. -/
def RawPrincipalLowFrequencyJetBudget (R : ℝ) (cut : SchwartzMap E ℂ)
    (H : ℝ) (a : E → E → ℝ) (M : ℝ) : Prop :=
  ∀ j : ℕ, j ≤ 16 → ∀ x ξ : E, x ∈ closedBall (0 : E) R →
    ξ ∈ tsupport (fun q : E => 1 - fixedRadianProfile cut q) → ‖ξ‖ ≤ H →
    ‖iteratedFDeriv ℝ j (fun p : E × E => (a p.1 p.2 : ℂ)) (x,ξ)‖ ≤ M

private theorem zero_off_regularization_support (cut : SchwartzMap E ℂ)
    (plateau : ∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1) :
    (0 : E) ∉ tsupport (fun q : E => 1 - fixedRadianProfile cut q) :=
  notMem_tsupport_iff_eventuallyEq.mpr (plateau.mono fun _ hq => sub_eq_zero.mpr hq.symm)

/-- Smoothness on nonzero frequencies gives finiteness of this finite
list of seminorms of the original symbol. -/
theorem exists_raw_principal_low_frequency_jet_budget (R H : ℝ) (cut : SchwartzMap E ℂ)
    (plateau : ∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1) (a : E → E → ℝ)
    (smooth : ContDiffOn ℝ ∞ (fun p : E × E => (a p.1 p.2 : ℂ)) radianPuncturedSymbolDomain) :
    ∃ M : ℝ, 0 ≤ M ∧ RawPrincipalLowFrequencyJetBudget R cut H a M := by
  let S := tsupport (fun q : E => 1 - fixedRadianProfile cut q)
  let K := closedBall (0 : E) R ×ˢ (closedBall (0 : E) H ∩ S)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).inter_right (isClosed_tsupport _))
  have openDomain : IsOpen radianPuncturedSymbolDomain := isOpen_univ.prod isClosed_singleton.isOpen_compl
  have sub : K ⊆ radianPuncturedSymbolDomain := by
    intro p hp
    exact ⟨mem_univ _, fun eq => zero_off_regularization_support cut plateau (eq ▸ hp.2.2)⟩
  let F (p : E × E) : ℂ := a p.1 p.2
  have per (j : Fin 17) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ p ∈ K, ‖iteratedFDeriv ℝ j.val F p‖ ≤ B := by
    have c := (smooth.continuousOn_iteratedFDerivWithin (m := j.val)
      (by exact_mod_cast (le_top : (j.val : ℕ∞) ≤ ⊤)) openDomain.uniqueDiffOn).norm.mono sub
    obtain ⟨B,hB⟩ := hK.bddAbove_image c
    refine ⟨max B 0, le_max_right _ _, ?_⟩
    intro p hp
    have h := (hB (mem_image_of_mem _ hp)).trans (le_max_left B 0)
    simpa only [iteratedFDerivWithin_of_isOpen _ openDomain (sub hp)] using h
  choose U hU0 hU using per
  refine ⟨∑ j, U j, Finset.sum_nonneg (fun j _ => hU0 j), ?_⟩
  intro j hj x ξ hx hS hξ
  let i : Fin 17 := ⟨j, by omega⟩
  have hp : (x,ξ) ∈ K := ⟨hx, by simpa only [mem_closedBall,dist_zero_right] using hξ, hS⟩
  exact (hU i _ hp).trans (Finset.single_le_sum (fun j _ => hU0 j) (Finset.mem_univ i))

/-- At fixed threshold, ordinary principal jets through total order 16
control the bounded-frequency mixed jets of the infrared-regularized symbol. -/
theorem exists_regularized_principal_low_budget_of_raw_jets (R H : ℝ) (cut : SchwartzMap E ℂ)
    (plateau : ∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : E → E → ℝ,
      ContDiffOn ℝ ∞ (fun p : E × E => (a p.1 p.2 : ℂ)) radianPuncturedSymbolDomain →
      (∀ x ξ, x ∉ closedBall (0 : E) R → a x ξ = 0) →
      RawPrincipalLowFrequencyJetBudget R cut H a M →
      RadianFiniteSymbolBudgetOn {ξ | ‖ξ‖ ≤ H}
        (fun x ξ => (fixedInfraredSymbol cut 0 (a x) ξ : ℂ)) B := by
  let W := 1 + max H 0
  have hW : 1 ≤ W := le_add_of_nonneg_right (le_max_right _ _)
  let χ (p : E × E) : ℂ := ((1-fixedRadianProfile cut p.2 : ℝ) : ℂ)
  have cscale : ContDiff ℝ ∞ (fun ξ : E => tau⁻¹ • ξ) :=
    contDiff_id.const_smul tau⁻¹
  have c : ContDiff ℝ ∞ (fixedRadianProfile cut) :=
    Complex.reCLM.contDiff.comp ((cut.smooth _).comp cscale)
  have χsmooth : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (c.comp contDiff_snd))
  let K := closedBall (0 : E) R ×ˢ closedBall (0 : E) H
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have per (k : ℕ) : ∃ U : ℝ, 0 ≤ U ∧ ∀ p ∈ K, ‖iteratedFDeriv ℝ k χ p‖ ≤ U := by
    have hc := (χsmooth.continuous_iteratedFDeriv (m := k) (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).norm
    obtain ⟨U,hU⟩ := hK.bddAbove_image hc.continuousOn
    exact ⟨max U 0, le_max_right _ _, fun p hp => (hU (mem_image_of_mem _ hp)).trans (le_max_left _ _)⟩
  choose U hU0 hU using per
  let B (d : ℕ) := ∑ i ∈ Finset.range (d+1), (d.choose i : ℝ)*U i*M
  have Bpos (d : ℕ) : 0 ≤ B d := Finset.sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hU0 _)) hM)
  let total := ∑ d ∈ Finset.range 17, B d
  have totalPos : 0 ≤ total := Finset.sum_nonneg (fun i _ => Bpos i)
  refine ⟨W^8 * total, mul_nonneg (pow_nonneg (zero_le_one.trans hW) _) totalPos, ?_⟩
  intro a smooth support raw n hn m hm x ξ hξ
  change ‖ξ‖ ≤ H at hξ
  let b (y q : E) : ℂ := fixedInfraredSymbol cut 0 (a y) q
  have bsm : ContDiff ℝ ∞ (uncurry b) := compact_principal_fixed_infrared_joint_smooth cut a smooth plateau
  have z (q : E) : fixedRadianProfile (0 : SchwartzMap E ℂ) q = 0 := by simp [fixedRadianProfile]
  have bSupport (y q : E) (hy : y ∉ closedBall (0 : E) R) : b y q = 0 := by
    simp [b, fixedInfraredSymbol, support y q hy, z]
  change (1+‖ξ‖)^n * ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (b y) ξ) x‖ ≤ _
  by_cases hx : x ∈ closedBall (0 : E) R
  · let A (p : E × E) : ℂ := a p.1 p.2
    have bEq : uncurry b = fun p : E × E => χ p * A p := by
      funext p
      simp only [uncurry, b, χ, A, fixedInfraredSymbol, z, add_zero, Complex.ofReal_mul]
    have hp : (x,ξ) ∈ K := ⟨hx, by simpa only [mem_closedBall,dist_zero_right] using hξ⟩
    let d := n+m
    have hd : d ≤ 16 := by dsimp only [d]; omega
    have der : ‖iteratedFDeriv ℝ d (uncurry b) (x,ξ)‖ ≤ B d := by
      by_cases hs : ξ ∈ tsupport (fun q : E => 1 - fixedRadianProfile cut q)
      · have nz : ξ ≠ 0 := fun eq => zero_off_regularization_support cut plateau (eq ▸ hs)
        have domain : IsOpen radianPuncturedSymbolDomain := isOpen_univ.prod isClosed_singleton.isOpen_compl
        have loc : (x,ξ) ∈ radianPuncturedSymbolDomain := ⟨mem_univ _,nz⟩
        have bound := norm_iteratedFDerivWithin_mul_le χsmooth.contDiffOn smooth domain.uniqueDiffOn loc
          (by exact_mod_cast (le_top : (d : ℕ∞) ≤ ⊤))
        simp only [iteratedFDerivWithin_of_isOpen _ domain loc] at bound
        rw [bEq]
        refine bound.trans (Finset.sum_le_sum (fun i _ => ?_))
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hU i _ hp) (Nat.cast_nonneg _))
          (raw (d-i) (by omega) x ξ hx hs hξ) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (hU0 _))
      · have freq := notMem_tsupport_iff_eventuallyEq.mp hs
        have localZero : uncurry b =ᶠ[𝓝 (x,ξ)] (fun _ => (0 : ℂ)) := by
          rw [bEq]
          filter_upwards [(continuous_snd.tendsto (x,ξ)).eventually freq] with q hq
          change (((1-fixedRadianProfile cut q.2 : ℝ) : ℂ) * A q) = 0
          rw [show 1 - fixedRadianProfile cut q.2 = 0 from hq, Complex.ofReal_zero,zero_mul]
        rw [(localZero.iteratedFDeriv ℝ d).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
        exact Bpos d
    have freqBase : 1 + ‖ξ‖ ≤ W := add_le_add_right (hξ.trans (le_max_left H 0)) 1
    have freq : (1 + ‖ξ‖) ^ n ≤ W ^ 8 :=
      (pow_le_pow_left₀ (by positivity) freqBase n).trans (pow_le_pow_right₀ hW hn)
    have val := (radian_mixed_jet_norm_le_joint b bsm m n x ξ).trans der
    exact mul_le_mul freq (val.trans (Finset.single_le_sum (fun j _ => Bpos j)
      (show d ∈ Finset.range 17 from Finset.mem_range.mpr (by omega)))) (norm_nonneg _) (by positivity)
  · rw [mixed_jet_zero_off_compact_base b R bSupport n m x ξ hx, norm_zero, mul_zero]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hW) _) totalPos

end AnalysisFormalization.A03
