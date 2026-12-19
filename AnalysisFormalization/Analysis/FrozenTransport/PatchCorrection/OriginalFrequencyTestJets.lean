module

public import AnalysisFormalization.Analysis.FrozenTransport.PatchCorrection.UniformAngularJets

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3500000

noncomputable section

namespace AnalysisFormalization.V11

open Set Metric
open AnalysisFormalization.A02.FrequencySplit (E Joint)
open scoped ContDiff BigOperators

private theorem continuousOn_secondPartialJet {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X × Y → ℂ} {O : Set (X × Y)} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (n : ℕ) :
    ContinuousOn (fun p : X × Y => iteratedFDeriv ℝ n (fun y => f (p.1,y)) p.2) O := by
  let L := ContinuousLinearMap.inr ℝ X Y
  let R := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) (fun _ : Fin n => L)
  have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hfull : ContinuousOn (iteratedFDeriv ℝ n f) O :=
    (hf.continuousOn_iteratedFDerivWithin hn hO.uniqueDiffOn).congr
      (fun x hx => (iteratedFDerivWithin_of_isOpen n hO hx).symm)
  apply (R.continuous.comp_continuousOn hfull).congr
  intro p hp
  let off : X × Y := (p.1,0)
  let V := (fun q : X × Y => q + off) ⁻¹' O
  let g (q : X × Y) := f (q+off)
  have trans : ContDiff ℝ ∞ (fun q : X × Y => q + off) := contDiff_id.add contDiff_const
  have vOpen : IsOpen V := hO.preimage trans.continuous
  have hg : ContDiffOn ℝ ∞ g V := hf.comp trans.contDiffOn (fun _ h => h)
  have shift : L p.2 + off = p := by ext <;> simp [L,off]
  have hx : L p.2 ∈ V := by change L p.2 + off ∈ O; rwa [shift]
  have hslice : (fun y => f (p.1,y)) = g ∘ L := by funext y; simp [g,L,off]
  change iteratedFDeriv ℝ n (fun y => f (p.1,y)) p.2 = R (iteratedFDeriv ℝ n f p)
  rw [hslice]
  have v := L.iteratedFDerivWithin_comp_right hg vOpen.uniqueDiffOn (vOpen.preimage L.continuous).uniqueDiffOn hx hn
  rw [iteratedFDerivWithin_of_isOpen n (vOpen.preimage L.continuous) hx,
    iteratedFDerivWithin_of_isOpen n vOpen hx] at v
  change _ = (iteratedFDeriv ℝ n (fun q : X × Y => f (q+off)) (L p.2)).compContinuousLinearMap (fun _ => L) at v
  rw [iteratedFDeriv_comp_add_right,shift] at v
  exact v

/-- Joint smoothness of the original local test gives a single frequency-jet
bound on the unit sphere for every center in the compact receiving window. -/
theorem exists_uniform_originalFrequencyTest_jets
    (U K : Set E) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (a : Joint → ℝ) (ha : ContDiffOn ℝ ∞ a (U ×ˢ {ξ : E | ξ ≠ 0})) (N : ℕ) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ x ∈ K, ∀ n ≤ N, ∀ ξ ∈ sphere (0 : E) 1,
      ‖iteratedFDeriv ℝ n (fun v => a (x, v)) ξ‖ ≤ D₀ := by
  classical
  let O := U ×ˢ {ξ : E | ξ ≠ 0}
  let Q := K ×ˢ sphere (0 : E) 1
  let F (p : Joint) := (a p : ℂ)
  have hO : IsOpen O := hU.prod (isOpen_ne_fun continuous_id continuous_const)
  have hQ : IsCompact Q := hK.prod (isCompact_sphere _ _)
  have hSub : Q ⊆ O := by
    intro p hp
    have hNorm : ‖p.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hp.2
    refine ⟨hKU hp.1, ?_⟩
    intro hzero
    rw [hzero, norm_zero] at hNorm
    exact zero_ne_one hNorm
  have hF : ContDiffOn ℝ ∞ F O := Complex.ofRealCLM.contDiff.comp_contDiffOn ha
  have bound (n : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ K, ∀ ξ ∈ sphere (0 : E) 1,
      ‖iteratedFDeriv ℝ n (fun v => a (x, v)) ξ‖ ≤ D := by
    let jets (p : Joint) := ‖iteratedFDeriv ℝ n (fun v => F (p.1, v)) p.2‖
    have hJets : ContinuousOn jets Q := (continuousOn_secondPartialJet hO hF n).norm.mono hSub
    obtain ⟨D, hD⟩ := hQ.bddAbove_image hJets
    refine ⟨max D 0, le_max_right _ _, ?_⟩
    intro x hx ξ hξ
    have hmem : (x, ξ) ∈ Q := ⟨hx, hξ⟩
    have hSlice : ContDiff ℝ ∞ (fun v : E => (x, v)) := contDiff_const.prodMk contDiff_id
    have hLocal : ContDiffAt ℝ ∞ (fun v : E => a (x, v)) ξ :=
      (ha.contDiffAt (hO.mem_nhds (hSub hmem))).comp ξ hSlice.contDiffAt
    have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have eq : jets (x, ξ) = ‖iteratedFDeriv ℝ n (fun v => a (x, v)) ξ‖ :=
      Complex.ofRealLI.norm_iteratedFDeriv_comp_left hLocal hn
    rw [← eq]
    exact (hD (mem_image_of_mem jets hmem)).trans (le_max_left _ _)
  choose D hD hBound using bound
  refine ⟨∑ n ∈ Finset.range (N + 1), D n, Finset.sum_nonneg (fun n _ => hD n), ?_⟩
  intro x hx n hn ξ hξ
  exact (hBound n x hx ξ hξ).trans
    (Finset.single_le_sum (fun j _ => hD j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))

end AnalysisFormalization.V11
