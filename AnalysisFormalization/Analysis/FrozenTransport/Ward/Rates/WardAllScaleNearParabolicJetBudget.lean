module

public import AnalysisFormalization.Analysis.FrozenTransport.Ward.Rates.WardAllScaleNearParabolicSmooth
public import AnalysisFormalization.Analysis.AllScaleTransfer.FixedAnnularCutoff

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 6500000

noncomputable section

namespace AnalysisFormalization.C02

open Set AnalysisFormalization.Analysis.ProjectiveNullCaps
open AnalysisFormalization.A02.FrequencySplit (E Joint)
open AnalysisFormalization.A05.BoxFourier
open scoped ContDiff

private def wardParabolicTestDirection (p : WardParabolicTestPoint) : E :=
  p.2.1 (parabolicRemainder p.2.2.1 p.2.2.2)

private def wardParabolicTestSegment (p : WardParabolicTestPoint) (t : ℝ) : E :=
  p.2.2.2.1 • p.2.1 nullAxis + t • (p.2.2.1 • wardParabolicTestDirection p)

private theorem wardParabolicTestDirection_smooth : ContDiff ℝ ∞ wardParabolicTestDirection := by
  let F (p : WardParabolicTestPoint) := p.2.1
  let δ (p : WardParabolicTestPoint) := p.2.2.1
  let u (p : WardParabolicTestPoint) := p.2.2.2
  have hF : ContDiff ℝ ∞ F := contDiff_fst.comp contDiff_snd
  have hδ : ContDiff ℝ ∞ δ := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hu : ContDiff ℝ ∞ u := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hv : ContDiff ℝ ∞ (fun p : WardParabolicTestPoint => parabolicRemainder (δ p) (u p)) :=
    contDiff_const.prodMk ((hδ.mul hu.snd.fst).prodMk hu.snd.snd)
  exact hF.clm_apply hv

private theorem wardParabolicTestSegment_smooth :
    ContDiff ℝ ∞ (fun q : WardParabolicTestPoint × ℝ => wardParabolicTestSegment q.1 q.2) := by
  let F (p : WardParabolicTestPoint) := p.2.1
  let δ (p : WardParabolicTestPoint) := p.2.2.1
  let s (p : WardParabolicTestPoint) := p.2.2.2.1
  have hF : ContDiff ℝ ∞ F := contDiff_fst.comp contDiff_snd
  have hδ : ContDiff ℝ ∞ δ := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hs : ContDiff ℝ ∞ s := contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact ((hs.smul (hF.clm_apply contDiff_const)).comp contDiff_fst).add
    (contDiff_snd.smul ((hδ.smul wardParabolicTestDirection_smooth).comp contDiff_fst))

theorem wardParabolicTestDomain_open (ρ : ℝ) : IsOpen (wardParabolicTestDomain ρ) := by
  let T := Icc (0 : ℝ) 1
  let : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  let F (p : WardParabolicTestPoint × T) := ‖wardParabolicTestSegment p.1 p.2‖
  have hc : Continuous F :=
    (wardParabolicTestSegment_smooth.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).norm
  have hClosed : IsClosed (Prod.fst '' {p : WardParabolicTestPoint × T | F p ≤ ρ}) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_le hc continuous_const)
  have hEq : (wardParabolicTestDomain ρ)ᶜ =
      Prod.fst '' {p : WardParabolicTestPoint × T | F p ≤ ρ} := by
    ext p
    constructor
    · intro hp
      have hn : ¬∀ t ∈ Icc (0 : ℝ) 1, ρ < ‖wardParabolicTestSegment p t‖ := hp
      push Not at hn
      obtain ⟨t, ht, h⟩ := hn
      exact ⟨(p,⟨t,ht⟩), h, rfl⟩
    · rintro ⟨⟨p',t⟩, ht, rfl⟩ hp
      exact (not_lt_of_ge ht) (hp t t.2)
  rw [← hEq] at hClosed
  exact isClosed_compl_iff.mp hClosed

/-- The normalized test coefficient has a single joint derivative bound
on any compact separated family of physical near interpolation charts. -/
theorem exists_wardParabolicTest_jetBound (a : Joint → ℝ)
    (ha : ContDiffOn ℝ ∞ a {x : Joint | x.2 ≠ 0}) (ρ : ℝ) (hρ : 0 < ρ)
    (K : Set WardParabolicTestPoint) (hK : IsCompact K) (hSub : K ⊆ wardParabolicTestDomain ρ)
    (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n ≤ N, ∀ p ∈ K,
      ‖iteratedFDeriv ℝ n (wardJointParabolicTestRemainder a) p‖ ≤ D :=
  exists_compact_contDiffOn_jet_bound hK (wardParabolicTestDomain_open ρ)
    hSub (wardJointParabolicTestRemainder_contDiffOn a ha ρ hρ) N

end AnalysisFormalization.C02
