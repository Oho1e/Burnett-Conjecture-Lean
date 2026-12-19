module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.LocalScalarSymbolFreezing

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

namespace AnalysisFormalization.A03

open Filter Function Metric Set AnalysisFormalization.A02.FrequencySplit
open scoped ContDiff Topology

/-- A fixed frequency neighborhood of the unit sphere for the mixed jets. -/
def principalSymbolAnnulus : Set E := {ξ | 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2}

theorem isOpen_principalSymbolAnnulus : IsOpen principalSymbolAnnulus := by
  change IsOpen ({ξ : E | (1 / 2 : ℝ) < ‖ξ‖} ∩ {ξ : E | ‖ξ‖ < (2 : ℝ)})
  have half : Continuous (fun _ : E => (1 / 2 : ℝ)) := continuous_const
  have two : Continuous (fun _ : E => (2 : ℝ)) := continuous_const
  exact (isOpen_lt half continuous_norm).inter (isOpen_lt continuous_norm two)

theorem sphere_subset_principalSymbolAnnulus :
    sphere (0 : E) 1 ⊆ principalSymbolAnnulus := by
  intro ξ hξ
  have hNorm : ‖ξ‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hξ
  change 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2
  rw [hNorm]
  norm_num

/-- A common numerical bound for the principal-symbol jets.
Mixed jets use ambient frequency orders through 16 and positive spatial
orders through 8 on the fixed annulus. Pure frequency jets are read on
the unit sphere. -/
def PrincipalSymbolJetBudget (a : E → E → ℝ) (Ma : ℝ) : Prop :=
  (∀ r : ℕ, r ≤ 16 → ∀ j : ℕ, 0 < j → j ≤ 8 → ∀ x ξ, ξ ∈ principalSymbolAnnulus →
    ‖iteratedFDeriv ℝ j (fun y => iteratedFDeriv ℝ r (a y) ξ) x‖ ≤ Ma) ∧
  ∀ r : ℕ, r ≤ 16 → ∀ x ξ, ξ ∈ sphere (0 : E) 1 → ‖iteratedFDeriv ℝ r (a x) ξ‖ ≤ Ma

theorem PrincipalSymbolJetBudget.spatialAngularJetBound {a : E → E → ℝ} {Ma : ℝ}
    (hMa : PrincipalSymbolJetBudget a Ma) (S : ℝ) {U : Set E}
    (hU : U ⊆ principalSymbolAnnulus) :
    SpatialAngularJetBound a univ U S 8 16 Ma := by
  intro c _ ξ hξ r hr j hj₀ hj x _
  exact hMa.1 r hr j hj₀ (by simpa only [max_eq_right (by decide : (1 : ℕ) ≤ 8)] using hj) x ξ
    (hU hξ)

/-- The regularized symbol gives all-order qualitative regularity and
finiteness on a neighborhood contained in the fixed annulus. -/
theorem local_principal_symbol_annulus_data
    (a β : E → E → ℝ) (K : Set E) (hK : IsCompact K)
    (hβ : ContDiff ℝ ∞ (uncurry β)) (hOff : ∀ x ∉ K, ∀ ξ, β x ξ = 0)
    (hMatch : ∀ x ξ, 1 < ‖ξ‖ → β x ξ = a x ξ)
    (hHom : ∀ x (t : ℝ), 0 < t → ∀ ξ, a x (t • ξ) = t * a x ξ) :
    ∃ U : Set E, IsOpen U ∧ sphere (0 : E) 1 ⊆ U ∧ U ⊆ principalSymbolAnnulus ∧
      (∀ x, ContDiffOn ℝ ∞ (a x) U) ∧
      (∀ ξ, ContDiff ℝ ∞ (fun x => a x ξ)) ∧
      (∀ r : ℕ, ∀ ξ ∈ U, ContDiff ℝ ∞ (fun x => iteratedFDeriv ℝ r (a x) ξ)) ∧
      ∀ H N : ℕ, ∃ D : ℝ, 0 ≤ D ∧
        ∀ r ≤ H, ∀ j ≤ N, ∀ x ξ, ξ ∈ U →
          ‖iteratedFDeriv ℝ j (fun y => iteratedFDeriv ℝ r (a y) ξ) x‖ ≤ D := by
  obtain ⟨V, hV, hSphere, hFreq, hBase, hMixed, hBudget⟩ :=
    AnalysisFormalization.V03.compact_homogeneous_symbol_mixed_jet_budget a β K hK hβ hOff hMatch
      (fun x t ht ξ => by simpa only [smul_eq_mul] using hHom x t ht ξ)
  refine ⟨V ∩ principalSymbolAnnulus, hV.inter isOpen_principalSymbolAnnulus,
    fun ξ hξ => ⟨hSphere hξ, sphere_subset_principalSymbolAnnulus hξ⟩,
    inter_subset_right, fun x => (hFreq x).mono inter_subset_left, hBase, ?_, ?_⟩
  · exact fun r ξ hξ => hMixed r ξ hξ.1
  · intro H N
    obtain ⟨D, hD, hJets⟩ := hBudget H N
    exact ⟨D, hD, fun r hr j hj x ξ hξ => hJets r hr j hj x ξ hξ.1⟩

/-- The actual mixed spatial/frequency derivative norm is preserved by the
real-to-complex embedding. -/
private theorem norm_complexified_principal_symbol_mixed_jet
    (a : E → E → ℝ) (r j : ℕ) (x ξ : E)
    (hFreq : ∀ y, ContDiffAt ℝ ∞ (a y) ξ)
    (hMixed : ContDiff ℝ ∞ (fun y => iteratedFDeriv ℝ r (a y) ξ)) :
    ‖iteratedFDeriv ℝ j (fun y => iteratedFDeriv ℝ r (fun q => (a y q : ℂ)) ξ) x‖ =
      ‖iteratedFDeriv ℝ j (fun y => iteratedFDeriv ℝ r (a y) ξ) x‖ := by
  have hEq : (fun y => iteratedFDeriv ℝ r (fun q => (a y q : ℂ)) ξ) =
      complexifyAmbientFrequencyJet r ∘ (fun y => iteratedFDeriv ℝ r (a y) ξ) := by
    funext y
    exact Complex.ofRealCLM.iteratedFDeriv_comp_left (hFreq y) (by exact_mod_cast le_top)
  rw [hEq]
  exact (complexifyAmbientFrequencyJet r).norm_iteratedFDeriv_comp_left hMixed.contDiffAt
    (by exact_mod_cast le_top)

/-- The two quantitative freezing interfaces read the prescribed common
budget. The original compactness argument supplies qualitative data. -/
theorem compact_local_principal_symbol_data_of_budget (a : E → E → ℝ) (Rb : ℝ)
    (hSmooth : ContDiffOn ℝ ∞ (uncurry a) {p : E × E | p.2 ≠ 0})
    (hSupport : ∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0)
    (hHom : ∀ t : ℝ, 0 < t → ∀ x ξ, a x (t • ξ) = t * a x ξ)
    (cut : SchwartzMap E ℂ)
    (hLow : ∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1)
    (hHigh : ∀ ξ, 1 < ‖ξ‖ → fixedRadianProfile cut ξ = 0)
    (Ma : ℝ) (hMa : PrincipalSymbolJetBudget a Ma) :
    let β := fun x => fixedInfraredSymbol cut 0 (a x)
    ContDiff ℝ ∞ (uncurry β) ∧
    CompactBaseFrequencyJets (fun x ξ => (a x ξ : ℂ)) {ξ | ξ ≠ 0} ∧
    CompactBaseOrderOneBudget a Ma ∧
    ∀ c, ContDiffOn ℝ ∞ (a c) {ξ | ξ ≠ 0} ∧
      ∀ n : ℕ, n ≤ 16 → ∀ ξ ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ n (a c) ξ‖ ≤ Ma := by
  intro β
  obtain ⟨hβ, ha, _, _⟩ := compact_local_principal_symbol_data a Rb hSmooth hSupport hHom cut hLow hHigh
  have hSmoothFreq (c : E) : ContDiffOn ℝ ∞ (a c) {ξ | ξ ≠ 0} := by
    have hRe : (⇑Complex.reCLM ∘ (fun ξ : E => (a c ξ : ℂ))) = a c := by
      funext ξ
      exact Complex.ofReal_re (a c ξ)
    rw [← hRe]
    exact Complex.reCLM.contDiff.comp_contDiffOn (ha.frequencySmooth c)
  refine ⟨hβ, ha, ?_, fun c => ⟨hSmoothFreq c, ?_⟩⟩
  · intro n hn ξ hξ x
    have hξ₀ : ξ ≠ 0 := by
      intro he
      subst ξ
      simp at hξ
    have hFreq (y : E) : ContDiffAt ℝ ∞ (a y) ξ :=
      (hSmoothFreq y).contDiffAt (isOpen_ne.mem_nhds hξ₀)
    have hMixed : ContDiff ℝ ∞ (fun y => iteratedFDeriv ℝ n (a y) ξ) := by
      have hC := ha.baseJetSmooth n ξ hξ₀
      let proj := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => E) ℂ ℝ
        Complex.reCLM
      have eq : proj ∘ (fun y => iteratedFDeriv ℝ n (fun q => (a y q : ℂ)) ξ) =
          fun y => iteratedFDeriv ℝ n (a y) ξ := by
        funext y
        have heq : Complex.reCLM ∘ (fun q => (a y q : ℂ)) = a y := by
          funext q
          exact Complex.ofReal_re _
        have hFreqC : ContDiffAt ℝ ∞ (fun q => (a y q : ℂ)) ξ :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp ξ (hFreq y)
        calc
          _ = iteratedFDeriv ℝ n (Complex.reCLM ∘ (fun q => (a y q : ℂ))) ξ :=
            (Complex.reCLM.iteratedFDeriv_comp_left hFreqC (by exact_mod_cast le_top)).symm
          _ = _ := by rw [heq]
      simpa only [eq] using proj.contDiff.comp hC
    have hr : n ≤ 16 := hn.trans (by decide)
    have hAnn := sphere_subset_principalSymbolAnnulus hξ
    have hValue : ‖iteratedFDeriv ℝ n (fun q => (a x q : ℂ)) ξ‖ ≤ Ma := by
      change ‖iteratedFDeriv ℝ n (Complex.ofRealLI ∘ a x) ξ‖ ≤ Ma
      rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hFreq x) (i := n) (by exact_mod_cast le_top)]
      exact hMa.2 n hr x ξ hξ
    exact ⟨hValue,
      (norm_complexified_principal_symbol_mixed_jet a n 8 x ξ hFreq hMixed).le.trans
        (hMa.1 n hr 8 (by decide) le_rfl x ξ hAnn)⟩
  · intro n hn ξ hξ
    exact hMa.2 n hn c ξ hξ

end AnalysisFormalization.A03
