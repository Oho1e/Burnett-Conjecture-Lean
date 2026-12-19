module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformAmplitudeRemainder
public import AnalysisFormalization.Analysis.TransportWard.Weyl.Amplitude.ScaledMixedJetConversion

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A03

open AnalysisFormalization.A02.FrequencySplit (E)
open scoped ContDiff BigOperators

private def baseParameterProjection : RadianParameter →L[ℝ] RadianParameter :=
  (ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.fst ℝ E E)

private def frequencyParameterProjection : RadianParameter →L[ℝ] RadianParameter :=
  (ContinuousLinearMap.inr ℝ E E).comp (ContinuousLinearMap.snd ℝ E E)

private def slotProjection {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    RadianParameter →L[ℝ] RadianParameter :=
  if i ∈ s then frequencyParameterProjection else baseParameterProjection

/-- On a fixed choice of pure directions each frequency slot contributes one scalar. -/
private theorem directional_jet_affine_scale (f : RadianParameter → ℂ) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (s : Finset (Fin n)) (p : RadianParameter) (w : ℝ) :
    radianDirectionalParameterJet (fun q => f (p + radianParameterScale w q)) n s 0 =
      w ^ s.card • radianDirectionalParameterJet f n s p := by
  let c (i : Fin n) : ℝ := if i ∈ s then w else 1
  have scale (i : Fin n) (v : RadianParameter) :
      radianParameterScale w (slotProjection s i v) = c i • slotProjection s i v := by
    by_cases hi : i ∈ s <;> apply Prod.ext <;>
      simp [slotProjection, c, hi, baseParameterProjection, frequencyParameterProjection]
  have count : (∏ i, c i) = w ^ s.card := by
    dsimp only [c]
    rw [Finset.prod_ite_mem]
    simp
  unfold radianDirectionalParameterJet
  rw [radian_parameter_jet_affine f hf n p w]
  ext v
  change iteratedFDeriv ℝ n f p (fun i => radianParameterScale w (slotProjection s i (v i))) =
    w ^ s.card • iteratedFDeriv ℝ n f p (fun i => slotProjection s i (v i))
  simp only [scale, ← count]
  exact (iteratedFDeriv ℝ n f p).map_smul_univ c (fun i => slotProjection s i (v i))

/-- Restrict the inner slots to the chosen output/frequency directions and the outer slots
to the input variable. Both restrictions are contractions for the product norm. -/
private theorem norm_directional_slice_le_joint (F : E × E × E → ℂ) (hF : ContDiff ℝ ∞ F)
    (n j : ℕ) (s : Finset (Fin n)) :
    ‖iteratedFDeriv ℝ j (fun z : E => radianDirectionalParameterJet
      (fun q : RadianParameter => F (q.1, z, q.2)) n s 0) 0‖ ≤
      ‖iteratedFDeriv ℝ (n + j) F 0‖ := by
  let I : RadianParameter →L[ℝ] E × E × E :=
    (ContinuousLinearMap.fst ℝ E E).prod ((0 : RadianParameter →L[ℝ] E).prod
      (ContinuousLinearMap.snd ℝ E E))
  let Y : E →L[ℝ] E × E × E :=
    (ContinuousLinearMap.inr ℝ E (E × E)).comp (ContinuousLinearMap.inl ℝ E E)
  let K (i : Fin n) := I.comp (slotProjection s i)
  let T := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) K
  let J := iteratedFDeriv ℝ n F
  have restrict : (fun z : E => radianDirectionalParameterJet
      (fun q : RadianParameter => F (q.1, z, q.2)) n s 0) = T ∘ (J ∘ Y) := by
    funext z
    have slice : (fun q : RadianParameter => F (q.1, z, q.2)) = fun q => F (Y z + I q) := by
      funext q
      simp [I, Y]
    rw [radianDirectionalParameterJet, slice, iteratedFDeriv_affine_actual F hF I (Y z) 0 n,
      map_zero, add_zero]
    rfl
  have hK (i : Fin n) : ‖K i‖ ≤ 1 := by
    apply (K i).opNorm_le_bound zero_le_one
    intro v
    by_cases hi : i ∈ s
    · simpa [K, I, slotProjection, hi, frequencyParameterProjection] using norm_snd_le v
    · simpa [K, I, slotProjection, hi, baseParameterProjection] using norm_fst_le v
  have hT : ‖T‖ ≤ 1 :=
    (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le ℂ K).trans
      (Finset.prod_le_one₀ (fun i _ => norm_nonneg (K i)) (fun i _ => hK i))
  have hY : ‖Y‖ ≤ 1 := Y.opNorm_le_bound zero_le_one (by intro v; simp [Y])
  have hj : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  have hJ : ContDiff ℝ ∞ J :=
    hF.iteratedFDeriv_right (by exact_mod_cast (show (⊤ : ℕ∞) + n ≤ ⊤ by simp))
  rw [restrict, T.iteratedFDeriv_comp_left (hJ.comp Y.contDiff).contDiffAt hj]
  calc
    _ ≤ ‖T‖ * ‖iteratedFDeriv ℝ j (J ∘ Y) 0‖ := T.norm_compContinuousMultilinearMap_le _
    _ ≤ ‖iteratedFDeriv ℝ j (J ∘ Y) 0‖ := mul_le_of_le_one_left (norm_nonneg _) hT
    _ ≤ ‖iteratedFDeriv ℝ j J 0‖ := by
      rw [Y.iteratedFDeriv_comp_right hJ 0 hj, map_zero]
      apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg Y) (fun _ _ => hY))
    _ = _ := norm_iteratedFDeriv_of_iteratedFDeriv F 0 j n

private theorem weighted_directional_jet_le_scaled (amp : E → E → E → ℂ)
    (hAmp : ContDiff ℝ ∞ (fun q : E × E × E => amp q.1 q.2.1 q.2.2))
    (n j : ℕ) (s : Finset (Fin n)) (p : RadianParameter) (y : E) :
    radianFrequencyWeight p.2 ^ s.card * ‖iteratedFDeriv ℝ j (fun z =>
      radianDirectionalParameterJet (radianTwoPointParameter amp z) n s p) y‖ ≤
      ‖iteratedFDeriv ℝ (n + j) (fun q : E × E × E =>
        amp (p.1 + q.1) (y + q.2.1) (p.2 + (1 + ‖p.2‖) • q.2.2)) 0‖ := by
  let w := radianFrequencyWeight p.2
  let F (q : E × E × E) := amp (p.1 + q.1) (y + q.2.1) (p.2 + w • q.2.2)
  have hF : ContDiff ℝ ∞ F := hAmp.comp <|
    (contDiff_const.add contDiff_fst).prodMk ((contDiff_const.add (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_const.add ((contDiff_snd.comp contDiff_snd).const_smul w)))
  have hParam : ContDiff ℝ ∞ (Function.uncurry (radianTwoPointParameter amp)) :=
    hAmp.comp ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
  let D (z : E) := radianDirectionalParameterJet (radianTwoPointParameter amp z) n s p
  have hD : ContDiff ℝ ∞ D := by
    let P := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) (slotProjection s)
    exact P.contDiff.comp ((smooth_right_slice_iterated_fderiv _ hParam n).comp
      (contDiff_id.prodMk contDiff_const))
  have slices : (fun z : E => radianDirectionalParameterJet
      (fun q : RadianParameter => F (q.1, z, q.2)) n s 0) = fun z => w ^ s.card • D (y + z) := by
    funext z
    exact directional_jet_affine_scale (radianTwoPointParameter amp (y + z))
      (hParam.comp (contDiff_const.prodMk contDiff_id)) n s p w
  have shifted : ContDiff ℝ ∞ (fun z => D (y + z)) := hD.comp (contDiff_const.add contDiff_id)
  have bound := norm_directional_slice_le_joint F hF n j s
  rw [slices, iteratedFDeriv_const_smul_apply' (shifted.contDiffAt.of_le
    (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))), iteratedFDeriv_comp_add_left,
    add_zero, norm_smul, Real.norm_of_nonneg (pow_nonneg (radian_frequency_weight_pos p.2).le _)] at bound
  exact bound

/-- The finite P2 directional budget reads the scaled joint jet only at total order
`n + j`, with the same numerical bound. -/
theorem radian_finite_directional_amplitude_budget_of_scaled (amp : E → E → E → ℂ)
    (hAmp : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2)) (N : ℕ) (M : ℝ)
    (budget : ∀ k : ℕ, k ≤ N → ∀ x y ξ : E, ‖iteratedFDeriv ℝ k (fun p : E × E × E =>
      amp (x + p.1) (y + p.2.1) (ξ + (1 + ‖ξ‖) • p.2.2)) 0‖ ≤ M * (1 + ‖ξ‖)) :
    RadianFiniteDirectionalAmplitudeBudget amp N M := by
  intro n j hnj s p y
  exact (weighted_directional_jet_le_scaled amp hAmp n j s p y).trans
    (budget (n + j) hnj p.1 y p.2)

/-- One numerical bound for each exact order suffices. Its value at zero frequency
also gives the nonnegativity required by the ordinary directional interface. -/
theorem radian_ordinary_directional_amplitude_bounds_of_scaled_jets (amp : E → E → E → ℂ)
    (hAmp : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (jets : ∀ k : ℕ, ∃ M : ℝ, ∀ x y ξ : E, ‖iteratedFDeriv ℝ k (fun p : E × E × E =>
      amp (x + p.1) (y + p.2.1) (ξ + (1 + ‖ξ‖) • p.2.2)) 0‖ ≤ M * (1 + ‖ξ‖)) :
    RadianOrdinaryDirectionalAmplitudeBounds amp := by
  intro n j s
  obtain ⟨M, bound⟩ := jets (n + j)
  have hM : 0 ≤ M := by
    simpa only [norm_zero, add_zero, mul_one] using (norm_nonneg _).trans (bound 0 0 0)
  exact ⟨M, hM, fun p y => (weighted_directional_jet_le_scaled amp hAmp n j s p y).trans
    (bound p.1 y p.2)⟩

/-- Apply the ordinary directional interface directly to numerical budgets through every
finite order. Each directional bound uses only the budget at its own total order. -/
theorem radian_ordinary_directional_amplitude_bounds_of_scaled (amp : E → E → E → ℂ)
    (hAmp : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (budgets : ∀ N : ℕ, ∃ M : ℝ, ∀ k : ℕ, k ≤ N → ∀ x y ξ : E,
      ‖iteratedFDeriv ℝ k (fun p : E × E × E =>
        amp (x + p.1) (y + p.2.1) (ξ + (1 + ‖ξ‖) • p.2.2)) 0‖ ≤ M * (1 + ‖ξ‖)) :
    RadianOrdinaryDirectionalAmplitudeBounds amp := by
  apply radian_ordinary_directional_amplitude_bounds_of_scaled_jets amp hAmp
  intro k
  obtain ⟨M, budget⟩ := budgets k
  exact ⟨M, budget k le_rfl⟩

end AnalysisFormalization.A03
