module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformAffineDiagonalBudget
public import AnalysisFormalization.Analysis.TransportWard.Weyl.Amplitude.ScaledMixedJetConversion

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A03

open AnalysisFormalization.A02.FrequencySplit
open scoped ContDiff

private theorem norm_iteratedFDeriv_affine_contraction {X Y V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Y → V) (h : ContDiff ℝ ∞ f)
    (L : X →L[ℝ] Y) (hL : ‖L‖ ≤ 1) (a : Y) (x : X) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f (a+L y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (a+L x)‖ := by
  rw [iteratedFDeriv_affine_actual f h L a x n]
  have t := (iteratedFDeriv ℝ n f (a+L x)).norm_compContinuousLinearMap_le (fun _ : Fin n => L)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at t
  exact t.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL))

/-- The frequency weight is held fixed while differentiating in the three increments. -/
def scaledAmplitude (amp : E → E → E → ℂ) (x y ξ : E) (p : E × E × E) : ℂ :=
  amp (x + p.1) (y + p.2.1) (ξ + (1 + ‖ξ‖) • p.2.2)

/-- A common order-one bound for the scaled joint jets through order `N`. -/
def ScaledAmplitudeBudget (amp : E → E → E → ℂ) (N : ℕ) (M : ℝ) : Prop :=
  ∀ k : ℕ, k ≤ N → ∀ x y ξ : E,
    ‖iteratedFDeriv ℝ k (scaledAmplitude amp x y ξ) 0‖ ≤ M * (1 + ‖ξ‖)

/-- The linear part of the change of variables in the scaled amplitude. -/
def amplitudeFrequencyScale (s : ℝ) : (E × E × E) →L[ℝ] (E × E × E) :=
  (ContinuousLinearMap.id ℝ E).prodMap (radianParameterScale s)

@[simp] theorem amplitudeFrequencyScale_apply (s : ℝ) (p : E × E × E) :
    amplitudeFrequencyScale s p = (p.1, p.2.1, s • p.2.2) := rfl

variable {amp : E → E → E → ℂ} {N : ℕ} {M : ℝ}

theorem scaledAmplitude_contDiff
    (hSmooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2)) (x y ξ : E) :
    ContDiff ℝ ∞ (scaledAmplitude amp x y ξ) :=
  hSmooth.comp ((contDiff_const (c := (x, y, ξ))).add (amplitudeFrequencyScale (1 + ‖ξ‖)).contDiff)

/-- Every slot of the physical joint derivative is dilated at the same frozen frequency.
The dilation is invertible, so this identity also holds for the totalized derivatives. -/
theorem scaledAmplitude_iteratedFDeriv (amp : E → E → E → ℂ) (k : ℕ) (x y ξ : E) :
    iteratedFDeriv ℝ k (scaledAmplitude amp x y ξ) 0 =
      (iteratedFDeriv ℝ k (fun p : E × E × E => amp p.1 p.2.1 p.2.2) (x, y, ξ)).compContinuousLinearMap
        (fun _ => amplitudeFrequencyScale (1 + ‖ξ‖)) := by
  let s := 1 + ‖ξ‖
  have hs : s ≠ 0 := (radian_frequency_weight_pos ξ).ne'
  let e := ContinuousLinearEquiv.equivOfInverse
    (amplitudeFrequencyScale s) (amplitudeFrequencyScale s⁻¹)
    (fun p => by simp [smul_smul, hs]) (fun p => by simp [smul_smul, hs])
  let F (p : E × E × E) := amp p.1 p.2.1 p.2.2
  let b : E × E × E := (x, y, ξ)
  let f (p : E × E × E) := F (b + p)
  have chain := e.iteratedFDerivWithin_comp_right f (s := Set.univ) uniqueDiffOn_univ
    (x := 0) (Set.mem_univ _) k
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ, map_zero] at chain
  change iteratedFDeriv ℝ k (f ∘ e) 0 =
    (iteratedFDeriv ℝ k F b).compContinuousLinearMap (fun _ => (e : _ →L[ℝ] _))
  simpa only [f, iteratedFDeriv_comp_add_left, add_zero] using chain

theorem ScaledAmplitudeBudget.nonneg (h : ScaledAmplitudeBudget amp N M) : 0 ≤ M := by
  simpa only [norm_zero, add_zero, mul_one] using
    (norm_nonneg _).trans (h 0 (Nat.zero_le _) 0 0 0)

/-- A single spatial multiplier costs the binomial sum of its unweighted Schwartz seminorms. -/
def windowJetFactor (ψ : SchwartzMap E ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i ψ

theorem windowJetFactor_nonneg (ψ : SchwartzMap E ℝ) (k : ℕ) :
    0 ≤ windowJetFactor ψ k :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)

theorem windowJetFactor_mono (ψ : SchwartzMap E ℝ) : Monotone (windowJetFactor ψ) := by
  intro k n h
  calc
    windowJetFactor ψ k ≤
        ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i ψ :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.choose_le_choose i h) (apply_nonneg _ _)
    _ ≤ windowJetFactor ψ n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
        fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)

private theorem mul_spatial_window_jet_le (ψ : SchwartzMap E ℝ) (z : E)
    (L : (E × E × E) →L[ℝ] E) (hL : ‖L‖ ≤ 1) {g : E × E × E → ℂ}
    (hg : ContDiff ℝ ∞ g) {k : ℕ} {T : ℝ}
    (jets : ∀ j ≤ k, ‖iteratedFDeriv ℝ j g 0‖ ≤ T) :
    ‖iteratedFDeriv ℝ k (fun p => (ψ (z + L p) : ℂ) * g p) 0‖ ≤ windowJetFactor ψ k * T := by
  let w : E → ℂ := fun u => ψ u
  have hw : ContDiff ℝ ∞ w := Complex.ofRealCLM.contDiff.comp ψ.smooth'
  have hAffine : ContDiff ℝ ∞ (fun p => w (z + L p)) := hw.comp (contDiff_const.add L.contDiff)
  have window (j : ℕ) :
      ‖iteratedFDeriv ℝ j (fun p => w (z + L p)) 0‖ ≤ SchwartzMap.seminorm ℝ 0 j ψ := by
    calc
      _ ≤ ‖iteratedFDeriv ℝ j w z‖ := by
        simpa only [map_zero, add_zero] using norm_iteratedFDeriv_affine_contraction w hw L hL z 0 j
      _ = ‖iteratedFDeriv ℝ j (ψ : E → ℝ) z‖ :=
        Complex.ofRealLI.norm_iteratedFDeriv_comp_left ψ.smooth'.contDiffAt (by exact_mod_cast le_top)
      _ ≤ _ := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ ψ j z
  apply (norm_iteratedFDeriv_mul_le hAffine hg 0 (n := k) (by exact_mod_cast le_top)).trans
  rw [windowJetFactor, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul
    (mul_le_mul_of_nonneg_left (window i) (Nat.cast_nonneg _))
    (jets (k - i) (Nat.sub_le _ _)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))

/-- At order `k` the double window uses only jets through `k` at this same center. -/
theorem scaledAmplitude_window_jet_le (ψ : SchwartzMap E ℝ)
    (hSmooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (k : ℕ) (x y ξ : E) {T : ℝ}
    (jets : ∀ j ≤ k, ‖iteratedFDeriv ℝ j (scaledAmplitude amp x y ξ) 0‖ ≤ T) :
    ‖iteratedFDeriv ℝ k (scaledAmplitude
      (fun u v ζ => (ψ u : ℂ) * (ψ v : ℂ) * amp u v ζ) x y ξ) 0‖ ≤ windowJetFactor ψ k ^ 2 * T := by
  let X := ContinuousLinearMap.fst ℝ E (E × E)
  let Y := (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  have hY : ‖Y‖ ≤ 1 := Y.opNorm_le_bound zero_le_one fun p => by
    change ‖p.2.1‖ ≤ 1 * ‖p‖
    simpa only [one_mul] using (norm_fst_le p.2).trans (norm_snd_le p)
  let g := scaledAmplitude amp x y ξ
  let v (p : E × E × E) : ℂ := ψ (y + Y p)
  have hg := scaledAmplitude_contDiff hSmooth x y ξ
  have hv : ContDiff ℝ ∞ v :=
    (Complex.ofRealCLM.contDiff.comp ψ.smooth').comp (contDiff_const.add Y.contDiff)
  have hT : 0 ≤ T := (norm_nonneg _).trans (jets 0 (Nat.zero_le _))
  have innerJet (j : ℕ) (hj : j ≤ k) :
      ‖iteratedFDeriv ℝ j (fun p => v p * g p) 0‖ ≤ windowJetFactor ψ k * T :=
    (mul_spatial_window_jet_le ψ y Y hY hg (fun i hi => jets i (hi.trans hj))).trans
      (mul_le_mul_of_nonneg_right (windowJetFactor_mono ψ hj) hT)
  have outerJet := mul_spatial_window_jet_le ψ x X (ContinuousLinearMap.norm_fst_le ..)
    (hv.mul hg) innerJet
  change ‖iteratedFDeriv ℝ k (fun p => (ψ (x + X p) : ℂ) * v p * g p) 0‖ ≤ _
  simp_rw [mul_assoc]
  exact outerJet.trans_eq (by ring)

/-- The finite scaled budget after multiplication by the two fixed real windows. -/
theorem ScaledAmplitudeBudget.window (h : ScaledAmplitudeBudget amp N M)
    (ψ : SchwartzMap E ℝ) (hSmooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2)) :
    ScaledAmplitudeBudget (fun x y ξ => (ψ x : ℂ) * (ψ y : ℂ) * amp x y ξ)
      N (windowJetFactor ψ N ^ 2 * M) := by
  intro k hk x y ξ
  apply (scaledAmplitude_window_jet_le ψ hSmooth k x y ξ
    (fun j hj => h j (hj.trans hk) x y ξ)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (windowJetFactor_nonneg ψ k) (windowJetFactor_mono ψ hk) 2)
    (mul_nonneg h.nonneg (radian_frequency_weight_pos ξ).le)

/-- Undoing the dilation in each slot costs at most one in the product norm. -/
theorem amplitude_joint_jet_le_scaled (amp : E → E → E → ℂ) (k : ℕ) (x y ξ : E) :
    ‖iteratedFDeriv ℝ k (fun p : E × E × E => amp p.1 p.2.1 p.2.2) (x, y, ξ)‖ ≤
      ‖iteratedFDeriv ℝ k (scaledAmplitude amp x y ξ) 0‖ := by
  let s := 1 + ‖ξ‖
  have hs : 0 < s := radian_frequency_weight_pos ξ
  let I := amplitudeFrequencyScale s⁻¹
  have hI : ‖I‖ ≤ 1 := by
    refine I.opNorm_le_bound zero_le_one fun p => ?_
    change ‖(p.1, p.2.1, s⁻¹ • p.2.2)‖ ≤ 1 * ‖p‖
    rw [one_mul, norm_prod_le_iff, norm_prod_le_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    exact ⟨norm_fst_le p, (norm_fst_le p.2).trans (norm_snd_le p),
      (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (radian_frequency_weight_one_le ξ))).trans
        ((norm_snd_le p.2).trans (norm_snd_le p))⟩
  let A := iteratedFDeriv ℝ k (scaledAmplitude amp x y ξ) 0
  have recover : A.compContinuousLinearMap (fun _ => I) =
      iteratedFDeriv ℝ k (fun p : E × E × E => amp p.1 p.2.1 p.2.2) (x, y, ξ) := by
    dsimp only [A]
    rw [scaledAmplitude_iteratedFDeriv]
    ext v
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, I, amplitudeFrequencyScale_apply,
      ← show s = 1 + ‖ξ‖ from rfl, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, Prod.mk.eta]
  rw [← recover]
  apply (A.norm_compContinuousLinearMap_le (fun _ => I)).trans
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hI)

/-- The low-frequency estimate uses physical joint jets through order sixteen on the frequency ball. -/
theorem ScaledAmplitudeBudget.lowFrequency (h : ScaledAmplitudeBudget amp N M)
    (H : ℝ) (hN : 16 ≤ N) : RadianAmplitudeLowFrequencyJetBudget H amp (M * (1 + max H 0)) := by
  intro k hk x y ξ hξ
  exact (amplitude_joint_jet_le_scaled amp k x y ξ).trans <|
    (h k (hk.trans hN) x y ξ).trans <|
      mul_le_mul_of_nonneg_left (add_le_add_right (hξ.trans (le_max_left H 0)) 1) h.nonneg

/-- Restricting to the input-base slice incurs no loss at any individual order. -/
theorem ScaledAmplitudeBudget.inputDeriv (h : ScaledAmplitudeBudget amp N M)
    (hSmooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (j : ℕ) (hj : j ≤ N) (x y ξ : E) :
    ‖iteratedFDeriv ℝ j (fun z => amp x z ξ) y‖ ≤ M * (1 + ‖ξ‖) := by
  let F (p : E × E × E) := amp p.1 p.2.1 p.2.2
  let L : E →L[ℝ] E × E × E := (0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z => by simp [L, Prod.norm_def]
  have point (z : E) : (x, 0, ξ) + L z = (x, z, ξ) := by simp [L]
  have slice := norm_iteratedFDeriv_affine_contraction F hSmooth L hL (x, 0, ξ) y j
  simp_rw [point] at slice
  exact slice.trans ((amplitude_joint_jet_le_scaled amp j x y ξ).trans (h j hj x y ξ))

/-- The input-derivative field of `CompactRadianTwoPointOrderOne` from the all-orders budgets. -/
theorem orderOneInputDeriv_of_scaledAmplitudeBudget
    (hSmooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (budgets : ∀ j : ℕ, ∃ M : ℝ, ScaledAmplitudeBudget amp j M) :
    ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x y ξ,
      ‖iteratedFDeriv ℝ j (fun z => amp x z ξ) y‖ ≤ C * (1 + ‖ξ‖) := by
  intro j
  obtain ⟨C, h⟩ := budgets j
  exact ⟨C, h.nonneg, h.inputDeriv hSmooth j le_rfl⟩

end AnalysisFormalization.A03
