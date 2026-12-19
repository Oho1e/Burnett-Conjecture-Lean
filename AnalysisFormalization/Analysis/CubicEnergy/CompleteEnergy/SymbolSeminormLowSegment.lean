module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.SymbolSeminormSphere
public import AnalysisFormalization.Analysis.CubicEnergy.CompleteEnergy.SymbolSeminormIntegral

@[expose] public section

/-! # Derivative averages on separated low-frequency segments -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open Metric Set AnalysisFormalization.Geometry.ConnectionDifference AnalysisFormalization.RicciSymbol
open scoped ContDiff Interval Topology

def lowJetSafe : Set Freq8 := {u | 2 * ‖(splitFreq u).1‖ < ‖(splitFreq u).2‖}

theorem lowJetSafe_open : IsOpen lowJetSafe :=
  isOpen_lt (continuous_const.mul (continuous_fst.comp splitFreq.continuous).norm)
    (continuous_snd.comp splitFreq.continuous).norm

private def atTime (t : ℝ) : Freq8 →L[ℝ] E :=
  ((ContinuousLinearMap.snd ℝ E E) + t • ContinuousLinearMap.fst ℝ E E).comp
    splitFreq.toContinuousLinearMap

private theorem atTime_apply (t : ℝ) (u : Freq8) :
    atTime t u = (splitFreq u).2 + t • (splitFreq u).1 := rfl

private theorem atTime_nonzero {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) {u : Freq8} (hu : u ∈ lowJetSafe) :
    atTime t u ≠ 0 := by
  rw [atTime_apply]
  intro zero_at_time
  have norm_eq := congrArg norm (eq_neg_of_add_eq_zero_left zero_at_time)
  rw [norm_neg, norm_smul, Real.norm_eq_abs] at norm_eq
  exact (not_le_of_gt hu) (norm_eq.trans_le (mul_le_mul_of_nonneg_right (abs_lt.mpr ht).le (norm_nonneg _)))

private abbrev forwardNorm : ℝ := max 1 ‖splitFreq.toContinuousLinearMap‖

private abbrev inverseNorm : ℝ := 1 + ‖splitFreq.symm.toContinuousLinearMap‖

private theorem atTime_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖atTime t‖ ≤ 2 * forwardNorm := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold forwardNorm; positivity)
  intro u
  have joint_bound : ‖splitFreq u‖ ≤ forwardNorm * ‖u‖ :=
    (splitFreq.toContinuousLinearMap.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) _) (norm_nonneg u))
  have first_bound : ‖(splitFreq u).1‖ ≤ forwardNorm * ‖u‖ :=
    (norm_fst_le (splitFreq u)).trans joint_bound
  have second_bound : ‖(splitFreq u).2‖ ≤ forwardNorm * ‖u‖ :=
    (norm_snd_le (splitFreq u)).trans joint_bound
  rw [atTime_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  linarith only [first_bound, second_bound, mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (splitFreq u).1)]

private theorem atTime_annulus {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {u : Freq8} (hu : u ∈ lowJetSafe)
    (un : ‖u‖ = 1) : 1 / (2 * inverseNorm) ≤ ‖atTime t u‖ ∧ ‖atTime t u‖ ≤ 2 * forwardNorm := by
  refine ⟨?_, ?_⟩
  · change 2 * ‖(splitFreq u).1‖ < ‖(splitFreq u).2‖ at hu
    have ordered : ‖(splitFreq u).1‖ ≤ ‖(splitFreq u).2‖ := by
      linarith only [hu, norm_nonneg (splitFreq u).1]
    have inverse_bound : 1 ≤ inverseNorm * ‖(splitFreq u).2‖ := by
      calc
        _ = ‖splitFreq.symm (splitFreq u)‖ := by rw [ContinuousLinearEquiv.symm_apply_apply, un]
        _ ≤ ‖splitFreq.symm.toContinuousLinearMap‖ * ‖splitFreq u‖ :=
          splitFreq.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ _ := by
          rw [Prod.norm_def, max_eq_right ordered]
          exact mul_le_mul_of_nonneg_right (by unfold inverseNorm; linarith) (norm_nonneg _)
    have inverse_pos : 0 < inverseNorm := by unfold inverseNorm; positivity
    have high_lower : 1 / inverseNorm ≤ ‖(splitFreq u).2‖ :=
      (div_le_iff₀ inverse_pos).mpr (by simpa only [mul_comm] using inverse_bound)
    have reverse_triangle := norm_sub_le ((splitFreq u).2 + t • (splitFreq u).1) (t • (splitFreq u).1)
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at reverse_triangle
    rw [atTime_apply, div_mul_eq_div_div_swap]
    linarith only [hu, high_lower, reverse_triangle, mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (splitFreq u).1)]
  · exact ((atTime t).le_opNorm u).trans (by rw [un, mul_one]; exact atTime_bound ht)

private theorem segment_smooth (b : E → ℝ) (hb : ContDiffOn ℝ ∞ b {x | x ≠ 0})
    (j : Index) : ContDiffOn ℝ ∞
      (fun z : Freq8 × ℝ => fderiv ℝ b (atTime z.2 z.1) (coordinateBasis j))
      (lowJetSafe ×ˢ Ioo (-2 : ℝ) 2) := by
  have open_punctured : IsOpen {x : E | x ≠ 0} := isClosed_singleton.isOpen_compl
  have smooth_segment : ContDiff ℝ ∞ (fun z : Freq8 × ℝ => atTime z.2 z.1) := by
    have smooth_split := splitFreq.contDiff.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Freq8 × ℝ → Freq8))
    simp only [atTime_apply]
    exact smooth_split.snd.add (contDiff_snd.smul smooth_split.fst)
  have avoids_origin : MapsTo (fun z : Freq8 × ℝ => atTime z.2 z.1)
      (lowJetSafe ×ˢ Ioo (-2 : ℝ) 2) {x : E | x ≠ 0} :=
    fun _ hz => atTime_nonzero hz.2 hz.1
  exact ((hb.fderiv_of_isOpen open_punctured (by simp)).comp smooth_segment.contDiffOn
    avoids_origin).clm_apply contDiffOn_const

theorem low_derivative_average_contDiffOn (b : E → ℝ) (hb : ContDiffOn ℝ ∞ b {x | x ≠ 0})
    (j : Index) : ContDiffOn ℝ ∞ (fun u => derivComponent b j (splitFreq u).1 (splitFreq u).2)
      lowJetSafe :=
  SymbolSeminorm.interval_average_contDiffOn lowJetSafe_open _ (segment_smooth b hb j)

/-- A degree-one symbol needs one extra sphere derivative to control
the jets of its uncut low-frequency derivative average. -/
theorem low_derivative_average_jet (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b : E → ℝ), ContDiffOn ℝ ∞ b {x | x ≠ 0} →
      (∀ (s : ℝ), 0 < s → ∀ x, b (s • x) = s * b x) → ∀ (D : ℝ), 0 ≤ D →
      (∀ i : ℕ, i ≤ N + 1 → ∀ x ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ i b x‖ ≤ D) →
      ∀ (j : Index) (i : ℕ), i ≤ N → ∀ u ∈ sphere (0 : Freq8) 1, u ∈ lowJetSafe →
      ‖iteratedFDeriv ℝ i (fun w => derivComponent b j (splitFreq w).1 (splitFreq w).2) u‖ ≤ K * D := by
  have scale_ge_one : 1 ≤ 2 * forwardNorm := by
    have h : (1 : ℝ) ≤ forwardNorm := le_max_left _ _
    linarith only [h]
  have scale_nonneg : 0 ≤ 2 * forwardNorm := zero_le_one.trans scale_ge_one
  obtain ⟨K, K_nonneg, annulus_bound⟩ := symbol_sphere_jet_to_annulus (X := E) 1 (N + 1)
    (1 / (2 * inverseNorm)) (2 * forwardNorm) (by unfold inverseNorm; positivity) scale_nonneg
  refine ⟨K * (2 * forwardNorm) ^ N, mul_nonneg K_nonneg (pow_nonneg scale_nonneg _), ?_⟩
  intro b hb degree D D_nonneg sphere_bound j i hi u un safe
  let U : Set E := {x | x ≠ 0}
  have open_U : IsOpen U := isClosed_singleton.isOpen_compl
  let G := fun x : E => fderiv ℝ b x (coordinateBasis j)
  have smooth_derivative : ContDiffOn ℝ ∞ (fderiv ℝ b) U := hb.fderiv_of_isOpen open_U (by simp)
  have smooth_G : ContDiffOn ℝ ∞ G U := smooth_derivative.clm_apply contDiffOn_const
  have degree_one : ∀ (s : ℝ), 0 < s → ∀ x, b (s • x) = s ^ 1 * b x := by simpa only [pow_one] using degree
  have finite_order : (i : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have norm_u : ‖u‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using un
  apply SymbolSeminorm.interval_jet_norm_le i lowJetSafe_open
    (fun z : Freq8 × ℝ => G (atTime z.2 z.1)) (segment_smooth b hb j) u safe _
  intro t ht
  have time_open : t ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have segment_mem : atTime t u ∈ U := atTime_nonzero time_open safe
  have open_preimage : IsOpen (atTime t ⁻¹' U) := open_U.preimage (atTime t).continuous
  have derivative := (atTime t).iteratedFDerivWithin_comp_right smooth_G open_U.uniqueDiffOn
    open_preimage.uniqueDiffOn (x := u) segment_mem finite_order
  rw [iteratedFDerivWithin_of_isOpen i open_preimage (show u ∈ atTime t ⁻¹' U from segment_mem),
    iteratedFDerivWithin_of_isOpen i open_U segment_mem] at derivative
  have chain : ‖iteratedFDeriv ℝ i (G ∘ atTime t) u‖ ≤
      ‖iteratedFDeriv ℝ i G (atTime t u)‖ * ‖atTime t‖ ^ i := by
    rw [derivative]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (iteratedFDeriv ℝ i G (atTime t u)).norm_compContinuousLinearMap_le (fun _ => atTime t)
  obtain ⟨lower, upper⟩ := atTime_annulus ht safe norm_u
  have jet_bound : ‖iteratedFDeriv ℝ i G (atTime t u)‖ ≤ K * D := by
    have smooth_at := smooth_derivative.contDiffAt (open_U.mem_nhds segment_mem)
    have evaluate := norm_iteratedFDeriv_clm_apply_const (c := coordinateBasis j) smooth_at finite_order
    have norm_basis : ‖coordinateBasis j‖ = 1 := by
      simpa only [coordinateBasis, OrthonormalBasis.coe_toBasis] using
        (EuclideanSpace.basisFun Index ℝ).orthonormal.norm_eq_one j
    rw [norm_basis, one_mul, norm_iteratedFDeriv_fderiv] at evaluate
    exact evaluate.trans (annulus_bound b hb degree_one D D_nonneg sphere_bound (i + 1) (by omega) _ lower upper)
  have power : ‖atTime t‖ ^ i ≤ (2 * forwardNorm) ^ N :=
    (pow_le_pow_left₀ (norm_nonneg _) (atTime_bound ht) i).trans (pow_le_pow_right₀ scale_ge_one hi)
  exact chain.trans ((mul_le_mul jet_bound power (pow_nonneg (norm_nonneg _) _)
    (mul_nonneg K_nonneg D_nonneg)).trans_eq (by ring))

end AnalysisFormalization.A02.FrequencySplit
