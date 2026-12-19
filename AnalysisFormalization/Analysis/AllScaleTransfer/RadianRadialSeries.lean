module

public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualRadialModeBound
public import AnalysisFormalization.Analysis.AllScaleTransfer.RadianTrilinearModeSeries

@[expose] public section

/-! # The full radial series of a separated trilinear mode -/

set_option autoImplicit false
set_option maxHeartbeats 4200000

noncomputable section

namespace AnalysisFormalization.A05

open Filter MeasureTheory
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.Analysis.CapFourier (radianTrilinearForm radianTrilinearWeight
  integrable_radianTrilinearWeight_of_bounded)
open scoped ENNReal RealInnerProductSpace Topology

private theorem annulus_indices (r : ℝ) :
    ∃ J : Finset ℤ, J.card ≤ 3 ∧
      ∀ j : ℤ, 1 / 2 < (2 : ℝ) ^ (-j) * r → (2 : ℝ) ^ (-j) * r < 2 → j ∈ J := by
  by_cases active : ∃ j : ℤ, 1 / 2 < (2 : ℝ) ^ (-j) * r ∧ (2 : ℝ) ^ (-j) * r < 2
  · obtain ⟨k, lower, upper⟩ := active
    have r_nonneg : 0 ≤ r := by
      by_contra! negative
      have nonpositive := mul_nonpos_of_nonneg_of_nonpos
        (zpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (-k)) negative.le
      linarith only [lower, nonpositive]
    have close (i j : ℤ) (hi : (2 : ℝ) ^ (-i) * r < 2)
        (hj : 1 / 2 < (2 : ℝ) ^ (-j) * r) : j ≤ i + 1 := by
      by_contra! far
      have exponent : -j + 2 ≤ -i := by omega
      have power : (4 : ℝ) * 2 ^ (-j) ≤ 2 ^ (-i) := by
        calc
          _ = (2 : ℝ) ^ (-j) * 2 ^ (2 : ℤ) := by norm_num [mul_comm]
          _ = (2 : ℝ) ^ (-j + 2) := (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) _ _).symm
          _ ≤ _ := zpow_le_zpow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) exponent
      nlinarith only [mul_le_mul_of_nonneg_right power r_nonneg, hi, hj]
    refine ⟨Finset.Icc (k - 1) (k + 1), ?_, ?_⟩
    · rw [Int.card_Icc]
      omega
    · intro j lower_j upper_j
      have left := close j k upper_j lower
      exact Finset.mem_Icc.mpr ⟨by omega, close k j upper lower_j⟩
  · exact ⟨∅, by simp, fun j lower upper => (active ⟨j, lower, upper⟩).elim⟩

private def radialPhase (t : ℝ) : ℂ := Complex.exp ((↑(tau * t) : ℂ) * Complex.I)

private theorem radialPhase_norm (t : ℝ) : ‖radialPhase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (tau * t)

private theorem separated_formula (a b d : SchwartzMap E ℂ) (t u v : ℝ)
    (q r : E) (p : Joint) :
    radianSeparatedWindowSymbol a b d t u v q r p =
      (radialPhase (inner ℝ (t • (tau⁻¹ • p.1)) q) * a (t • (tau⁻¹ • p.1))) *
      (radialPhase (inner ℝ (u • (tau⁻¹ • p.2)) r) * b (u • (tau⁻¹ • p.2))) *
      d (v • (-((tau⁻¹ • p.1) + (tau⁻¹ • p.2)))) := rfl

/-- Summation over integer radial scales commutes with the trilinear integral.
The first annular slot gives the pointwise finite overlap for domination. -/
theorem radianTrilinearForm_hasSum_of_radial_windows
    (a b d f g h : SchwartzMap E ℂ) (t u : ℝ) (ht : 0 < t) (v : ℤ → ℝ)
    (q r : E) (ha : ∀ ξ, a ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2) :
    let F (j : ℤ) := radianSeparatedWindowSymbol a b d
      ((2 : ℝ) ^ (-j) * t) ((2 : ℝ) ^ (-j) * u) (v j) q r
    HasSum (fun j => radianTrilinearForm (F j) f g h)
      (radianTrilinearForm (fun p => ∑' j, F j p) f g h) := by
  intro F
  let K := radianWeight (fun _ => 1) f g h
  have weight_one : radianTrilinearWeight (fun _ => (1 : ℂ)) f g h = K := by
    funext p
    change (1 : ℂ) * K p = K p
    exact one_mul _
  have integrable_weight : Integrable K := by
    rw [← weight_one]
    exact integrable_radianTrilinearWeight_of_bounded (fun _ => (1 : ℂ))
      aestronglyMeasurable_const 1 (fun _ => norm_one.le) f g h
  let B := SchwartzMap.seminorm ℝ 0 0 a * SchwartzMap.seminorm ℝ 0 0 b * SchwartzMap.seminorm ℝ 0 0 d
  have B_nonneg : 0 ≤ B := by unfold B; positivity
  have continuous_term (j : ℤ) : Continuous (F j) := by
    change Continuous (fun p : Joint =>
      radianSeparatedWindowSymbol a b d ((2 : ℝ) ^ (-j) * t) ((2 : ℝ) ^ (-j) * u) (v j) q r p)
    simp only [separated_formula, radialPhase]
    fun_prop
  have term_bound (j : ℤ) (p : Joint) : ‖F j p‖ ≤ B := by
    simp only [F, separated_formula, norm_mul, radialPhase_norm, one_mul]
    exact mul_le_mul
      (mul_le_mul (a.norm_le_seminorm ℝ _) (b.norm_le_seminorm ℝ _) (norm_nonneg _) (apply_nonneg _ _))
      (d.norm_le_seminorm ℝ _) (norm_nonneg _) (by positivity)
  have finite_support (p : Joint) : ∃ J : Finset ℤ, J.card ≤ 3 ∧ ∀ j ∉ J, F j p = 0 := by
    obtain ⟨J, count, indices⟩ := annulus_indices (t * ‖tau⁻¹ • p.1‖)
    refine ⟨J, count, fun j outside => ?_⟩
    by_contra term_ne
    have window_ne : a (((2 : ℝ) ^ (-j) * t) • (tau⁻¹ • p.1)) ≠ 0 := by
      intro window_zero
      apply term_ne
      simp only [F, separated_formula, window_zero, mul_zero, zero_mul]
    have annular := ha _ window_ne
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (zpow_nonneg (by norm_num) _),
      Real.norm_of_nonneg ht.le, mul_assoc] at annular
    exact outside (indices j annular.1 annular.2)
  have partial_bound (J : Finset ℤ) (p : Joint) : ‖∑ j ∈ J, F j p‖ ≤ 3 * B := by
    classical
    obtain ⟨I, count, outside⟩ := finite_support p
    have trim : (∑ j ∈ J, F j p) = ∑ j ∈ J ∩ I, F j p :=
      (Finset.sum_subset Finset.inter_subset_left (fun j hj not_mem =>
        outside j (fun hi => not_mem (Finset.mem_inter.mpr ⟨hj, hi⟩)))).symm
    rw [trim]
    have count_inter : (J ∩ I).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans count
    calc
      _ ≤ ∑ j ∈ J ∩ I, B := norm_sum_le_of_le _ (fun j _ => term_bound j p)
      _ = ((J ∩ I).card : ℝ) * B := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count_inter) B_nonneg
  have integrable_term (j : ℤ) : Integrable (radianTrilinearWeight (F j) f g h) :=
    integrable_radianTrilinearWeight_of_bounded (F j) (continuous_term j).aestronglyMeasurable B (term_bound j) f g h
  have limit_integral : Tendsto (fun J : Finset ℤ => ∫ p, (∑ j ∈ J, F j p) * K p) atTop
      (𝓝 (∫ p, (∑' j, F j p) * K p)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun p => (3 * B) * ‖K p‖)
    · exact Eventually.of_forall (fun J =>
        (J.aestronglyMeasurable_fun_sum (fun j _ => (continuous_term j).aestronglyMeasurable)).mul
          integrable_weight.aestronglyMeasurable)
    · exact Eventually.of_forall fun J => Eventually.of_forall fun p => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (partial_bound J p) (norm_nonneg _)
    · exact integrable_weight.norm.const_mul _
    · refine Eventually.of_forall fun p => ?_
      obtain ⟨I, _, outside⟩ := finite_support p
      have series : HasSum (fun j => F j p) (∑' j, F j p) := (summable_of_ne_finset_zero outside).hasSum
      change Tendsto (fun J : Finset ℤ => ∑ j ∈ J, F j p) atTop (𝓝 (∑' j, F j p)) at series
      exact series.mul tendsto_const_nhds
  have finite_form (J : Finset ℤ) : (∑ j ∈ J, radianTrilinearForm (F j) f g h) =
      (tau ^ 8)⁻¹ • ∫ p, (∑ j ∈ J, F j p) * K p := by
    unfold radianTrilinearForm
    rw [← Finset.smul_sum, ← integral_finsetSum _ (fun j _ => integrable_term j)]
    simp only [radianTrilinearWeight, K, Finset.sum_mul]
  change Tendsto (fun J : Finset ℤ => ∑ j ∈ J, radianTrilinearForm (F j) f g h) atTop _
  rw [funext finite_form]
  exact limit_integral.const_smul ((tau ^ 8)⁻¹ : ℝ)

/-- The uniform finite radial estimate bounds the trilinear integral
of the whole sum of windows. -/
theorem integer_radial_mode_full_trilinear_bound
    (a b d : SchwartzMap E ℂ) (ha : HasCompactSupport (a : E → ℂ))
    (hb : HasCompactSupport (b : E → ℂ)) (ca : ∀ ξ, a ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2)
    (cb : ∀ ξ, b ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (t u : ℝ), 0 < t → 0 < u → ∀ (q r : E)
      (v : ℤ → ℝ), (∀ j, 0 < v j) → ∀ (f g h : SchwartzMap E ℂ),
        let F (j : ℤ) := radianSeparatedWindowSymbol a b d
          ((2 : ℝ) ^ (-j) * t) ((2 : ℝ) ^ (-j) * u) (v j) q r
        ‖radianTrilinearForm (fun p => ∑' j, F j p) f g h‖ₑ ≤
          C * ENNReal.ofReal (1 + ‖q‖) * ENNReal.ofReal (1 + ‖r‖) * triLpMass f g h 3 3 3 := by
  obtain ⟨C, hC, bound⟩ := integer_radial_mode_trilinear_bound a b d ha hb ca cb
  refine ⟨C, hC, ?_⟩
  intro t u ht hu q r v hv f g h F
  let T (j : ℤ) := radianTrilinearForm (F j) f g h
  have series : HasSum T (radianTrilinearForm (fun p => ∑' j, F j p) f g h) :=
    radianTrilinearForm_hasSum_of_radial_windows a b d f g h t u ht v q r ca
  change Tendsto (fun J : Finset ℤ => ∑ j ∈ J, T j) atTop
    (𝓝 (radianTrilinearForm (fun p => ∑' j, F j p) f g h)) at series
  apply le_of_tendsto' (continuous_eNorm.continuousAt.tendsto.comp series)
  intro J
  let n := Fintype.card (↑J : Type)
  let e : (↑J : Type) ≃ Fin n := Fintype.equivFin _
  let index : Fin n ↪ ℤ := e.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have enumerate : (∑ i : Fin n, T (index i)) = ∑ j ∈ J, T j := by
    calc
      _ = ∑ j : (↑J : Type), T j.val := e.symm.sum_comp (fun j => T j.val)
      _ = _ := Finset.sum_attach J T
  simp only [Function.comp_apply]
  rw [← enumerate]
  exact bound t u ht hu q r n index (fun i => v (index i)) (fun i => hv (index i)) f g h

end AnalysisFormalization.A05
