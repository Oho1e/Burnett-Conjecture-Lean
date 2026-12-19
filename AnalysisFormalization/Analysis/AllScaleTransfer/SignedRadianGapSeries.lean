module

public import AnalysisFormalization.Analysis.AllScaleTransfer.RadianDyadicRemainderTail

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2500000

noncomputable section

namespace AnalysisFormalization.A05

open Filter MeasureTheory
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.Analysis.CapFourier (radianTrilinearForm radianTrilinearWeight
  integrable_radianTrilinearWeight_of_bounded)
open scoped Topology

/-- Group the two radial windows by the signed difference of their indices. -/
def radianSignedGapSymbol (m : Joint → ℂ) (k : ℤ) (p : Joint) : ℂ :=
  ((∑' j : ℤ, integerRadialWindow (j + k) p.1 * integerRadialWindow j p.2 : ℝ) : ℂ) * m p

theorem radianSignedGapSymbol_neg_nat (m : Joint → ℂ) (s : ℕ) :
    radianSignedGapSymbol m (-(s : ℤ)) = radianLowGapSymbol m s := by
  funext p
  simp only [radianSignedGapSymbol, radianLowGapSymbol, sub_eq_add_neg]

private theorem integerRadialWindow_continuous (j : ℤ) : Continuous (integerRadialWindow j) := by
  have real_part (ξ : E) : (endpointHighProfile ((2 : ℝ)^(-j) • ξ)).re = integerRadialWindow j ξ := by
    rw [endpointHighProfile_eq_integerRadialWindow, Complex.ofReal_re]
  have continuous_scale : Continuous (fun ξ : E => (2 : ℝ)^(-j) • ξ) :=
    (continuous_const : Continuous (fun _ : E => (2 : ℝ)^(-j))).smul continuous_id
  rw [← funext real_part]
  exact Complex.continuous_re.comp (endpointHighProfile.continuous.comp continuous_scale)

private theorem norm_integerRadialWindow_le (j : ℤ) (ξ : E) :
    ‖integerRadialWindow j ξ‖ ≤ SchwartzMap.seminorm ℝ 0 0 endpointHighProfile := by
  have bound := endpointHighProfile.norm_le_seminorm ℝ ((2 : ℝ)^(-j) • ξ)
  rwa [endpointHighProfile_eq_integerRadialWindow, Complex.norm_real] at bound

/-- The two integer partitions can be grouped by signed gap in the
trilinear integral. Every partial sum has a uniform bound from the finite
overlap of the two radial windows. -/
theorem radianTrilinearForm_hasSum_signed_gaps
    (m : Joint → ℂ) (hm : AEStronglyMeasurable m volume) (B : ℝ) (hB : 0 ≤ B)
    (hNorm : ∀ p, ‖m p‖ ≤ B) (f g h : SchwartzMap E ℂ) :
    HasSum (fun k : ℤ => radianTrilinearForm (radianSignedGapSymbol m k) f g h)
      (radianTrilinearForm m f g h) := by
  let W (k j : ℤ) (p : Joint) := integerRadialWindow (j + k) p.1 * integerRadialWindow j p.2
  let F := radianSignedGapSymbol m
  let L := SchwartzMap.seminorm ℝ 0 0 endpointHighProfile
  let C := L * L * B
  have L_nonneg : 0 ≤ L := by unfold L; positivity
  have C_nonneg : 0 ≤ C := mul_nonneg (mul_nonneg L_nonneg L_nonneg) hB
  have highSupport (p : Joint) : ∃ Q : Finset ℤ, Q.card ≤ 3 ∧ ∀ j ∉ Q, ∀ k, W k j p = 0 := by
    obtain ⟨Q, hQ, off⟩ := exists_integerRadialWindow_support_card_le_three p.2
    exact ⟨Q, hQ, fun j hj k => by simp only [W, off j hj, mul_zero]⟩
  have radialSummable (k : ℤ) (p : Joint) : Summable (fun j => W k j p) := by
    obtain ⟨Q, _, zero⟩ := highSupport p
    exact summable_of_ne_finset_zero (fun j hj => zero j hj k)
  have masksMeasurable (k : ℤ) : Measurable (fun p => ∑' j, W k j p) := by
    apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℤ))
      (f := fun Q p => ∑ j ∈ Q, W k j p)
    · intro Q
      refine (continuous_finsetSum Q (fun j _ => ?_)).measurable
      exact ((integerRadialWindow_continuous (j+k)).comp continuous_fst).mul
        ((integerRadialWindow_continuous j).comp continuous_snd)
    · rw [tendsto_pi_nhds]
      intro p
      have hs : HasSum (fun j => W k j p) (∑' j, W k j p) := (radialSummable k p).hasSum
      exact hs
  have Fmeas (k : ℤ) : AEStronglyMeasurable (F k) volume :=
    (Complex.continuous_ofReal.measurable.comp (masksMeasurable k)).aestronglyMeasurable.mul hm
  have radialBound (k j : ℤ) (p : Joint) : ‖(W k j p : ℂ) * m p‖ ≤ C := by
    simp only [W, norm_mul, Complex.norm_real]
    exact mul_le_mul (mul_le_mul (norm_integerRadialWindow_le _ _)
      (norm_integerRadialWindow_le _ _) (norm_nonneg _) L_nonneg)
      (hNorm p) (norm_nonneg _) (mul_nonneg L_nonneg L_nonneg)
  have gapBound (k : ℤ) (p : Joint) : ‖F k p‖ ≤ 3 * C := by
    obtain ⟨Q, hQ, vanish⟩ := highSupport p
    have finite : F k p = ∑ j ∈ Q, (W k j p : ℂ) * m p := by
      change ((∑' j, W k j p : ℝ) : ℂ) * m p = _
      rw [tsum_eq_sum (s := Q) (fun j hj => vanish j hj k), Complex.ofReal_sum, Finset.sum_mul]
    rw [finite]
    calc
      _ ≤ ∑ j ∈ Q, C := norm_sum_le_of_le _ (fun j _ => radialBound k j p)
      _ = (Q.card : ℝ) * C := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) C_nonneg
  have gapSupport (p : Joint) : ∃ I : Finset ℤ, I.card ≤ 9 ∧ ∀ k ∉ I, F k p = 0 := by
    obtain ⟨P, hP, outsideP⟩ := exists_integerRadialWindow_support_card_le_three p.1
    obtain ⟨Q, hQ, outsideQ⟩ := exists_integerRadialWindow_support_card_le_three p.2
    let difference (ij : ℤ × ℤ) := ij.1 - ij.2
    let I := (P ×ˢ Q).image difference
    have card_le : I.card ≤ 9 := Finset.card_image_le.trans (by
      rw [Finset.card_product]
      exact Nat.mul_le_mul hP hQ)
    refine ⟨I, card_le, fun k hk => ?_⟩
    have vanish (j : ℤ) : W k j p = 0 := by
      by_cases j_mem : j ∈ Q
      · have left_out : j + k ∉ P := by
          intro left_mem
          exact hk (Finset.mem_image.mpr ⟨(j + k, j), Finset.mem_product.mpr ⟨left_mem, j_mem⟩,
            by change j + k - j = k; omega⟩)
        simp only [W, outsideP _ left_out, zero_mul]
      · simp only [W, outsideQ _ j_mem, mul_zero]
    change ((∑' j, W k j p : ℝ) : ℂ) * m p = 0
    simp only [vanish, tsum_zero, Complex.ofReal_zero, zero_mul]
  have partialBound (J : Finset ℤ) (p : Joint) : ‖∑ k ∈ J, F k p‖ ≤ 9 * (3 * C) := by
    obtain ⟨I, hI, vanish⟩ := gapSupport p
    have truncate : (∑ k ∈ J, F k p) = ∑ k ∈ J ∩ I, F k p := by
      refine (Finset.sum_subset Finset.inter_subset_left (fun k hk hout => ?_)).symm
      exact vanish k (fun ki => hout (Finset.mem_inter.mpr ⟨hk, ki⟩))
    have card_le := (Finset.card_le_card (Finset.inter_subset_right : J ∩ I ⊆ I)).trans hI
    rw [truncate]
    calc
      _ ≤ ∑ k ∈ J ∩ I, (3 * C) := norm_sum_le_of_le _ (fun k _ => gapBound k p)
      _ = ((J ∩ I).card : ℝ) * (3 * C) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le) (by positivity)
  have offAxes : ∀ᵐ p ∂(volume : Measure Joint), p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    have onE : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ (0 : E) := by simp [ae_iff]
    rw [Measure.volume_eq_prod E E]
    refine (Measure.ae_prod_iff_ae_ae
      ((isOpen_ne_fun continuous_fst continuous_const).measurableSet.inter
        (isOpen_ne_fun continuous_snd continuous_const).measurableSet)).mpr ?_
    filter_upwards [onE] with ξ hξ
    filter_upwards [onE] with η hη
    exact ⟨hξ, hη⟩
  have pointwise : ∀ᵐ p ∂(volume : Measure Joint), HasSum (fun k => F k p) (m p) := by
    filter_upwards [offAxes] with p hp
    let G (ij : ℤ × ℤ) := integerRadialWindow ij.1 p.1 * integerRadialWindow ij.2 p.2
    obtain ⟨P, _, outsideP⟩ := exists_integerRadialWindow_support_card_le_three p.1
    obtain ⟨Q, _, outsideQ⟩ := exists_integerRadialWindow_support_card_le_three p.2
    have pairsSummable : Summable G := by
      refine summable_of_ne_finset_zero (s := P ×ˢ Q) fun ij hout => ?_
      by_cases left_mem : ij.1 ∈ P
      · have right_out : ij.2 ∉ Q := fun right_mem => hout (Finset.mem_product.mpr ⟨left_mem, right_mem⟩)
        simp only [G, outsideQ _ right_out, mul_zero]
      · simp only [G, outsideP _ left_mem, zero_mul]
    have fullPair : HasSum G 1 := by
      simpa only [ite_eq_right hp.1, ite_eq_right hp.2, one_mul] using
        (integerRadialWindow_hasSum p.1).mul (integerRadialWindow_hasSum p.2) pairsSummable
    let reindex : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun kj => (kj.2 + kj.1, kj.2)
        invFun := fun ij => (ij.1 - ij.2, ij.2)
        left_inv := fun kj => Prod.ext (by dsimp; omega) rfl
        right_inv := fun ij => Prod.ext (by dsimp; omega) rfl }
    have regroup : HasSum (fun kj : ℤ × ℤ => W kj.1 kj.2 p) 1 := reindex.hasSum_iff.mpr fullPair
    have realSeries : HasSum (fun k => ∑' j, W k j p) 1 :=
      regroup.prod_fiberwise (fun k => (radialSummable k p).hasSum)
    simpa only [F, radianSignedGapSymbol, Complex.ofReal_one, one_mul] using
      (Complex.hasSum_ofReal.mpr realSeries).mul_right (m p)
  let K := radianWeight (fun _ => 1) f g h
  have K_integrable : Integrable K := by
    have eq : radianTrilinearWeight (fun _ => (1 : ℂ)) f g h = K := by
      funext p
      change (1 : ℂ) * K p = K p
      exact one_mul _
    rw [← eq]
    exact integrable_radianTrilinearWeight_of_bounded _ aestronglyMeasurable_const 1
      (fun p => norm_one.le) f g h
  have integrateTerm (k : ℤ) : Integrable (radianTrilinearWeight (F k) f g h) :=
    integrable_radianTrilinearWeight_of_bounded _ (Fmeas k) (3 * C) (gapBound k) f g h
  have integralLimit : Tendsto (fun J : Finset ℤ => ∫ p, (∑ k ∈ J, F k p) * K p) atTop
      (𝓝 (∫ p, m p * K p)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun p => (9 * (3 * C)) * ‖K p‖)
    · exact Eventually.of_forall (fun J =>
        (J.aestronglyMeasurable_fun_sum (fun k _ => Fmeas k)).mul K_integrable.aestronglyMeasurable)
    · refine Eventually.of_forall fun J => Eventually.of_forall fun p => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (partialBound J p) (norm_nonneg _)
    · exact K_integrable.norm.const_mul _
    · filter_upwards [pointwise] with p hp
      change Tendsto (fun J : Finset ℤ => ∑ k ∈ J, F k p) atTop (𝓝 (m p)) at hp
      exact hp.mul tendsto_const_nhds
  have sum_eq (J : Finset ℤ) : (∑ k ∈ J, radianTrilinearForm (F k) f g h) =
      (tau ^ 8)⁻¹ • ∫ p, (∑ k ∈ J, F k p) * K p := by
    unfold radianTrilinearForm
    rw [← Finset.smul_sum, ← integral_finsetSum J (fun k _ => integrateTerm k)]
    simp only [radianTrilinearWeight, K, Finset.sum_mul]
  change Tendsto (fun J : Finset ℤ => ∑ k ∈ J, radianTrilinearForm (F k) f g h) atTop _
  rw [funext sum_eq]
  exact integralLimit.const_smul ((tau ^ 8)⁻¹ : ℝ)

end AnalysisFormalization.A05
