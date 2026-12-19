module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.AffineOriginalTestComparison
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.GeneralFreezingTestL3

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 12000000

noncomputable section

namespace AnalysisFormalization.A03

open Filter Function MeasureTheory Metric Set AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.RicciSymbol
open scoped ContDiff ENNReal FourierTransform Topology

private theorem compact_base_spatial_partial_uniform_bound (P : ℝ) (ρ : E → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (S : tsupport ρ ⊆ ball (0 : E) P) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ (k : Index → ℤ) (i : Fin 2) (j : Index) (x : E),
      ‖energyPartial j (compactBaseSpatialMode P ρ hρ S k i) x‖ ≤ U * spatialLatticeWeight k := by
  obtain ⟨C,C0,base⟩ := exists_localized_spatial_mode_profile_jet_bound P
  have comp : HasCompactSupport ρ :=
    (isCompact_closedBall (0 : E) P).of_isClosed_subset isClosed_closure (S.trans ball_subset_closedBall)
  let ρ' := comp.toSchwartzMap hρ
  let B := ∑ m ∈ Finset.range 3, (SchwartzMap.seminorm ℝ 0 m) ρ'
  have B0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  have H (j : ℕ) (hj : j ≤ 2) (x : E) : ‖iteratedFDeriv ℝ j ρ x‖ ≤ B := by
    exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ ρ' j x).trans
      (Finset.single_le_sum (fun _ _ => apply_nonneg _ _) (Finset.mem_range.mpr (by omega)))
  refine ⟨C*B,mul_nonneg C0 B0,?_⟩
  intro k i j x
  let f := compactBaseSpatialMode P ρ hρ S k i
  let g := localizedRealSpatialModeProfile P k ρ 0 1 i
  let e : E := EuclideanSpace.single j 1
  have e1 : ‖e‖ = 1 := by simp only [e, EuclideanSpace.single, PiLp.norm_single, norm_one]
  have realSmooth : ContDiff ℝ ∞ g := by
    have eq : g = fun x => (f x).re := by
      funext y
      simp only [f, g, compactBaseSpatialMode, localized_real_spatial_mode_schwartz_apply, Complex.ofReal_re]
    rw [eq]
    exact Complex.reCLM.contDiff.comp f.smooth'
  have normEq : ‖iteratedFDeriv ℝ 1 (f : E → ℂ) x‖ = ‖iteratedFDeriv ℝ 1 g x‖ := by
    have eq : (f : E → ℂ) = Complex.ofRealLI ∘ g := rfl
    rw [eq]
    exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left realSmooth.contDiffAt (by exact_mod_cast le_top)
  have dBound : ‖fderiv ℝ (f : E → ℂ) x e‖ ≤ ‖iteratedFDeriv ℝ 1 (f : E → ℂ) x‖ := by
    have H := (iteratedFDeriv ℝ 1 (f : E → ℂ) x).le_opNorm (fun _ : Fin 1 => e)
    simpa only [iteratedFDeriv_one_apply, e1, Finset.prod_const_one, mul_one] using H
  have jBound := base ρ hρ B B0 H k 0 1 zero_lt_one 1 (by decide) x
  change ‖fderiv ℝ (f : E → ℂ) x e‖ ≤ C*B*spatialLatticeWeight k
  apply dBound.trans
  rw [normEq]
  by_cases hi : i = 0
  · simpa only [g, localizedRealSpatialModeProfile, ite_eq_left hi, inv_one, one_pow, pow_one, mul_one] using jBound.1
  · simpa only [g, localizedRealSpatialModeProfile, ite_eq_right hi, inv_one, one_pow, pow_one, mul_one] using jBound.2

private theorem compact_base_order_one_a_frequency_smooth (a : E → E → ℝ)
    (ha : CompactBaseFrequencyJets (fun x q => (a x q : ℂ)) {ξ | ξ ≠ 0}) (c : E) :
    ContDiffOn ℝ ∞ (a c) {ξ | ξ ≠ 0} :=
  Complex.reCLM.contDiff.fun_comp_contDiffOn (ha.frequencySmooth c)

private theorem compact_base_order_one_frozen_jets (a : E → E → ℝ)
    (ha : CompactBaseFrequencyJets (fun x q => (a x q : ℂ)) {ξ | ξ ≠ 0})
    (M : ℝ) (hM : CompactBaseOrderOneBudget a M) (c : E)
    (n : ℕ) (hn : n ≤ 7) (ξ : E) (hξ : ξ ∈ sphere (0 : E) 1) :
    ‖iteratedFDeriv ℝ n (a c) ξ‖ ≤ M := by
  have hU : IsOpen {ξ : E | ξ ≠ 0} := isClosed_singleton.isOpen_compl
  have nz : ξ ≠ 0 := by
    have h : ‖ξ‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hξ
    exact norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
  have h := Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    ((compact_base_order_one_a_frequency_smooth a ha c).contDiffAt (hU.mem_nhds nz))
    (show (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  exact h.symm.trans_le (hM n hn ξ hξ c).1

/-- Summed commutator constant selected from the common numerical majorants. -/
private theorem uniform_separated_mode_commutator_bound {ι : Type} [Countable ι]
    (D U V : ι → ℝ) (D0 : ∀ i, 0 ≤ D i) (U0 : ∀ i, 0 ≤ U i) (V0 : ∀ i, 0 ≤ V i)
    (S : Summable (fun i => D i * (U i + V i)))
    (F₁ F₂ : ℝ) (F₁0 : 0 ≤ F₁) (F₂0 : 0 ≤ F₂) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧
      ∀ (f : ι → SchwartzMap E ℂ) (b : ι → E → ℝ),
        (∀ i, ContDiffOn ℝ ∞ (b i) {ξ | ξ ≠ 0}) →
        (∀ i (t : ℝ), 0 < t → ∀ ξ, b i (t • ξ) = t * b i ξ) →
        (∀ i, ∀ n : ℕ, n ≤ 7 → ∀ ξ ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ n (b i) ξ‖ ≤ D i) →
        (∀ i x, ‖f i x‖ ≤ U i) →
        (∀ i (j : Index) (x : E), ‖energyPartial j (f i) x‖ ≤ V i) →
      ∀ θ : SchwartzMap E ℂ, patchFourierMoment 1 θ ≤ F₁ → patchFourierMoment 2 θ ≤ F₂ →
        SchwartzOrderZeroJetBound (fun u x => ∑' i, f i x * radianCommutator (b i) θ u x) A A := by
  obtain ⟨K,K0,estimates⟩ := exists_radian_commutator_order_zero_W13
  have τ0 : 0 ≤ tau := by unfold tau; positivity
  let L := max 1 (max K tau)
  have L1 : 1 ≤ L := le_max_left _ _
  have L0 : 0 ≤ L := zero_le_one.trans L1
  have KL : K ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have TL : tau ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  let P := F₁ + tau * F₂
  have P0 : 0 ≤ P := add_nonneg F₁0 (mul_nonneg τ0 F₂0)
  let w (i : ι) := L * (D i * (U i + V i)) * P
  have hw : Summable w := (S.mul_left L).mul_right P
  have w0 (i : ι) : 0 ≤ w i := mul_nonneg (mul_nonneg L0 (mul_nonneg (D0 i) (add_nonneg (U0 i) (V0 i)))) P0
  refine ⟨ENNReal.ofReal (∑' i, w i), ENNReal.ofReal_lt_top, ?_⟩
  intro f b bSmooth hom bJets fBound fJets θ θ1 θ2 u
  let C (i : ι) := radianCommutator (b i) θ u
  let G (i : ι) (x : E) := f i x * C i x
  let p := ENNReal.ofReal 3
  let Y := eLpNorm (u : E → ℂ) p volume
  let X (j : Index) := eLpNorm (energyPartial j u : E → ℂ) p volume
  let M := patchFourierMoment 0 u + ∑ j : Index, patchFourierMoment 0 (energyPartial j u)
  have M0 : 0 ≤ M := add_nonneg (patch_moment_nonneg _ _) (Finset.sum_nonneg fun _ _ => patch_moment_nonneg _ _)
  have uM : patchFourierMoment 0 u ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => patch_moment_nonneg _ _)
  have gM (j : Index) : patchFourierMoment 0 (energyPartial j u) ≤ M :=
    (Finset.single_le_sum (fun k _ => patch_moment_nonneg 0 (energyPartial k u))
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left (patch_moment_nonneg _ _))
  have cp (i : ι) (s v : SchwartzMap E ℂ) := radian_commutator_pointwise_and_coordinate
    (b i) (bSmooth i) (hom i) (D i) (D0 i) (bJets i 1 (by decide)) s v
  have hP₁ : patchFourierMoment 1 θ ≤ P := θ1.trans (le_add_of_nonneg_right (mul_nonneg τ0 F₂0))
  have hP₂ (j : Index) : patchFourierMoment 1 (energyPartial j θ) ≤ tau * F₂ :=
    (patch_fourier_moment_partial 1 j θ).trans (mul_le_mul_of_nonneg_left θ2 τ0)
  have firstP : F₁ ≤ P := le_add_of_nonneg_right (mul_nonneg τ0 F₂0)
  have product (i : ι) (k q r : ℝ) (kL : k ≤ L) (q0 : 0 ≤ q) (qr : q ≤ r) :
      k * D i * q ≤ L * D i * r :=
    mul_le_mul (mul_le_mul_of_nonneg_right kL (D0 i)) qr q0 (mul_nonneg L0 (D0 i))
  have point (i : ι) (s v : SchwartzMap E ℂ) (x : E) (q : ℝ) (q0 : 0 ≤ q)
      (qs : patchFourierMoment 1 s ≤ q) (vM : patchFourierMoment 0 v ≤ M) :
      ‖radianCommutator (b i) s v x‖ ≤ (tau * D i * q) * M :=
    ((cp i s v).1 x).trans (mul_le_mul (mul_le_mul_of_nonneg_left qs (mul_nonneg τ0 (D0 i)))
      vM (patch_moment_nonneg _ _) (mul_nonneg (mul_nonneg τ0 (D0 i)) q0))
  have cv (i : ι) (x : E) :
      ‖C i x‖ ≤ (tau * D i * F₁) * M := point i θ u x F₁ F₁0 θ1 uM
  have dv (i : ι) (j : Index) (x : E) :
      ‖actualCoordinateJet (C i) j x‖ ≤ (tau * D i * P) * M := by
    rw [(cp i θ u).2.2 j |>.2, Pi.add_apply]
    calc
      _ ≤ ‖radianCommutator (b i) (energyPartial j θ) u x‖ + ‖radianCommutator (b i) θ (energyPartial j u) x‖ :=
        norm_add_le _ _
      _ ≤ (tau * D i * (tau * F₂))*M + (tau * D i * F₁)*M :=
        add_le_add (point i (energyPartial j θ) u x (tau*F₂) (mul_nonneg τ0 F₂0) (hP₂ j) uM)
          (point i θ (energyPartial j u) x F₁ F₁0 θ1 (gM j))
      _ = _ := by dsimp only [P]; ring
  have gd (i : ι) : Differentiable ℝ (G i) := (f i).differentiable.mul (cp i θ u).2.1
  have gc (i : ι) (j : Index) : Continuous (actualCoordinateJet (G i) j) := by
    rw [actual_coordinate_jet_schwartz_mul (f i) (C i) (cp i θ u).2.1]
    exact ((energyPartial j (f i)).continuous.mul (cp i θ u).2.1.continuous).add
      ((f i).continuous.mul ((cp i θ u).2.2 j).1)
  have bounds (i : ι) (x : E) : ‖G i x‖ ≤ w i * M := by
    change ‖f i x * C i x‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ U i * ((tau * D i * F₁) * M) := mul_le_mul (fBound i x) (cv i x) (norm_nonneg _) (U0 i)
      _ ≤ (U i + V i) * ((L * D i * P) * M) :=
        mul_le_mul (le_add_of_nonneg_right (V0 i))
          (mul_le_mul_of_nonneg_right (product i tau F₁ P TL F₁0 firstP) M0)
          (mul_nonneg (mul_nonneg (mul_nonneg τ0 (D0 i)) F₁0) M0) (add_nonneg (U0 i) (V0 i))
      _ = _ := by dsimp only [w]; ring
  have jbound (i : ι) (j : Index) (x : E) : ‖actualCoordinateJet (G i) j x‖ ≤ w i * M := by
    rw [actual_coordinate_jet_schwartz_mul (f i) (C i) (cp i θ u).2.1]
    calc
      _ ≤ V i * ((tau * D i * F₁)*M) + U i * ((tau * D i * P)*M) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul (fJets i j x) (cv i x) (norm_nonneg _) (V0 i))
          (mul_le_mul (fBound i x) (dv i j x) (norm_nonneg _) (U0 i))
      _ ≤ V i * ((L * D i * P)*M) + U i * ((L * D i * P)*M) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (product i tau F₁ P TL F₁0 firstP) M0) (V0 i))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (product i tau P P TL P0 le_rfl) M0) (U0 i))
      _ = _ := by dsimp only [w]; ring
  have el (i : ι) :=
    schwartz_order_zero_jet_bound_output_product (f i) (radianCommutator (b i) θ) _ _
      (ENNReal.ofReal (U i)) (ENNReal.ofReal (V i)) (estimates (b i) (bSmooth i) (hom i) (D i) (D0 i) (bJets i) θ)
      (by
        rw [eLpNorm_exponent_top (f i).continuous.aestronglyMeasurable]
        exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (fBound i)))
      (fun j => by
        rw [eLpNorm_exponent_top (energyPartial j (f i)).continuous.aestronglyMeasurable]
        exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (fJets i j)))
  have coeff0 (i : ι) : ENNReal.ofReal (U i) * ENNReal.ofReal (K*D i*patchFourierMoment 1 θ) ≤ ENNReal.ofReal (w i) := by
    rw [← ENNReal.ofReal_mul (U0 i)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (U i + V i) * (L * D i * P) :=
        mul_le_mul (le_add_of_nonneg_right (V0 i))
          (product i K _ P KL (patch_moment_nonneg _ _) hP₁)
          (mul_nonneg (mul_nonneg K0 (D0 i)) (patch_moment_nonneg _ _))
          (add_nonneg (U0 i) (V0 i))
      _ = _ := by dsimp only [w]; ring
  have coeff1 (i : ι) : ENNReal.ofReal (V i) * ENNReal.ofReal (K*D i*patchFourierMoment 1 θ) +
      ENNReal.ofReal (U i) * ENNReal.ofReal (K*D i*tau*patchFourierMoment 2 θ) ≤ ENNReal.ofReal (w i) := by
    rw [← ENNReal.ofReal_mul (V0 i), ← ENNReal.ofReal_mul (U0 i), ← ENNReal.ofReal_add
      (mul_nonneg (V0 i) (mul_nonneg (mul_nonneg K0 (D0 i)) (patch_moment_nonneg _ _)))
      (mul_nonneg (U0 i) (mul_nonneg (mul_nonneg (mul_nonneg K0 (D0 i)) τ0) (patch_moment_nonneg _ _)))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ V i * (L*D i*P) + U i * (L*D i*P) := by
        have m : tau * patchFourierMoment 2 θ ≤ P :=
          (mul_le_mul_of_nonneg_left θ2 τ0).trans (le_add_of_nonneg_left F₁0)
        rw [mul_assoc (K * D i) tau]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (product i K _ P KL (patch_moment_nonneg _ _) hP₁) (V0 i))
          (mul_le_mul_of_nonneg_left (product i K _ P KL (mul_nonneg τ0 (patch_moment_nonneg _ _)) m) (U0 i))
      _ = _ := by dsimp only [w]; ring
  exact summed_order_zero_coordinate_L3 G gd gc w hw w0 M M0 bounds jbound
    Y (u.memLp p volume).eLpNorm_lt_top X (fun j => ((energyPartial j u).memLp p volume).eLpNorm_lt_top)
    (fun i => ⟨(el i u).1,(el i u).2.1.trans (mul_le_mul_of_nonneg_right (coeff0 i) (by positivity))⟩)
    (fun i j => by
      have h := (el i u).2.2.2 j
      refine ⟨h.1,h.2.trans ?_⟩
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (coeff0 i) (by positivity))
        (mul_le_mul_of_nonneg_right (coeff1 i) (by positivity)))

private theorem uniform_compact_principal_commutator_bound (P R : ℝ) (hP : 0 < P) (hRP : R < P)
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hS : tsupport ρ ⊆ ball (0 : E) P)
    (ρone : ∀ x ∈ closedBall (0 : E) R, ρ x = 1)
    (M : ℝ) (M0 : 0 ≤ M)
    (F₁ F₂ : ℝ) (F₁0 : 0 ≤ F₁) (F₂0 : 0 ≤ F₂) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧
      ∀ (a : E → E → ℝ),
        (∀ x ξ, x ∉ closedBall (0 : E) R → a x ξ = 0) →
        CompactBaseFrequencyJets (fun x ξ => (a x ξ : ℂ)) {ξ | ξ ≠ 0} →
        (∀ t : ℝ, 0 < t → ∀ x ξ, a x (t • ξ) = t * a x ξ) →
        CompactBaseOrderOneBudget a M →
      ∀ θ : SchwartzMap E ℂ, patchFourierMoment 1 θ ≤ F₁ → patchFourierMoment 2 θ ≤ F₂ →
        SchwartzOrderZeroJetBound (compactPrincipalLeftCommutator a θ) A A := by
  let I := (Index → ℤ) × Fin 2
  let f (i : I) := compactBaseSpatialMode P ρ hρ hS i.1 i.2
  let Q := max 1 ((3 / spatialModeRate P)^8) * M
  let D (i : I) := Q / spatialLatticeWeight i.1 ^ 8
  obtain ⟨U,U0,hU⟩ := compact_base_spatial_mode_uniform_bound P ρ hρ hS
  obtain ⟨V,V0,hV⟩ := compact_base_spatial_partial_uniform_bound P ρ hρ hS
  let V' (i : I) := V * spatialLatticeWeight i.1
  have V'0 (i : I) : 0 ≤ V' i := mul_nonneg V0 (by unfold spatialLatticeWeight; positivity)
  have sb (k : Index → ℤ) : 1 ≤ spatialLatticeWeight k := le_add_of_nonneg_right (norm_nonneg _)
  have D0 (i : I) : 0 ≤ D i :=
    div_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _)) M0)
      (pow_nonneg (zero_le_one.trans (sb i.1)) _)
  have H : Summable (fun i : I => D i * (U + V' i)) := by
    have Q0 : 0 ≤ Q := mul_nonneg (zero_le_one.trans (le_max_left _ _)) M0
    have S₁ : Summable (fun i : I => spatialLatticeWeight i.1 ^ 1 / spatialLatticeWeight i.1 ^ 8) := by
      apply (summable_prod_of_nonneg (fun i : I => div_nonneg (pow_nonneg (zero_le_one.trans (sb i.1)) _)
        (pow_nonneg (zero_le_one.trans (sb i.1)) _))).mpr
      refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
      simp only [tsum_fintype, Fin.sum_univ_two, ← two_mul]
      exact (summable_spatial_lattice_weighted_decay 8 1 (by decide) (by decide)).mul_left 2
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (D0 i) (add_nonneg U0 (V'0 i))) _ (S₁.mul_left ((U+V)*Q))
    intro i
    have step : U + V' i ≤ (U+V)*spatialLatticeWeight i.1 := by
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right U0 (sb i.1)) le_rfl
    apply (mul_le_mul_of_nonneg_left step (D0 i)).trans_eq
    simp only [D, pow_one, div_eq_mul_inv]
    ring
  obtain ⟨A,Afin,modeBound⟩ := uniform_separated_mode_commutator_bound
    D (fun _ => U) V' D0 (fun _ => U0) V'0 H F₁ F₂ F₁0 F₂0
  refine ⟨A, Afin, ?_⟩
  intro a support ha hom hM θ θ1 θ2
  let b (i : I) := compactBaseRealMode P a i.1 i.2
  obtain ⟨DS,J,rec⟩ := compact_base_order_one_series_data P R hP hRP ρ hρ hS ρone a support ha hom M M0 hM
  have bSm (i : I) : ContDiffOn ℝ ∞ (b i) {ξ | ξ ≠ 0} := (J i).2.1
  have eq : compactPrincipalLeftCommutator a θ = fun u x => ∑' i, f i x * radianCommutator (b i) θ u x := by
    funext u x
    exact radian_left_quantization_separated_commutator a f b
      (fun i => measurable_of_continuousOn_compl_singleton 0 (bSm i).continuousOn)
      D D0 DS (fun i => (J i).2.2.2.2) U U0 (fun i => hU i.1 i.2)
      (fun x ξ _ => rec x ξ) θ u x
  rw [eq]
  exact modeBound f b bSm (fun i => (J i).2.2.1) (fun i => (J i).2.2.2.1)
    (fun i => hU i.1 i.2) (fun i j x => hV i.1 i.2 j x) θ θ1 θ2

private theorem uniform_localized_frozen_commutator_bound (P R : ℝ) (hP : 0 < P) (hRP : R < P)
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hS : tsupport ρ ⊆ ball (0 : E) P)
    (ρone : ∀ x ∈ closedBall (0 : E) R, ρ x = 1)
    (M : ℝ) (M0 : 0 ≤ M)
    (F₁ F₂ : ℝ) (F₁0 : 0 ≤ F₁) (F₂0 : 0 ≤ F₂)
    (Pθ Tθ : ℝ≥0∞) (Pfin : Pθ < ⊤) (Tfin : Tθ < ⊤) :
    ∃ A B : ℝ≥0∞, A < ⊤ ∧ B < ⊤ ∧
      ∀ (a : E → E → ℝ),
        (∀ x ξ, x ∉ closedBall (0 : E) R → a x ξ = 0) →
        CompactBaseFrequencyJets (fun x ξ => (a x ξ : ℂ)) {ξ | ξ ≠ 0} →
        (∀ t : ℝ, 0 < t → ∀ x ξ, a x (t • ξ) = t * a x ξ) →
        CompactBaseOrderOneBudget a M →
      ∀ (c : E) (θ : SchwartzMap E ℂ), patchFourierMoment 1 θ ≤ F₁ → patchFourierMoment 2 θ ≤ F₂ →
        eLpNorm (θ : E → ℂ) ⊤ volume ≤ Pθ →
        (∀ j : Index, eLpNorm (energyPartial j θ : E → ℂ) ⊤ volume ≤ Tθ) →
          SchwartzOrderZeroJetBound (localizedFrozenLeftCommutator a c θ) A B := by
  obtain ⟨A, Afin, base⟩ :=
    uniform_compact_principal_commutator_bound P R hP hRP ρ hρ hS ρone M M0
      F₁ F₂ F₁0 F₂0
  obtain ⟨K,K0,frozen⟩ := exists_radian_commutator_order_zero_W13
  have τ0 : 0 ≤ tau := by unfold tau; positivity
  let A₀ := ENNReal.ofReal (K*M*F₁)
  let B₀ := ENNReal.ofReal (K*M*tau*F₂)
  refine ⟨Pθ*(A+A₀), Tθ*(A+A₀)+Pθ*(A+B₀), ?_, ?_, ?_⟩
  · exact ENNReal.mul_lt_top Pfin (ENNReal.add_lt_top.mpr ⟨Afin,ENNReal.ofReal_lt_top⟩)
  · exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top Tfin (ENNReal.add_lt_top.mpr ⟨Afin,ENNReal.ofReal_lt_top⟩),
        ENNReal.mul_lt_top Pfin (ENNReal.add_lt_top.mpr ⟨Afin,ENNReal.ofReal_lt_top⟩)⟩
  intro a support ha hom hM c θ θ1 θ2 cutoff cutoffJet
  have ha' := compact_base_order_one_a_frequency_smooth a ha c
  have aJet := compact_base_order_one_frozen_jets a ha M hM c
  have r0 := frozen (a c) ha' (fun t ht => hom t ht c) M M0 aJet θ
  have a0 := schwartz_order_zero_jet_bound_mono (radianCommutator (a c) θ) _ _ A₀ B₀ r0
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left θ1 (mul_nonneg K0 M0)))
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left θ2 (mul_nonneg (mul_nonneg K0 M0) τ0)))
  let Act := compactPrincipalLeftCommutator a θ
  have bSub := schwartz_order_zero_jet_bound_sub Act (radianCommutator (a c) θ) A A A₀ B₀
    (base a support ha hom hM θ θ1 θ2) a0
  have out := schwartz_order_zero_jet_bound_output_product θ _ _ _ Pθ Tθ bSub cutoff cutoffJet
  have eq : localizedFrozenLeftCommutator a c θ =
      fun u x => θ x * (Act u x - radianCommutator (a c) θ u x) := rfl
  rw [eq]
  exact out

/-- At a fixed affine scale, the numerical order-zero bounds and the principal
symbol budget determine one comparison constant for every represented test. -/
theorem exists_affine_original_test_comparison_W13_uniform (P Rb : ℝ) (hP : 0 < P) (hRP : Rb < P)
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hS : tsupport ρ ⊆ ball (0 : E) P)
    (ρone : ∀ x ∈ closedBall (0 : E) Rb, ρ x = 1)
    (M : ℝ) (M0 : 0 ≤ M) (A D : ℝ≥0∞) (Afin : A < ⊤) (Dfin : D < ⊤)
    (cut add : SchwartzMap E ℂ) (hcut : ∀ ξ, ((cut ξ).re : ℂ) = cut ξ)
    (hadd : ∀ ξ, ((add ξ).re : ℂ) = add ξ)
    (Θ : SchwartzMap E ℂ) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∃ Bℓ : ℝ≥0∞, Bℓ < ⊤ ∧
      ∀ (a : E → E → ℝ),
        (∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0) →
        CompactBaseFrequencyJets (fun x ξ => (a x ξ : ℂ)) {ξ | ξ ≠ 0} →
        (∀ t : ℝ, 0 < t → ∀ x ξ, a x (t • ξ) = t * a x ξ) →
        CompactBaseOrderOneBudget a M →
      ∀ (B R : SchwartzMap E ℂ → E → ℂ),
        (∀ u, B u = radianLeftQuantization (fun y ξ => (a y ξ : ℂ)) u + R u) →
        SchwartzOrderZeroJetBound R A D →
      ∀ θ : E → SchwartzMap E ℂ, (∀ c x, θ c x = Θ (ℓ⁻¹ • (x-c))) →
      ∀ c : E,
      SchwartzOrderZeroJetBound (fun u => (-Complex.I) •
        (sandwichedScalarTest (θ c) (fun v => B v - radianAction (fixedInfraredSymbol cut add (a c)) v) u -
          radianLeftQuantization (localizedFrozenPrincipalSymbol a c (θ c)) u)) Bℓ Bℓ := by
  let Pθ := ENNReal.ofReal ((SchwartzMap.seminorm ℝ 0 0) Θ)
  let Tθ := ENNReal.ofReal (ℓ⁻¹ * ∑ j : Index, (SchwartzMap.seminorm ℝ 0 0) (energyPartial j Θ))
  let F₁ := (ℓ ^ 1)⁻¹ * patchFourierMoment 1 Θ
  let F₂ := (ℓ ^ 2)⁻¹ * patchFourierMoment 2 Θ
  have nonneg (n : ℕ) : 0 ≤ (ℓ ^ n)⁻¹ * patchFourierMoment n Θ :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg hℓ.le _)) (patch_moment_nonneg _ _)
  have Pfin : Pθ < ⊤ := ENNReal.ofReal_lt_top
  have Tfin : Tθ < ⊤ := ENNReal.ofReal_lt_top
  obtain ⟨C,F,Cfin,Ffin,com⟩ := uniform_localized_frozen_commutator_bound P Rb hP hRP ρ hρ hS
    ρone M M0 F₁ F₂ (nonneg 1) (nonneg 2) Pθ Tθ Pfin Tfin
  obtain ⟨A₀,A₀fin,ir⟩ := exists_frozen_fixed_infrared_difference_W13 cut add hcut hadd M M0
  let U := Pθ^2*(A+A₀)+C
  let V := 2*Pθ*Tθ*(A+A₀)+Pθ^2*(D+0)+F
  have sums : A + A₀ < ⊤ := ENNReal.add_lt_top.mpr ⟨Afin,A₀fin⟩
  have p2 : Pθ^2 < ⊤ := ENNReal.pow_lt_top Pfin
  have Uf : U < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top p2 sums,Cfin⟩
  have Vf : V < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) Pfin) Tfin) sums,
      ENNReal.mul_lt_top p2 (by simpa only [add_zero] using Dfin)⟩,Ffin⟩
  refine ⟨max U V, max_lt Uf Vf, ?_⟩
  intro a support ha hom hM B R original correction θ θshape c
  let B₀ (y : E) := radianAction (fixedInfraredSymbol cut add (a y))
  obtain ⟨_, _, θB⟩ := affine_test_cutoff_uniform_budgets Θ θ ℓ hℓ θshape
  let R₀ (c : E) (u : SchwartzMap E ℂ) := B₀ c u - radianAction (a c) u
  have B₀eq (c : E) (_ : c ∈ (univ : Set E)) (u : SchwartzMap E ℂ) :
      B₀ c u = radianAction (a c) u + R₀ c u := by
    simp [R₀, add_comm (radianAction (a c) u), sub_add_cancel]
  have R₀B (c : E) (_ : c ∈ (univ : Set E)) : SchwartzOrderZeroJetBound (R₀ c) A₀ 0 :=
    ir (a c) (compact_base_order_one_a_frequency_smooth a ha c) (fun t ht => hom t ht c)
      (fun n hn => compact_base_order_one_frozen_jets a ha M hM c n (hn.trans (by decide)))
  have commutator (c : E) (_ : c ∈ (univ : Set E)) : SchwartzOrderZeroJetBound (localizedFrozenLeftCommutator a c (θ c)) C F :=
    com a support ha hom hM c (θ c) (le_of_eq ((θB c).2.2 1)) (le_of_eq ((θB c).2.2 2)) (θB c).1 (θB c).2.1
  have h := sandwiched_original_test_comparison_W13 a (compact_base_order_one_a_frequency_smooth a ha) hom
    univ θ B B₀ R R₀ original B₀eq A D A₀ 0 C F Pθ Tθ
    (fun c _ => (θB c).1) (fun c _ => (θB c).2.1) correction R₀B commutator
  exact schwartz_order_zero_jet_bound_mono _ U V _ _ (h c (mem_univ c)) (le_max_left _ _) (le_max_right _ _)

namespace CompactScalarWeylTest

private def leftPrincipalAction (a : E → E → ℝ) : SchwartzMap E ℂ → E → ℂ :=
  radianLeftQuantization (fun x ξ => (a x ξ : ℂ))

private theorem uniform_left_principal_gradient_bound
    (P R : ℝ) (hP : 0 < P) (hRP : R < P)
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hS : tsupport ρ ⊆ ball (0 : E) P)
    (hOne : ∀ x ∈ closedBall (0 : E) R, ρ x = 1)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧
      ∀ (a : E → E → ℝ),
        (∀ x ξ, x ∉ closedBall (0 : E) R → a x ξ = 0) →
        CompactBaseFrequencyJets (fun x ξ => (a x ξ : ℂ)) {ξ | ξ ≠ 0} →
        (∀ t : ℝ, 0 < t → ∀ x ξ, a x (t • ξ) = t * a x ξ) →
        CompactBaseOrderOneBudget a M →
        (∀ u, Continuous (leftPrincipalAction a u)) →
      ∀ u : SchwartzMap E ℂ,
      MemLp (leftPrincipalAction a u) (ENNReal.ofReal 3) volume ∧
      eLpNorm (leftPrincipalAction a u) (ENNReal.ofReal 3) volume ≤ K * energyGradientNorm u := by
  obtain ⟨J, hJ, multiplier⟩ := radian_degree_one_gradient_sphere_bound 3 (by norm_num)
  let I := (Index → ℤ) × Fin 2
  let f (i : I) := compactBaseSpatialMode P ρ hρ hS i.1 i.2
  let D (i : I) := max 1 ((3 / spatialModeRate P)^8) * M / spatialLatticeWeight i.1 ^ 8
  obtain ⟨U, hU, uniform⟩ := compact_base_spatial_mode_uniform_bound P ρ hρ hS
  let w (i : I) := U * D i
  refine ⟨ENNReal.ofReal (∑' i, w i) * J, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ, ?_⟩
  intro a hSupport hA hHom principal continuousLeft u
  let b (i : I) := compactBaseRealMode P a i.1 i.2
  obtain ⟨Ds, modes, reconstruction⟩ := compact_base_order_one_series_data P R hP hRP ρ hρ
    hS hOne a hSupport hA hHom M hM principal
  have hD (i : I) : 0 ≤ D i := (modes i).1
  have bM (i : I) : Measurable (b i) :=
    measurable_of_continuousOn_compl_singleton 0 (modes i).2.1.continuousOn
  have growth (i : I) (ξ : E) : ‖b i ξ‖ ≤ D i * (1 + ‖ξ‖) :=
    ((modes i).2.2.2.2 ξ).trans (mul_le_mul_of_nonneg_left (by linarith) (hD i))
  have w0 (i : I) : 0 ≤ w i := mul_nonneg hU (hD i)
  have wsum : Summable w := Ds.mul_left U
  let p := ENNReal.ofReal 3
  let F := SchwartzMap.fourierTransformCLM ℂ u
  let W (ξ : E) := (1 + tau * ‖ξ‖) * ‖F ξ‖
  let G (i : I) (x : E) := f i x * radianAction (b i) u x
  have hTau : 0 ≤ tau := by unfold tau; positivity
  have WI : Integrable W volume := by
    have h := F.integrable.norm.add ((F.integrable_pow_mul volume 1).const_mul tau)
    apply h.congr
    filter_upwards with ξ
    change ‖F ξ‖ + tau * (‖ξ‖ ^ 1 * ‖F ξ‖) = W ξ
    rw [pow_one]
    dsimp only [W]
    ring
  have gMajor (i : I) (x : E) : ‖radianAction (b i) u x‖ ≤ D i * ∫ ξ, W ξ := by
    rw [radian_action_fourier_integral]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (WI.const_mul (D i)) ?_).trans_eq
      (integral_const_mul _ _)
    filter_upwards with ξ
    simp only [norm_mul, patch_fourier_phase_norm, one_mul, Complex.norm_real, W]
    have h := growth i (tau • ξ)
    rw [norm_smul, Real.norm_of_nonneg hTau] at h
    rw [show 𝓕 (u : E → ℂ) ξ = F ξ from rfl]
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (by ring)
  have major (i : I) (x : E) : ‖G i x‖ ≤ w i * ∫ ξ, W ξ := by
    rw [show ‖G i x‖ = ‖f i x‖ * ‖radianAction (b i) u x‖ by simp [G]]
    exact (mul_le_mul (uniform i.1 i.2 x) (gMajor i x) (norm_nonneg _) hU).trans_eq (by dsimp only [w]; ring)
  have sum (x : E) : leftPrincipalAction a u x = ∑' i, G i x := by
    rw [leftPrincipalAction, radian_left_quantization_separated_sum _ f b bM D hD Ds growth
      U hU (fun i => uniform i.1 i.2) (fun x ξ _ => reconstruction x ξ)]
    apply tsum_congr
    intro i
    exact separated_radian_quantization_left _ (bM i) (slanted_radian_symbol_growth 0 _ (D i) (hD i) (growth i)) _ _ _
  have modeLp (i : I) : MemLp (G i) p volume ∧ eLpNorm (G i) p volume ≤
      ENNReal.ofReal (w i) * (J * energyGradientNorm u) := by
    obtain ⟨Lp, bound⟩ := multiplier (b i) (modes i).2.1 (modes i).2.2.1 (D i) (hD i)
      (fun n hn => (modes i).2.2.2.1 n (hn.trans (by decide))) u
    have sup : eLpNorm (f i : E → ℂ) ⊤ volume ≤ ENNReal.ofReal U := by
      rw [eLpNorm_exponent_top (f i).continuous.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (uniform i.1 i.2))
    have hf : MemLp (f i : E → ℂ) ⊤ volume := (f i).memLp ⊤ volume
    have hG : MemLp (G i) p volume := by
      change MemLp ((f i : E → ℂ) • radianAction (b i) u) p volume
      exact hf.smul Lp
    refine ⟨hG, ?_⟩
    exact calc
      _ ≤ eLpNorm (f i : E → ℂ) ⊤ volume * eLpNorm (radianAction (b i) u) p volume :=
        eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (f := radianAction (b i) u) p
          (f i).continuous.aestronglyMeasurable
      _ ≤ ENNReal.ofReal U * (J * ENNReal.ofReal (D i) * energyGradientNorm u) := mul_le_mul sup bound (by positivity) (by positivity)
      _ = _ := by rw [show w i = U * D i from rfl, ENNReal.ofReal_mul hU]; ring
  obtain ⟨hMem,hBound⟩ := patch_summed_L3_bound G _ (continuousLeft u) sum w wsum w0 (∫ ξ, W ξ) major
    (J * energyGradientNorm u) (ENNReal.mul_lt_top hJ (energyGradientNorm_lt_top u)) modeLp
  exact ⟨hMem, hBound.trans_eq (by ring)⟩

/-- The full action has a uniform value bound over all symbols with the common
order-one budget and all represented tests with the prescribed order-zero gap. -/
theorem exists_action_value_L3_bound_of_left_gap_uniform
    (P R : ℝ) (hP : 0 < P) (hRP : R < P)
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hS : tsupport ρ ⊆ ball (0 : E) P)
    (hOne : ∀ x ∈ closedBall (0 : E) R, ρ x = 1)
    (M : ℝ) (hM : 0 ≤ M) (D : ℝ≥0∞) (hD : D < ⊤) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧
      ∀ (a : E → E → ℝ),
        (∀ x ξ, x ∉ closedBall (0 : E) R → a x ξ = 0) →
        CompactBaseFrequencyJets (fun x ξ => (a x ξ : ℂ)) {ξ | ξ ≠ 0} →
        (∀ t : ℝ, 0 < t → ∀ x ξ, a x (t • ξ) = t * a x ξ) →
        CompactBaseOrderOneBudget a M →
      ∀ B : SchwartzMap E ℂ → SchwartzMap E ℂ,
      SchwartzOrderZeroJetBound (fun u => (B u : E → ℂ) -
        radianLeftQuantization (fun x ξ => (a x ξ : ℂ)) u) D D →
      ∀ u : SchwartzMap E ℂ,
      eLpNorm (B u : E → ℂ) (ENNReal.ofReal 3) volume ≤
        K * (energyGradientNorm u + eLpNorm (u : E → ℂ) (ENNReal.ofReal 3) volume) := by
  obtain ⟨K,hK,estimate⟩ := uniform_left_principal_gradient_bound P R hP hRP ρ hρ hS hOne M hM
  refine ⟨K + D, ENNReal.add_lt_top.mpr ⟨hK,hD⟩, ?_⟩
  intro a hSupport hA hHom principal B gap u
  let Q (u : SchwartzMap E ℂ) := (B u : E → ℂ) - leftPrincipalAction a u
  have left_eq (u : SchwartzMap E ℂ) : leftPrincipalAction a u = (B u : E → ℂ) - Q u := by
    dsimp only [Q]
    rw [sub_sub_cancel]
  have hContinuous (u : SchwartzMap E ℂ) : Continuous (leftPrincipalAction a u) := by
    rw [left_eq u]
    exact (B u).continuous.sub (gap u).2.2.1.continuous
  have hPrincipal := estimate a hSupport hA hHom principal hContinuous
  let p := ENNReal.ofReal 3
  have full_eq : (B u : E → ℂ) = leftPrincipalAction a u + Q u := by
    rw [left_eq u, sub_add_cancel]
  rw [full_eq]
  calc
    _ ≤ eLpNorm (leftPrincipalAction a u) p volume + eLpNorm (Q u) p volume :=
      eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 3)
    _ ≤ K * energyGradientNorm u + D * eLpNorm (u : E → ℂ) p volume := add_le_add (hPrincipal u).2 (gap u).2.1
    _ ≤ (K + D) * (energyGradientNorm u + eLpNorm (u : E → ℂ) p volume) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_self_add) (by positivity))
        (mul_le_mul_of_nonneg_right (le_add_self) (by positivity))

end CompactScalarWeylTest

end AnalysisFormalization.A03
