module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformClassicalOrderZero

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace AnalysisFormalization.A03

open Filter Function MeasureTheory Metric Set AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.RicciSymbol
open scoped ContDiff ENNReal FourierTransform Topology

private def orderZeroBaseMoments (f : SchwartzMap E ℂ) : ℝ :=
  patchFourierMoment 0 f + patchFourierMoment 1 f

private def orderZeroBaseFirstJetMoments (f : SchwartzMap E ℂ) : ℝ :=
  tau * (patchFourierMoment 1 f + patchFourierMoment 2 f)

private theorem base_moments_nonneg (f : SchwartzMap E ℂ) : 0 ≤ orderZeroBaseMoments f :=
  add_nonneg (patch_moment_nonneg _ _) (patch_moment_nonneg _ _)

private theorem base_jet_moments_nonneg (f : SchwartzMap E ℂ) : 0 ≤ orderZeroBaseFirstJetMoments f :=
  mul_nonneg (by unfold tau; positivity) (add_nonneg (patch_moment_nonneg _ _) (patch_moment_nonneg _ _))

private theorem compact_kernel_dx_zero_outside (K : E → E → ℂ)
    (smooth : ContDiff ℝ 1 (Function.uncurry K)) (R : ℝ)
    (support : ∀ x y, x ∉ closedBall (0 : E) R ∨ y ∉ closedBall (0 : E) R → K x y = 0)
    (x y : E) (outside : x ∉ closedBall (0 : E) R ∨ y ∉ closedBall (0 : E) R) :
    compactKernelDx K x y = 0 := by
  have hk : HasFDerivAt (Function.uncurry K) (fderiv ℝ (Function.uncurry K) (x, y)) (x, y) :=
    (smooth.differentiable (by norm_num) (x, y)).hasFDerivAt
  have hPair : HasFDerivAt (fun s : E => (s, y)) (ContinuousLinearMap.inl ℝ E E) x :=
    hasFDerivAt_prodMk_left x y
  have hd : HasFDerivAt (fun s : E => K s y) (compactKernelDx K x y) x := by
    change HasFDerivAt (Function.uncurry K ∘ fun s : E => (s, y))
      ((fderiv ℝ (Function.uncurry K) (x, y)).comp (ContinuousLinearMap.inl ℝ E E)) x
    exact hk.comp x hPair
  rw [← hd.fderiv]
  apply fderiv_of_notMem_tsupport
  rcases outside with hx | hy
  · have sub : tsupport (fun s => K s y) ⊆ closedBall (0 : E) R := by
      apply closure_minimal _ isClosed_closedBall
      intro s hs
      by_contra bad
      exact hs (support s y (.inl bad))
    exact fun h => hx (sub h)
  · have eq : (fun s => K s y) = 0 := funext fun s => support s y (.inr hy)
    rw [eq, tsupport]
    simp [Function.support]

private theorem left_symbol_growth_add (r s : E → E → ℂ)
    (hr : RadianLeftSymbolGrowth r) (hs : RadianLeftSymbolGrowth s) :
    RadianLeftSymbolGrowth (fun x ξ => r x ξ + s x ξ) := by
  intro x
  obtain ⟨rm,A,A0,ra⟩ := hr x
  obtain ⟨sm,B,B0,sa⟩ := hs x
  refine ⟨rm.add sm,A+B,add_nonneg A0 B0,fun ξ => ?_⟩
  apply (norm_add_le _ _).trans
  rw [add_mul]
  exact add_le_add (ra ξ) (sa ξ)

/-- Joint value and first-derivative bound on the actual smoothing kernel. -/
def CompactKernelC1Budget (K : E → E → ℂ) (M : ℝ) : Prop :=
  ∀ x y, ‖K x y‖ ≤ M ∧ ‖fderiv ℝ (uncurry K) (x,y)‖ ≤ M

/-- The support radius and the given kernel budget select one constant
before the compact kernel itself is supplied. -/
theorem exists_compact_kernel_order_zero_jet_bound_uniform (R M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ K : E → E → ℂ,
      ContDiff ℝ 1 (uncurry K) →
      (∀ x y, x ∉ closedBall (0 : E) R ∨ y ∉ closedBall (0 : E) R → K x y = 0) →
      CompactKernelC1Budget K M → SchwartzOrderZeroJetBound (compactKernelAction K) C C := by
  let A := max M (M * ‖ContinuousLinearMap.inl ℝ E E‖)
  have A0 : 0 ≤ A := hM.trans (le_max_left _ _)
  let bump : ContDiffBump (0 : E) :=
    ⟨max 1 R, max 1 R + 1, lt_of_lt_of_le zero_lt_one (le_max_left _ _), by linarith⟩
  let ρf (x : E) := ((bump x : ℝ) : ℂ)
  have ρsupport : HasCompactSupport ρf := bump.hasCompactSupport.comp_left Complex.ofReal_zero
  let ρ := ρsupport.toSchwartzMap (Complex.ofRealCLM.contDiff.comp bump.contDiff)
  have ρone (x : E) (hx : x ∈ closedBall (0 : E) R) : ‖ρ x‖ = 1 := by
    have mem : x ∈ closedBall (0 : E) bump.rIn :=
      (closedBall_subset_closedBall (le_max_right 1 R)) hx
    change ‖((bump x : ℝ) : ℂ)‖ = 1
    simp [bump.one_of_mem_closedBall mem]
  let C := ENNReal.ofReal A * eLpNorm (ρ : E → ℂ) (ENNReal.ofReal (3 / 2)) volume *
    eLpNorm (ρ : E → ℂ) (ENNReal.ofReal 3) volume
  have Cf : C < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ρ.memLp _ volume).eLpNorm_lt_top)
    (ρ.memLp _ volume).eLpNorm_lt_top
  refine ⟨C, Cf, ?_⟩
  intro K smooth support bound
  have weighted (x y : E) : ‖K x y‖ ≤ A * ‖ρ x‖ * ‖ρ y‖ ∧
      ‖compactKernelDx K x y‖ ≤ A * ‖ρ x‖ * ‖ρ y‖ := by
    by_cases both : x ∈ closedBall (0 : E) R ∧ y ∈ closedBall (0 : E) R
    · rw [ρone x both.1, ρone y both.2, mul_one, mul_one]
      refine ⟨(bound x y).1.trans (le_max_left _ _), ?_⟩
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_right (bound x y).2 (norm_nonneg _)).trans (le_max_right _ _))
    · have outside : x ∉ closedBall (0 : E) R ∨ y ∉ closedBall (0 : E) R := not_and_or.mp both
      rw [support x y outside, compact_kernel_dx_zero_outside K smooth R support x y outside,
        norm_zero, norm_zero]
      exact ⟨by positivity, by positivity⟩
  intro u
  obtain ⟨hu, hv, hd, hj⟩ := compact_weighted_kernel_action_W13 K smooth ρ A A0 weighted u
  exact ⟨hu, hv, hd, fun j => ⟨(hj j).1, (hj j).2.trans (le_add_of_nonneg_left bot_le)⟩⟩

private theorem weighted_radian_mode_sum_uniform {ι : Type} [Countable ι]
    (f : ι → SchwartzMap E ℂ) (D : ι → ℝ) (D0 : ∀ i, 0 ≤ D i)
    (mass : ∀ r : ℕ, r ≤ 2 → Summable (fun i => D i * patchFourierMoment r (f i))) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ m : ι → E × E → ℝ,
      (∀ i, Measurable (m i)) →
      (∀ i η ξ, ‖m i (η,ξ)‖ ≤ D i * (1+‖η‖)) →
      (∀ i (η : E) (u : SchwartzMap E ℂ),
        MemLp (radianAction (fun ξ => m i (η,ξ)) u) (ENNReal.ofReal 3) volume ∧
        eLpNorm (radianAction (fun ξ => m i (η,ξ)) u) (ENNReal.ofReal 3) volume ≤
          ENNReal.ofReal (D i*(1+‖η‖)) * eLpNorm (u : E → ℂ) (ENNReal.ofReal 3) volume) →
      SchwartzOrderZeroJetBound (fun u x => ∑' i, radianFourierAverage (m i) (f i) u x) A A := by
  let q0 (i : ι) := D i * orderZeroBaseMoments (f i)
  let q1 (i : ι) := D i * orderZeroBaseFirstJetMoments (f i)
  have q00 (i : ι) : 0 ≤ q0 i := mul_nonneg (D0 i) (base_moments_nonneg _)
  have q10 (i : ι) : 0 ≤ q1 i := mul_nonneg (D0 i) (base_jet_moments_nonneg _)
  have s0 : Summable q0 := by
    have h := (mass 0 (by decide)).add (mass 1 (by decide))
    simpa only [q0, orderZeroBaseMoments, mul_add, Pi.add_apply] using h
  have s1 : Summable q1 := by
    have h := ((mass 1 (by decide)).add (mass 2 (by decide))).mul_left tau
    convert h using 1
    funext i
    dsimp only [q1, orderZeroBaseFirstJetMoments, Pi.add_apply]
    ring
  let w (i : ι) := q0 i + q1 i
  have ws : Summable w := s0.add s1
  have w0 (i : ι) : 0 ≤ w i := add_nonneg (q00 i) (q10 i)
  refine ⟨ENNReal.ofReal (∑' i, w i),ENNReal.ofReal_lt_top,?_⟩
  intro m mM point sectionBound u
  let G (i : ι) := radianFourierAverage (m i) (f i) u
  let p := ENNReal.ofReal 3
  let Y := eLpNorm (u : E → ℂ) p volume
  let X (j : Index) := eLpNorm (energyPartial j u : E → ℂ) p volume
  let Z := patchFourierMoment 0 u
  let Zj (j : Index) := patchFourierMoment 0 (energyPartial j u)
  let M := Z + ∑ j : Index, Zj j
  have Z0 : 0 ≤ Z := patch_moment_nonneg _ _
  have Zj0 (j : Index) : 0 ≤ Zj j := patch_moment_nonneg _ _
  have hZ : Z ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => Zj0 j)
  have hJ (j : Index) : Zj j ≤ M :=
    (Finset.single_le_sum (fun k _ => Zj0 k) (Finset.mem_univ j)).trans (le_add_of_nonneg_left Z0)
  have M0 : 0 ≤ M := Z0.trans hZ
  have H (i : ι) := weighted_radian_order_zero_jet_and_pointwise (m i) (mM i) (D i) (D0 i)
    (point i) (sectionBound i) (f i)
  have V (i : ι) := (schwartz_order_zero_jet_bound_mono _ _ _ _ _ (H i).1
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (q10 i)))
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (q00 i)))) u
  have v (i : ι) (x : E) : ‖G i x‖ ≤ w i*M :=
    (((H i).2 u).1 x).trans (mul_le_mul (le_add_of_nonneg_right (q10 i)) hZ Z0 (w0 i))
  have cd (i : ι) (j : Index) (x : E) : ‖actualCoordinateJet (G i) j x‖ ≤ w i*M := by
    refine (((H i).2 u).2 j |>.2 x).trans ?_
    change q1 i*Z + q0 i*Zj j ≤ _
    exact (add_le_add (mul_le_mul_of_nonneg_left hZ (q10 i))
      (mul_le_mul_of_nonneg_left (hJ j) (q00 i))).trans_eq (by dsimp only [w]; ring)
  exact summed_order_zero_coordinate_L3 G (fun i => (V i).2.2.1)
    (fun i j => (((H i).2 u).2 j).1) w ws w0 M M0 v cd
    Y (u.memLp p volume).eLpNorm_lt_top X (fun j => ((energyPartial j u).memLp p volume).eLpNorm_lt_top)
    (fun i => ⟨(V i).1,(V i).2.1⟩)
    (fun i j => by
      have h := (V i).2.2.2 j
      change MemLp (actualCoordinateJet (G i) j) p volume ∧
        eLpNorm (actualCoordinateJet (G i) j) p volume ≤ ENNReal.ofReal (w i) * X j +
          ENNReal.ofReal (w i) * Y at h
      rw [mul_add]
      exact h)

/-- The infrared correction of the compact homogeneous left action has a
common jet bound under the fixed principal budget. -/
theorem exists_compact_fixed_infrared_left_principal_gap_W13_uniform
    (P R : ℝ) (hP : 0 < P) (hRP : R < P)
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hS : tsupport ρ ⊆ ball (0 : E) P)
    (ρone : ∀ x ∈ closedBall (0 : E) R, ρ x = 1)
    (M : ℝ) (M0 : 0 ≤ M)
    (cut : SchwartzMap E ℂ) (hcut : ∀ ξ, ((cut ξ).re : ℂ) = cut ξ)
    (plateau : ∀ᶠ ζ in 𝓝 (0 : E), fixedRadianProfile cut ζ = 1) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ a : E → E → ℝ,
      (∀ x ξ, x ∉ closedBall (0 : E) R → a x ξ = 0) →
      CompactBaseFrequencyJets (fun x q => (a x q : ℂ)) {ξ | ξ ≠ 0} →
      (∀ t : ℝ, 0 < t → ∀ x ξ, a x (t • ξ) = t * a x ξ) →
      CompactBaseOrderOneBudget a M →
      SchwartzOrderZeroJetBound (radianLeftQuantization (fun x ξ =>
        ((fixedInfraredSymbol cut 0 (a x) ξ - a x ξ : ℝ) : ℂ))) A A := by
  let I := (Index → ℤ) × Fin 2
  let f (i : I) := compactBaseSpatialMode P ρ hρ hS i.1 i.2
  let C := max 1 ((3 / spatialModeRate P)^8) * M
  let D (i : I) := C / spatialLatticeWeight i.1 ^ 8
  let r (b : E → ℝ) (ξ : E) := fixedInfraredSymbol cut 0 b ξ - b ξ
  have C0 : 0 ≤ C := mul_nonneg (zero_le_one.trans (le_max_left _ _)) M0
  have D0 (i : I) : 0 ≤ D i := by
    apply div_nonneg C0 (pow_nonneg ?_ _)
    unfold spatialLatticeWeight
    positivity
  have H (m : ℕ) (hm : m ≤ 2) : Summable (fun i : I => D i * patchFourierMoment m (f i)) := by
    obtain ⟨_,_,same⟩ := exists_summable_localized_mode_fourier_moments 8 m (by decide) hm P hP ρ hρ hS
    have bd (k : Index → ℤ) (j : Fin 2) : 0 ≤ D (k,j) ∧ D (k,j) ≤ C * 1 / spatialLatticeWeight k ^ 8 :=
      ⟨D0 (k,j),by simp [D]⟩
    obtain ⟨s,_⟩ := same 0 1 zero_lt_one C C0 (fun k j => D (k,j)) bd
    apply (summable_prod_of_nonneg (fun i : I => mul_nonneg (D0 i) (patch_moment_nonneg _ _))).mpr
    exact ⟨fun _ => (hasSum_fintype _).summable,by simpa only [tsum_fintype,f,compactBaseSpatialMode] using s⟩
  obtain ⟨L,L0,e⟩ := exists_regularized_principal_gap_frequency_bound cut hcut plateau
  have mo (m : ℕ) (hm : m ≤ 2) : Summable (fun i : I => (L*D i)*patchFourierMoment m (f i)) := by
    simpa only [mul_assoc] using (H m hm).mul_left L
  obtain ⟨A,Afin,estimate⟩ := weighted_radian_mode_sum_uniform f (fun i => L*D i)
    (fun i => mul_nonneg L0 (D0 i)) mo
  refine ⟨A,Afin,?_⟩
  intro a support ha hom hM
  let b (i : I) := compactBaseRealMode P a i.1 i.2
  let G (i : I) (q : E × E) := r (b i) q.2
  obtain ⟨DS,J,rec⟩ := compact_base_order_one_series_data P R hP hRP ρ hρ hS ρone a support ha hom M M0 hM
  have z (i : I) (ξ : E) : regularizedPrincipalGapSymbol cut (b i) (0,ξ) = r (b i) ξ := by
    simp [regularizedPrincipalGapSymbol,slantedRadianSymbol,r]
  have test (i : I) := e (b i) (J i).2.1 (J i).2.2.1 (D i) (D0 i) (J i).2.2.2.1
  have rm (i : I) : Measurable (r (b i)) := by
    have f : Continuous (fun ξ : E => ((0 : E),ξ)) := continuous_const.prodMk continuous_id
    have h := (test i).1.comp f.measurable
    have eq : ((regularizedPrincipalGapSymbol cut (b i)) ∘ (fun ξ : E => ((0 : E),ξ))) = r (b i) :=
      funext (z i)
    rw [eq] at h
    exact h
  have rb (i : I) (ξ : E) : ‖r (b i) ξ‖ ≤ L * D i := by
    simpa only [z i,norm_zero,add_zero,mul_one] using (test i).2.1 0 ξ
  have gb (i : I) (η ξ : E) : ‖G i (η,ξ)‖ ≤ (L*D i)*(1+‖η‖) :=
    (rb i ξ).trans (le_mul_of_one_le_right (mul_nonneg L0 (D0 i))
      (le_add_of_nonneg_right (norm_nonneg _)))
  have sections (i : I) (η : E) (u : SchwartzMap E ℂ) :
      let v := radianAction (fun ξ => G i (η,ξ)) u
      MemLp v (ENNReal.ofReal 3) volume ∧
        eLpNorm v (ENNReal.ofReal 3) volume ≤
        ENNReal.ofReal ((L*D i)*(1+‖η‖)) * eLpNorm (u : E → ℂ) (ENNReal.ofReal 3) volume := by
    have h := (test i).2.2 0 u
    simp only [z i,norm_zero,add_zero,mul_one] at h
    refine ⟨h.1,h.2.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (mul_nonneg L0 (D0 i))
      (le_add_of_nonneg_right (norm_nonneg _)))
  have rEq (v : E → ℝ) (ξ : E) : r v ξ = -(fixedRadianProfile cut ξ) * v ξ := by
    simp only [r,fixedInfraredSymbol,fixedRadianProfile,zero_apply,Complex.zero_re,add_zero]
    ring
  have actual (x ξ : E) : HasSum (fun i => f i x * (r (b i) ξ : ℂ)) (r (a x) ξ : ℂ) := by
    have h := (rec x ξ).mul_left ((-(fixedRadianProfile cut ξ) : ℝ) : ℂ)
    rw [rEq (a x),Complex.ofReal_mul]
    apply h.congr_fun
    intro i
    rw [rEq (b i),Complex.ofReal_mul]
    ring
  obtain ⟨U,U0,hU⟩ := compact_base_spatial_mode_uniform_bound P ρ hρ hS
  have eq : radianLeftQuantization (fun x ξ => (r (a x) ξ : ℂ)) =
      (fun u x => ∑' i, radianFourierAverage (G i) (f i) u x) := by
    funext u x
    rw [radian_left_quantization_separated_sum _ f (fun i => r (b i)) rm (fun i => L*D i)
      (fun i => mul_nonneg L0 (D0 i)) (DS.mul_left L)
      (fun i ξ => (rb i ξ).trans (le_mul_of_one_le_right (mul_nonneg L0 (D0 i))
        (le_add_of_nonneg_right (norm_nonneg _))))
      U U0 (fun i => hU i.1 i.2) (fun y ξ _ => actual y ξ) u x]
    apply tsum_congr
    intro i
    have h : slantedRadianSymbol 0 (r (b i)) = G i := by
      funext q
      rcases q with ⟨η,ξ⟩
      simp [slantedRadianSymbol,G]
    rw [separatedRadianQuantization,h]
  rw [eq]
  exact estimate G (fun i => (rm i).comp measurable_snd) gb sections

/-- Finite weighted bounds on a specified frequency set. -/
def RadianFiniteSymbolBudgetOn (s : Set E) (r : E → E → ℂ) (M : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ 8 → ∀ m : ℕ, m ≤ 8 → ∀ x ξ, ξ ∈ s →
    (1 + ‖ξ‖)^n * ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (r y) ξ) x‖ ≤ M

private theorem finite_symbol_budget_sub {s : Set E} {f g : E → E → ℂ} {U V : ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hg : ContDiff ℝ ∞ (uncurry g))
    (fb : RadianFiniteSymbolBudgetOn s f U) (gb : RadianFiniteSymbolBudgetOn s g V) :
    RadianFiniteSymbolBudgetOn s (fun x ξ => f x ξ - g x ξ) (U + V) := by
  have derivSub {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (d : ℕ) (f g : E → F) (x : E) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      iteratedFDeriv ℝ d (fun y => f y - g y) x =
        iteratedFDeriv ℝ d f x - iteratedFDeriv ℝ d g x := by
    change iteratedFDeriv ℝ d (f-g) x = _
    rw [sub_eq_add_neg f g, iteratedFDeriv_add_apply (g := -g) (i := d) (x := x)
      (hf.of_le (by exact_mod_cast (le_top : (d : ℕ∞) ≤ ⊤))).contDiffAt
      (hg.neg.of_le (by exact_mod_cast (le_top : (d : ℕ∞) ≤ ⊤))).contDiffAt,
      iteratedFDeriv_neg_apply, sub_eq_add_neg]
  intro n hn m hm x ξ hξ
  have jf := compact_base_frequency_jets_of_joint_smooth f hf
  have jg := compact_base_frequency_jets_of_joint_smooth g hg
  have diff : (fun y => iteratedFDeriv ℝ n (fun q => f y q - g y q) ξ) =
      fun y => iteratedFDeriv ℝ n (f y) ξ - iteratedFDeriv ℝ n (g y) ξ :=
    funext fun y => derivSub n (f y) (g y) ξ
      (contDiffOn_univ.mp (jf.frequencySmooth y)) (contDiffOn_univ.mp (jg.frequencySmooth y))
  rw [diff, derivSub m _ _ x (jf.baseJetSmooth n ξ (mem_univ _)) (jg.baseJetSmooth n ξ (mem_univ _))]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans
    (by rw [mul_add]; exact add_le_add (fb n hn m hm x ξ hξ) (gb n hn m hm x ξ hξ))

private theorem finite_symbol_budget_low_high
    (T : ℝ) (b : E → E → ℂ) (a : E → E → ℝ) (cut : SchwartzMap E ℂ)
    (outside : ∀ ξ, T < ‖ξ‖ → fixedRadianProfile cut ξ = 0)
    (Blo Btail : ℝ)
    (lo : RadianFiniteSymbolBudgetOn {ξ | ‖ξ‖ ≤ T}
      (fun x ξ => b x ξ - (fixedInfraredSymbol cut 0 (a x) ξ : ℂ)) Blo)
    (hi : RadianFiniteSymbolBudgetOn {ξ | T < ‖ξ‖} (fun x ξ => b x ξ - (a x ξ : ℂ)) Btail) :
    RadianFiniteOrderZeroBudget (fun x ξ => b x ξ - (fixedInfraredSymbol cut 0 (a x) ξ : ℂ))
      (max Blo Btail) := by
  intro n hn m hm x ξ
  by_cases high : T < ‖ξ‖
  · have eq (y : E) : (fun q => b y q - (fixedInfraredSymbol cut 0 (a y) q : ℂ)) =ᶠ[𝓝 ξ]
        (fun q => b y q - (a y q : ℂ)) := by
      have O : IsOpen {q : E | T < ‖q‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [O.mem_nhds high] with q hq
      have zz : fixedRadianProfile (0 : SchwartzMap E ℂ) q = 0 := by simp [fixedRadianProfile]
      simp only [fixedInfraredSymbol, outside q hq, sub_zero, one_mul, zz, add_zero]
    have jets : (fun y => iteratedFDeriv ℝ n (fun q => b y q -
        (fixedInfraredSymbol cut 0 (a y) q : ℂ)) ξ) =
        fun y => iteratedFDeriv ℝ n (fun q => b y q - (a y q : ℂ)) ξ :=
      funext fun y => ((eq y).iteratedFDeriv ℝ n).self_of_nhds
    rw [jets]
    exact (hi n hn m hm x ξ high).trans (le_max_right _ _)
  · exact (lo n hn m hm x ξ (le_of_not_gt high)).trans (le_max_left _ _)

/-- High-frequency tail, bounded-frequency diagonal and regularized principal
jets, and the smoothing kernel each enter by their own finite budget. -/
theorem exists_classical_local_left_homogeneous_difference_W13_uniform
    (P R T RK : ℝ) (hP : 0 < P) (hRP : R < P)
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hS : tsupport ρ ⊆ ball (0 : E) P)
    (ρone : ∀ x ∈ closedBall (0 : E) R, ρ x = 1)
    (cut : SchwartzMap E ℂ) (hcut : ∀ ξ, ((cut ξ).re : ℂ) = cut ξ)
    (plateau : ∀ᶠ ζ in 𝓝 (0 : E), fixedRadianProfile cut ζ = 1)
    (outside : ∀ ξ, T < ‖ξ‖ → fixedRadianProfile cut ξ = 0)
    (M : ℝ) (M0 : 0 ≤ M)
    (Blo Breg Btail BK : ℝ) (hBlo : 0 ≤ Blo) (hBreg : 0 ≤ Breg)
    (_hBtail : 0 ≤ Btail) (hBK : 0 ≤ BK) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (b : E → E → ℂ) (a : E → E → ℝ),
      ClassicalRadianLeftData b a R T →
      CompactBaseFrequencyJets (fun x q => (a x q : ℂ)) {ξ | ξ ≠ 0} →
      (∀ t : ℝ, 0 < t → ∀ x ξ, a x (t • ξ) = t * a x ξ) →
      CompactBaseOrderOneBudget a M →
      RadianFiniteSymbolBudgetOn {ξ | ‖ξ‖ ≤ T} b Blo →
      RadianFiniteSymbolBudgetOn {ξ | ‖ξ‖ ≤ T} (fun x ξ => (fixedInfraredSymbol cut 0 (a x) ξ : ℂ)) Breg →
      RadianFiniteSymbolBudgetOn {ξ | T < ‖ξ‖} (fun x ξ => b x ξ - (a x ξ : ℂ)) Btail →
      ∀ K : E → E → ℂ, ContDiff ℝ 1 (uncurry K) →
      (∀ x y, x ∉ closedBall (0 : E) RK ∨ y ∉ closedBall (0 : E) RK → K x y = 0) →
      CompactKernelC1Budget K BK →
      SchwartzOrderZeroJetBound (fun u => classicalLocalLeftAction b K u -
        radianLeftQuantization (fun x ξ => (a x ξ : ℂ)) u) C C := by
  obtain ⟨C, Cf, zero⟩ := exists_radian_classical_order_zero_left_W13_uniform P R hP hRP ρ hρ hS ρone
    (max (Blo+Breg) Btail) ((add_nonneg hBlo hBreg).trans (le_max_left _ _))
  obtain ⟨D, Df, infrared⟩ := exists_compact_fixed_infrared_left_principal_gap_W13_uniform
    P R hP hRP ρ hρ hS ρone M M0 cut hcut plateau
  obtain ⟨F, Ff, kernel⟩ := exists_compact_kernel_order_zero_jet_bound_uniform RK BK hBK
  refine ⟨C+D+F, ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨Cf,Df⟩,Ff⟩, ?_⟩
  intro b a data ha hom hM lowB lowReg highTail K Ks Ksupport kernelC1
  let A (x ξ : E) := (a x ξ : ℂ)
  let v (x ξ : E) := (fixedInfraredSymbol cut 0 (a x) ξ : ℂ)
  let r (x ξ : E) := b x ξ - v x ξ
  let g (x ξ : E) := ((fixedInfraredSymbol cut 0 (a x) ξ - a x ξ : ℝ) : ℂ)
  have rS := classical_full_left_symbol_remainder_order_zero b a R T data.fullSmooth
    data.principalSmooth data.fullSupport data.principalSupport data.firstRemainder cut plateau outside
  have rSupport (x ξ : E) (h : x ∉ closedBall (0 : E) R) : r x ξ = 0 := by
    simp [r,v,data.fullSupport x ξ h,data.principalSupport x ξ h,fixedInfraredSymbol,fixedRadianProfile]
  have low := finite_symbol_budget_sub (f := b) (g := v) data.fullSmooth
    (compact_principal_fixed_infrared_joint_smooth cut a data.principalSmooth plateau) lowB lowReg
  have all := finite_symbol_budget_low_high T b a cut outside (Blo+Breg) Btail low highTail
  have Cr := zero r rSupport rS all
  have Dg := infrared a data.principalSupport ha hom hM
  have FK := kernel K Ks Ksupport kernelC1
  have aG : RadianLeftSymbolGrowth A := compact_homogeneous_principal_left_growth a ha hom M M0 hM
  have rG : RadianLeftSymbolGrowth r := radian_left_symbol_growth_of_order_zero r rS
  have gEq (x ξ : E) : g x ξ = -((fixedRadianProfile cut ξ : ℝ) : ℂ) * A x ξ := by
    simp only [g,A,fixedInfraredSymbol,fixedRadianProfile,zero_apply,Complex.zero_re,add_zero,
      Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one]
    ring
  have gG : RadianLeftSymbolGrowth g := by
    intro x
    obtain ⟨m,V,V0,VB⟩ := aG x
    let S := SchwartzMap.seminorm ℝ 0 0 cut
    have S0 : 0 ≤ S := apply_nonneg _ _
    have mG : Measurable (g x) := by
      simp only [show g x = (fun ξ => -((fixedRadianProfile cut ξ : ℝ) : ℂ) * A x ξ) from funext (gEq x)]
      exact (Complex.continuous_ofReal.measurable.comp (fixed_radian_profile_measurable cut)).neg.mul m
    refine ⟨mG,S*V,mul_nonneg S0 V0,fun ξ => ?_⟩
    rw [gEq,norm_mul,norm_neg,Complex.norm_real,mul_assoc]
    exact mul_le_mul (fixed_radian_profile_norm_bound cut hcut ξ) (VB ξ) (norm_nonneg _) S0
  have full : (fun x ξ => A x ξ + (r x ξ + g x ξ)) = b := by
    funext x ξ
    simp only [A,r,g,v,Complex.ofReal_sub]
    ring
  have eq : (fun u => classicalLocalLeftAction b K u - radianLeftQuantization A u) =
      fun u => (radianLeftQuantization r u + radianLeftQuantization g u) + compactKernelAction K u := by
    funext u
    have a := radian_left_quantization_add_actual A (fun x ξ => r x ξ + g x ξ) aG
      (left_symbol_growth_add r g rG gG) u
    rw [full,radian_left_quantization_add_actual r g rG gG] at a
    rw [classicalLocalLeftAction,a]
    abel
  rw [eq]
  exact schwartz_order_zero_jet_bound_add _ _ _ _ _ _
    (schwartz_order_zero_jet_bound_add _ _ _ _ _ _ Cr Dg) FK

end AnalysisFormalization.A03
