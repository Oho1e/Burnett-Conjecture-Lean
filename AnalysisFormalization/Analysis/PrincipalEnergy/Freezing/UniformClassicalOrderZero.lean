module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.ClassicalLeftWeylComparison

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace AnalysisFormalization.A03

open Filter Function MeasureTheory Metric Set AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.RicciSymbol
open scoped ContDiff ENNReal FourierTransform Topology

/-- Finite mixed derivative budget used for the complex order-zero left action. -/
def RadianFiniteOrderZeroBudget (r : E → E → ℂ) (M : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ 8 → ∀ m : ℕ, m ≤ 8 → ∀ x ξ,
    (1 + ‖ξ‖)^n * ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (r y) ξ) x‖ ≤ M

private theorem compact_order_zero_mode_uniform (P R : ℝ) (hP : 0 < P) (hRP : R ≤ P)
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hS : tsupport ρ ⊆ ball (0 : E) P)
    (M : ℝ) (M0 : 0 ≤ M) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ (a : E → E → ℝ),
      (∀ x ξ, x ∉ closedBall (0 : E) R → a x ξ = 0) →
      CompactBaseFrequencyJets (fun x q => (a x q : ℂ)) univ →
      CompactBaseOrderZeroBudget a M →
      ∀ σ : ℝ, SchwartzOrderZeroJetBound (compactBaseModeQuantization P ρ hρ hS σ a) A A := by
  let I := (Index → ℤ) × Fin 2
  let f (i : I) := compactBaseSpatialMode P ρ hρ hS i.1 i.2
  let C := max 1 ((3 / spatialModeRate P)^8) * M
  let D (i : I) := C / spatialLatticeWeight i.1 ^ 8
  have C0 : 0 ≤ C := mul_nonneg (zero_le_one.trans (le_max_left _ _)) M0
  have D0 (i : I) : 0 ≤ D i := by
    apply div_nonneg C0 (pow_nonneg ?_ _)
    unfold spatialLatticeWeight
    positivity
  have Sm (r : ℕ) (hr : r ≤ 2) : Summable (fun i : I => D i * patchFourierMoment r (f i)) := by
    obtain ⟨K, _, H⟩ := exists_summable_localized_mode_fourier_moments 8 r (by decide) hr P hP ρ hρ hS
    have hD (k : Index → ℤ) (j : Fin 2) :
        0 ≤ D (k,j) ∧ D (k,j) ≤ C * 1 / spatialLatticeWeight k ^ 8 :=
      ⟨D0 (k,j), by simp [D]⟩
    obtain ⟨Hsum, _⟩ := H 0 1 zero_lt_one C C0 (fun k j => D (k,j)) hD
    apply (summable_prod_of_nonneg (fun i : I => mul_nonneg (D0 i) (patch_moment_nonneg _ _))).mpr
    refine ⟨fun _ => hasSum_fintype _ |>.summable, ?_⟩
    simpa only [tsum_fintype, f, compactBaseSpatialMode] using Hsum
  obtain ⟨K, K0, old⟩ := exists_radian_mikhlin_order_zero_separated_W13
  let L := max 1 K
  have L1 : 1 ≤ L := le_max_left _ _
  have L0 : 0 ≤ L := zero_le_one.trans L1
  have τ0 : 0 ≤ tau := by unfold tau; positivity
  let q0 (i : I) := D i * patchFourierMoment 0 (f i)
  let q1 (i : I) := D i * tau * patchFourierMoment 1 (f i)
  have q00 (i : I) : 0 ≤ q0 i := mul_nonneg (D0 i) (patch_moment_nonneg _ _)
  have q10 (i : I) : 0 ≤ q1 i := mul_nonneg (mul_nonneg (D0 i) τ0) (patch_moment_nonneg _ _)
  let w (i : I) := L * (q0 i + q1 i)
  have q₀s : Summable q0 := Sm 0 (by decide)
  have q₁s : Summable q1 := by
    have s := (Sm 1 (by decide)).mul_left tau
    convert s using 1
    funext i
    dsimp only [q1]
    ring
  have ws : Summable w := (q₀s.add q₁s).mul_left L
  have w0 (i : I) : 0 ≤ w i := mul_nonneg L0 (add_nonneg (q00 i) (q10 i))
  have q0w (i : I) : q0 i ≤ w i :=
    (le_add_of_nonneg_right (q10 i)).trans (le_mul_of_one_le_left (add_nonneg (q00 i) (q10 i)) L1)
  have q1w (i : I) : q1 i ≤ w i :=
    (le_add_of_nonneg_left (q00 i)).trans (le_mul_of_one_le_left (add_nonneg (q00 i) (q10 i)) L1)
  have k0w (i : I) : K * D i * patchFourierMoment 0 (f i) ≤ w i := by
    calc
      _ = K * q0 i := by dsimp only [q0]; ring
      _ ≤ L * (q0 i + q1 i) :=
        mul_le_mul (le_max_right _ _) (le_add_of_nonneg_right (q10 i)) (q00 i) L0
  have k1w (i : I) : K * D i * tau * patchFourierMoment 1 (f i) ≤ w i := by
    calc
      _ = K * q1 i := by dsimp only [q1]; ring
      _ ≤ L * (q0 i + q1 i) :=
        mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left (q00 i)) (q10 i) L0
  refine ⟨ENNReal.ofReal (∑' i, w i), ENNReal.ofReal_lt_top, ?_⟩
  intro a support ha hM σ u
  let b (i : I) := compactBaseRealMode P a i.1 i.2
  have B (i : I) : ContDiff ℝ ∞ (b i) ∧ MikhlinOrderZeroBudget (b i) (D i) :=
    compact_base_order_zero_real_mode_budget P R hP hRP a support ha M M0 hM i.1 i.2
  have U (i : I) (ξ : E) : ‖b i ξ‖ ≤ D i :=
    mikhlin_order_zero_budget_value_bound (b i) (B i).1 (D i) (B i).2 ξ
  let p := ENNReal.ofReal 3
  let Y := eLpNorm (u : E → ℂ) p volume
  let X (j : Index) := eLpNorm (energyPartial j u : E → ℂ) p volume
  let G (i : I) := separatedRadianQuantization σ (b i) (f i) u
  let Z := patchFourierMoment 0 u
  let Zj (j : Index) := patchFourierMoment 0 (energyPartial j u)
  let J := Z + ∑ j : Index, Zj j
  have Z0 : 0 ≤ Z := patch_moment_nonneg _ _
  have Zj0 (j : Index) : 0 ≤ Zj j := patch_moment_nonneg _ _
  have Zle : Z ≤ J := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => Zj0 j)
  have Zjle (j : Index) : Zj j ≤ J :=
    (Finset.single_le_sum (fun k _ => Zj0 k) (Finset.mem_univ j)).trans (le_add_of_nonneg_left Z0)
  have J0 : 0 ≤ J := Z0.trans Zle
  have point (i : I) := bounded_separated_radian_action_pointwise σ (b i) (B i).1.continuous.measurable
    (D i) (D0 i) (U i) (f i) u
  have estimates (i : I) := old (b i) (B i).1 (D i) (D0 i) (B i).2 σ (f i) u
  have agr (i : I) (j : Index) (x : E) : ‖actualCoordinateJet (G i) j x‖ ≤ w i * J := by
    refine ((point i).2 j |>.2 x).trans ?_
    calc
      _ = q1 i * Z + q0 i * Zj j := by dsimp only [q0, q1, Z, Zj]; ring
      _ ≤ (q1 i + q0 i) * J := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left Zle (q10 i)) (mul_le_mul_of_nonneg_left (Zjle j) (q00 i))
      _ ≤ _ := by
        rw [add_comm (q1 i)]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (add_nonneg (q00 i) (q10 i)) L1) J0
  exact summed_order_zero_coordinate_L3 G (fun i => (estimates i).2.2.1) (fun i j => ((point i).2 j).1)
    w ws w0 J J0
    (fun i x => ((point i).1 x).trans (mul_le_mul (q0w i) Zle Z0 (w0 i))) agr
    Y (u.memLp p volume).eLpNorm_lt_top X (fun j => ((energyPartial j u).memLp p volume).eLpNorm_lt_top)
    (fun i => ⟨(estimates i).1, (estimates i).2.1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (k0w i)) (by positivity))⟩)
    (fun i j => by
      have E := (estimates i).2.2.2 j
      refine ⟨E.1, E.2.trans ?_⟩
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (k0w i)) (by positivity))
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (k1w i)) (by positivity)))

open ClassicalSymbolJets (projectedMixedMap projected_mixed_map_norm_le frequency_jet_of_projected_symbol)

private theorem compact_base_real_order_zero_value (a : E → E → ℝ)
    (ha : CompactBaseFrequencyJets (fun x ξ => (a x ξ : ℂ)) univ)
    (D : ℝ) (hD : CompactBaseOrderZeroBudget a D) (x ξ : E) :
    ‖a x ξ‖ ≤ D := by
  have c : Continuous (a x) :=
    Complex.reCLM.continuous.comp (contDiffOn_univ.mp (ha.frequencySmooth x)).continuous
  let A := {q : E | ‖a x q‖ ≤ D}
  have hA : IsClosed A := isClosed_le c.norm continuous_const
  have incl : (({0} : Set E)ᶜ) ⊆ A := by
    intro q hq
    have nz : q ≠ 0 := hq
    change ‖a x q‖ ≤ D
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Complex.norm_real]
      using (hD 0 (by decide) q nz x).1
  have all := closure_minimal incl hA
  rw [closure_compl_singleton] at all
  exact all (mem_univ ξ)

private theorem radian_left_real_imaginary_split (a r : E → E → ℝ)
    (aM : ∀ x, Measurable (a x)) (rM : ∀ x, Measurable (r x))
    (D F : ℝ) (da : ∀ x ξ, ‖a x ξ‖ ≤ D) (dr : ∀ x ξ, ‖r x ξ‖ ≤ F) :
    radianLeftQuantization (fun x ξ => (a x ξ : ℂ) + Complex.I * (r x ξ : ℂ)) =
      fun u => radianLeftQuantization (fun x ξ => (a x ξ : ℂ)) u +
        Complex.I • radianLeftQuantization (fun x ξ => (r x ξ : ℂ)) u := by
  funext u x
  let p (ξ : E) := patchFourierPhase ξ x
  let args (ξ : E) : E × E := (ξ,x)
  have argsC : Continuous args := continuous_id.prodMk continuous_const
  have pC : Continuous p := by
    change Continuous ((fun z : E × E => patchFourierPhase z.1 z.2) ∘ args)
    exact patch_fourier_phase_continuous.comp argsC
  have pB : ∀ᵐ ξ ∂(volume : Measure E), ‖p ξ‖ ≤ 1 :=
    Eventually.of_forall fun ξ => (patch_fourier_phase_norm ξ x).le
  let W (b : E → ℝ) (ξ : E) := p ξ * radianActionSpectrum b u ξ
  have ia : Integrable (W (a x)) volume :=
    (bounded_real_radian_spectrum_integrable (a x) (aM x) D (da x) u).bdd_mul pC.aestronglyMeasurable (c := 1) pB
  have ir : Integrable (W (r x)) volume :=
    (bounded_real_radian_spectrum_integrable (r x) (rM x) F (dr x) u).bdd_mul pC.aestronglyMeasurable (c := 1) pB
  have eq (b : E → E → ℝ) :
      radianLeftQuantization (fun y ξ => (b y ξ : ℂ)) u x = ∫ ξ, W (b x) ξ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun ξ => by simp only [W,p,radianActionSpectrum,mul_assoc]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eq]
  rw [← integral_const_mul, ← integral_add ia (ir.const_mul Complex.I)]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    simp only [W, p, radianActionSpectrum]
    ring

private theorem finite_projected_order_zero (r : E → E → ℂ)
    (h : RadianOrderZeroSymbolSeminorms r) (M : ℝ) (hr : RadianFiniteOrderZeroBudget r M)
    (L : ℂ →L[ℝ] ℂ) : RadianFiniteOrderZeroBudget (fun x ξ => L (r x ξ)) (‖L‖ * M) := by
  intro n hn m hm x ξ
  let P := projectedMixedMap L n
  have eq : (fun y => iteratedFDeriv ℝ n (fun ζ => L (r y ζ)) ξ) =
      P ∘ fun y => iteratedFDeriv ℝ n (r y) ξ :=
    funext fun y => frequency_jet_of_projected_symbol r h L n y ξ
  rw [eq, P.iteratedFDeriv_comp_left ((h.jets.baseJetSmooth n ξ (mem_univ ξ)).contDiffAt)
    (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))]
  calc
    _ ≤ (1+‖ξ‖)^n * (‖P‖ * ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (r y) ξ) x‖) :=
      mul_le_mul_of_nonneg_left (P.norm_compContinuousMultilinearMap_le _) (by positivity)
    _ = ‖P‖ * ((1+‖ξ‖)^n * ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (r y) ξ) x‖) := by ring
    _ ≤ ‖L‖ * M := mul_le_mul (projected_mixed_map_norm_le L n) (hr n hn m hm x ξ) (by positivity) (norm_nonneg _)

private theorem compact_zero_budget_of_finite (a : E → E → ℝ) (M : ℝ)
    (h : RadianFiniteOrderZeroBudget (fun x ξ => (a x ξ : ℂ)) M) : CompactBaseOrderZeroBudget a M := by
  intro n hn ξ _ x
  have w : ‖ξ‖^n ≤ (1+‖ξ‖)^n := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
  have h0 := h n hn 0 (by decide) x ξ
  rw [norm_iteratedFDeriv_zero] at h0
  exact ⟨(mul_le_mul_of_nonneg_right w (norm_nonneg _)).trans h0,
    (mul_le_mul_of_nonneg_right w (norm_nonneg _)).trans (h n hn 8 le_rfl x ξ)⟩

/-- A single operator constant for all compact-base order-zero symbols
with the prescribed finite mixed-jet budget. -/
theorem exists_radian_classical_order_zero_left_W13_uniform
    (P R : ℝ) (hP : 0 < P) (hRP : R < P)
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hS : tsupport ρ ⊆ ball (0 : E) P)
    (ρone : ∀ x ∈ closedBall (0 : E) R, ρ x = 1) (M : ℝ) (M0 : 0 ≤ M) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (r : E → E → ℂ),
      (∀ x ξ, x ∉ closedBall (0 : E) R → r x ξ = 0) →
      RadianOrderZeroSymbolSeminorms r → RadianFiniteOrderZeroBudget r M →
      SchwartzOrderZeroJetBound (radianLeftQuantization r) C C := by
  let L := Complex.ofRealCLM.comp Complex.reCLM
  let J := Complex.ofRealCLM.comp Complex.imCLM
  let D := ‖L‖ * M
  let F := ‖J‖ * M
  have D0 : 0 ≤ D := mul_nonneg (norm_nonneg _) M0
  have F0 : 0 ≤ F := mul_nonneg (norm_nonneg _) M0
  obtain ⟨A, Afin, reBound⟩ := compact_order_zero_mode_uniform P R hP hRP.le ρ hρ hS D D0
  obtain ⟨B, Bfin, imBound⟩ := compact_order_zero_mode_uniform P R hP hRP.le ρ hρ hS F F0
  refine ⟨A+B, ENNReal.add_lt_top.mpr ⟨Afin,Bfin⟩, ?_⟩
  intro t support h finite
  let a (x ξ : E) := (t x ξ).re
  let r (x ξ : E) := (t x ξ).im
  have ha := (radian_order_zero_symbol_map t h L).jets
  have hr := (radian_order_zero_symbol_map t h J).jets
  have hD := compact_zero_budget_of_finite a D (finite_projected_order_zero t h M finite L)
  have hF := compact_zero_budget_of_finite r F (finite_projected_order_zero t h M finite J)
  have aSupport (x ξ : E) (hx : x ∉ closedBall (0 : E) R) : a x ξ = 0 := by simp [a, support x ξ hx]
  have rSupport (x ξ : E) (hx : x ∉ closedBall (0 : E) R) : r x ξ = 0 := by simp [r, support x ξ hx]
  have aB := reBound a aSupport ha hD 0
  have rB := imBound r rSupport hr hF 0
  rw [← compact_base_order_zero_left_eq_mode_action P R hP hRP ρ hρ hS ρone a aSupport ha D D0 hD] at aB
  rw [← compact_base_order_zero_left_eq_mode_action P R hP hRP ρ hρ hS ρone r rSupport hr F F0 hF] at rB
  have decomp : t = (fun x ξ => (a x ξ : ℂ) + Complex.I * (r x ξ : ℂ)) := by
    funext x ξ
    rw [mul_comm]
    exact (Complex.re_add_im (t x ξ)).symm
  have aM (x : E) : Measurable (a x) :=
    (Complex.reCLM.continuous.comp (contDiffOn_univ.mp (ha.frequencySmooth x)).continuous).measurable
  have rM (x : E) : Measurable (r x) :=
    (Complex.reCLM.continuous.comp (contDiffOn_univ.mp (hr.frequencySmooth x)).continuous).measurable
  rw [decomp, radian_left_real_imaginary_split a r aM rM D F
    (compact_base_real_order_zero_value a ha D hD) (compact_base_real_order_zero_value r hr F hF)]
  have im := schwartz_order_zero_jet_bound_const_mul _ _ _ rB Complex.I
  have iUnit : ‖Complex.I‖ₑ = 1 := by rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
  simp only [iUnit, one_mul] at im
  exact schwartz_order_zero_jet_bound_add _ _ _ _ _ _ aB im

end AnalysisFormalization.A03
