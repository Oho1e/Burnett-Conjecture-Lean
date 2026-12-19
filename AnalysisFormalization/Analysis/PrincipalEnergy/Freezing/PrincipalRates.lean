module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.CompactWindows
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.FourierRates

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
namespace AnalysisFormalization.QuantitativeFreezing.PrincipalBounds
open AnalysisFormalization.A03

open Filter Function MeasureTheory Metric Set AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview (fieldValueArray)
open AnalysisFormalization.V03
open scoped BigOperators ContDiff ENNReal Topology

open AnalysisFormalization.V03.Palatini.InfraredCubicEstimates (principal_variation_density_integrable)

private def compactRealSchwartz (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    SchwartzMap E ℂ := (hc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)

private theorem principal_variation_sub_of_smooth_test {J : Type} [Fintype J]
    (C : Index → Index → J → J → J → E → ℂ) (z : J → SchwartzMap E ℂ)
    (u v : J → E → ℂ) (hu : ∀ i, Differentiable ℝ (u i)) (hv : ∀ i, Differentiable ℝ (v i)) :
    principalVariationDensity C z (u - v) = principalVariationDensity C z u - principalVariationDensity C z v := by
  funext x
  have derivSub (i : J) (a : Index) : fderiv ℝ (u i - v i) x (EuclideanSpace.single a 1) =
      fderiv ℝ (u i) x (EuclideanSpace.single a 1) - fderiv ℝ (v i) x (EuclideanSpace.single a 1) := by
    rw [fderiv_sub (hu i x) (hv i x), sub_apply]
  simp only [principalVariationDensity, Pi.sub_apply, derivSub, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem norm_real_principal_variation_sub_le {J : Type} [Fintype J]
    (C : Index → Index → J → J → J → SchwartzMap E ℂ) (z : J → SchwartzMap E ℂ)
    (u v : J → SchwartzMap E ℂ) :
    ‖(∫ x, (principalVariationDensity (fun a d i j k => C a d i j k) z (fun i => u i) x).re) -
      (∫ x, (principalVariationDensity (fun a d i j k => C a d i j k) z (fun i => v i) x).re)‖ₑ ≤
      ‖∫ x, principalVariationDensity (fun a d i j k => C a d i j k) z
        (fun i x => u i x - v i x) x‖ₑ := by
  let U := principalVariationDensity (fun a d i j k => C a d i j k) z (fun i => u i)
  let V := principalVariationDensity (fun a d i j k => C a d i j k) z (fun i => v i)
  have hu : Integrable U := principal_variation_density_integrable C z _
    (fun i => schwartz_bounded_coordinate_jet (u i))
  have hv : Integrable V := principal_variation_density_integrable C z _
    (fun i => schwartz_bounded_coordinate_jet (v i))
  change ‖(∫ x, (U x).re) - (∫ x, (V x).re)‖ₑ ≤ _
  have had := principal_variation_sub_of_smooth_test (fun a d i j k => C a d i j k) z
    (fun i => u i) (fun i => v i) (fun i => (u i).differentiable) (fun i => (v i).differentiable)
  change principalVariationDensity (fun a d i j k => C a d i j k) z (fun i x => u i x - v i x) = U - V at had
  rw [had]
  change ‖(∫ x, (U x).re) - (∫ x, (V x).re)‖ₑ ≤ ‖∫ x, (U - V) x‖ₑ
  have hU : (∫ x, (U x).re) = (∫ x, U x).re := integral_re hu
  have hV : (∫ x, (V x).re) = (∫ x, V x).re := integral_re hv
  have hSub : (∫ x, (U - V) x) = (∫ x, U x) - ∫ x, V x := integral_sub hu hv
  rw [hU, hV, ← Complex.sub_re, hSub, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)

private theorem norm_fderiv_one_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) : ‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := by
  simpa only [norm_iteratedFDeriv_zero, zero_add] using
    (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (x := x) (n := 0))

/-- Fix one patch profile with the leading constant. At each scale, a common
comparison budget for its translates then bounds the principal remainder. -/
theorem principalFactor {J : Type} [Fintype J]
    (R : ℝ) (hR : 0 < R) :
    ∃ k : ℝ, 0 ≤ k ∧ ∃ Θ : SchwartzMap E ℂ,
      ∀ L M Ms Mf : ℝ, 0 ≤ L → 0 ≤ M → 0 ≤ Ms → 0 ≤ Mf →
      ∀ cut : SchwartzMap E ℂ, (∀ ξ, ((cut ξ).re : ℂ) = cut ξ) →
      ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∀ G : ℝ≥0∞, G < ⊤ →
      ∃ D : ℝ≥0∞, D < ⊤ ∧
      ∀ (C : Index → Index → J → J → J → E → ℝ),
        (∀ a d i j k, ContDiff ℝ ∞ (C a d i j k)) →
        (∀ a d i j k, HasCompactSupport (C a d i j k)) →
        (∀ a d i j k, C a d i j k = C d a i k j) →
        (∀ a d i j k x, ‖fderiv ℝ (C a d i j k) x‖ ≤ L) →
        (∀ a d i j k x, ‖C a d i j k x‖ ≤ M) →
      ∀ (a β : E → E → ℝ) (K : Set E), IsCompact K →
        ContDiff ℝ ∞ (uncurry β) → (∀ x ∉ K, ∀ ξ, β x ξ = 0) →
        (∀ x ξ, 1 < ‖ξ‖ → β x ξ = a x ξ) →
        (∀ x ξ, a x (-ξ) = -a x ξ) →
        (∀ t : ℝ, 0 < t → ∀ x ξ, a x (t • ξ) = t * a x ξ) →
        Mixed a Ms →
        (∀ c : E, ContDiffOn ℝ ∞ (a c) {ξ | ξ ≠ 0}) →
      ∀ (B : SchwartzMap E ℂ → SchwartzMap E ℂ) (B₀ : E → SchwartzMap E ℂ → SchwartzMap E ℂ),
        (∀ c u, (B₀ c u : E → ℂ) = radianAction (fixedInfraredSymbol cut 0 (a c)) u) →
        (∀ θ : E → SchwartzMap E ℂ,
          (∀ c x, θ c x = Θ (ℓ⁻¹ • (x - c))) →
          ∀ c : E, SchwartzOrderZeroJetBound (fun u => (-Complex.I) •
            (sandwichedScalarTest (θ c) (fun v => (B v : E → ℂ) - (B₀ c v : E → ℂ)) u -
              radianLeftQuantization (localizedFrozenPrincipalSymbol a c (θ c)) u)) G G) →
        ∀ (c : E) (z : RealEnergyField J), AtCenter (a c) Mf → tsupport (fieldValueArray z.val) ⊆ ball c (R * ℓ) →
          let X := euclideanFieldGradientNorm z.val
          let Y := eLpNorm (fieldValueArray z.val) (ENNReal.ofReal 3) volume
          let w (i : J) (x : E) := (-Complex.I) * B (z.val i) x
          let w₀ (i : J) (x : E) := (-Complex.I) * B₀ c (z.val i) x
          ‖realPrincipalVariation C z.val w - realPrincipalVariation (fun a d i j k _ => C a d i j k c) z.val w₀‖ₑ ≤
            ENNReal.ofReal (rate k M Ms L Mf) * ENNReal.ofReal ℓ * X ^ 3 + D * Y * X ^ 2 := by
  obtain ⟨u,hu,coeff⟩ := coeffFactor (J := J) R hR
  obtain ⟨φ, _, hφ, hφc, _, windows, _⟩ := exists_nested_localized_coefficient_difference R hR.le
  let Θ := compactRealSchwartz φ hφ hφc
  let η (c : E) (s : ℝ) : SchwartzMap E ℂ :=
    if hs : 0 < s then compactRealSchwartz (fun x => φ (s⁻¹ • (x - c)))
      (windows c s hs).1 (windows c s hs).2.1 else 0
  have hη (c : E) (s : ℝ) (x : E) (hs : 0 < s) : η c s x = (φ (s⁻¹ • (x - c)) : ℂ) := by
    dsimp only [η]
    rw [dite_eq_left hs]
    rfl
  have hSupp : tsupport φ ⊆ closedBall (0 : E) (R + 2) := by
    have h := (windows 0 1 one_pos).2.2.2.1
    simpa only [inv_one, sub_zero, one_smul, mul_one] using h.trans ball_subset_closedBall
  obtain ⟨v, hv, testBound⟩ := symbolFactor (J := J)
    φ hφ (R + 2) (R + 3) R (by linarith) (by linarith) (by linarith) hR hSupp
  refine ⟨max u.toReal v,hv.trans (le_max_right _ _),Θ,?_⟩
  intro L M Ms Mf hL hM hs hf cut hCut ℓ hℓ hℓ₁ G hG
  obtain ⟨D₁, hD₁, coefficientBound⟩ := coeff L M hL cut hCut Mf hf
  obtain ⟨D₂, hD₂, testBoundAtScale⟩ :=
    testBound (ENNReal.ofReal M) ENNReal.ofReal_lt_top Ms hs
      (ENNReal.ofReal L) ENNReal.ofReal_lt_top ℓ hℓ hℓ₁ G hG
  rw [ENNReal.toReal_ofReal hM] at testBoundAtScale
  let A₁ := u * ENNReal.ofReal L * ENNReal.ofReal Mf
  let A₂ := v * M * Ms
  have hA₂ : 0 ≤ A₂ := mul_nonneg (mul_nonneg hv hM) hs
  have combine : A₁ + ENNReal.ofReal A₂ ≤ ENNReal.ofReal (rate (max u.toReal v) M Ms L Mf) :=
    combineRates u v M Ms L Mf hu hv hM hs hL hf
  refine ⟨D₁ + D₂, ENNReal.add_lt_top.mpr ⟨hD₁, hD₂⟩, ?_⟩
  intro C hSmooth hCompact hSymm hGrad hValue a β K hK hβ hOff hHigh hOdd hHom hMaBudget hSphere
    B B₀ hB₀ comparison
  let S (a d : Index) (i j k : J) := compactRealSchwartz (C a d i j k) (hSmooth a d i j k) (hCompact a d i j k)
  have hS (a d : Index) (i j k : J) (x : E) : S a d i j k x = (C a d i j k x : ℂ) := rfl
  have hSize (a d : Index) (i j k : J) : eLpNorm (S a d i j k : E → ℂ) ⊤ volume ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top (S a d i j k).continuous.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    exact Eventually.of_forall fun x => by rw [hS, Complex.norm_real]; exact hValue a d i j k x
  have hDerivative (a d : Index) (i j k : J) :
      eLpNorm (fderiv ℝ (S a d i j k : E → ℂ)) ⊤ volume ≤ ENNReal.ofReal L := by
    have hCont : Continuous (fderiv ℝ (S a d i j k : E → ℂ)) :=
      (S a d i j k).smooth'.continuous_fderiv (by norm_num)
    rw [eLpNorm_exponent_top hCont.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    refine Eventually.of_forall fun x => ?_
    have hOp : ‖fderiv ℝ (S a d i j k : E → ℂ) x‖ = ‖fderiv ℝ (C a d i j k) x‖ := by
      rw [norm_fderiv_one_jet, norm_fderiv_one_jet]
      exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hSmooth a d i j k).contDiffAt (by simp)
    rw [hOp]
    exact hGrad a d i j k x
  have remainder := comparison (fun c => η c ℓ) (fun c x => hη c ℓ x hℓ)
  have testEstimate := testBoundAtScale S
    (fun a d i j k => by simp only [S, hSymm a d i j k]) hSize hDerivative
    a β K hK hβ hOff hHigh hOdd (fun x t ht ξ => hHom t ht x ξ) hMaBudget
    η hη (fun u => (B u : E → ℂ)) (fun c u => (B₀ c u : E → ℂ)) remainder
  intro c z hc hz X Y w w₀
  let χ := η c ℓ
  let win (i : J) := (-Complex.I) • energyProduct χ
    (B (energyProduct χ (z.val i)) - B₀ c (energyProduct χ (z.val i)))
  have winAction (i : J) (x : E) : win i x = (-Complex.I) *
      sandwichedScalarTest χ (fun v => (B v : E → ℂ) - (B₀ c v : E → ℂ)) (z.val i) x := by
    simp only [win, smul_apply, smul_eq_mul, energyProduct_apply, sub_apply,
      sandwichedScalarTest, Pi.sub_apply]
  have centerSupport (i : J) : tsupport (z.val i : E → ℂ) ⊆ ball c (R * ℓ) := by
    apply (closure_mono ?_).trans hz
    intro x hx
    change z.val i x ≠ 0 at hx
    change fieldValueArray z.val x ≠ 0
    intro he
    exact hx (congrArg (fun w => w i) he)
  have χone (x : E) (hx : x ∈ ball c (R * ℓ)) : χ x = 1 := by
    have hBall : x ∈ closedBall c ((R + 1) * ℓ) :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by nlinarith))) hx
    have one : φ (ℓ⁻¹ • (x - c)) = 1 := (windows c ℓ hℓ).2.2.1 x hBall
    rw [hη c ℓ x hℓ, one, Complex.ofReal_one]
  let U (i : J) : SchwartzMap E ℂ := (-Complex.I) • B (z.val i)
  let V (i : J) : SchwartzMap E ℂ := (-Complex.I) • B₀ c (z.val i)
  let Q (u : SchwartzMap E ℂ) (x : E) := (-Complex.I) * (B u x - B₀ c u x)
  have localized (i : J) : (win i : E → ℂ) = sandwichedScalarTest χ Q (z.val i) := by
    funext x
    rw [winAction i x]
    simp only [sandwichedScalarTest, Pi.sub_apply, Q]
    ring
  have raw (i : J) : Q (z.val i) = fun x => U i x - V i x := by
    funext x
    simp only [U, V, Q, smul_apply, smul_eq_mul, mul_sub]
  have hEnergy := testEstimate c z.val z.property hz win winAction
  rw [principalPatchTestEnergy, (principal_variation_action_derivatives S z.val (fun i => win i)
    (fun i => schwartz_bounded_coordinate_jet (win i))).1.deriv] at hEnergy
  have hWindow := principal_variation_integral_sandwiched_test (fun a d i j k => S a d i j k)
    z.val Q χ (ball c (R * ℓ)) isOpen_ball centerSupport χone
  simp only [localized] at hEnergy
  rw [hWindow] at hEnergy
  simp only [raw] at hEnergy
  have hLeading : ENNReal.ofReal (A₂ * ℓ * euclideanFieldGradientL3 z.val ^ 3) =
      ENNReal.ofReal A₂ * ENNReal.ofReal ℓ * X ^ 3 := by
    rw [ENNReal.ofReal_mul (mul_nonneg hA₂ hℓ.le), ENNReal.ofReal_mul hA₂, euclideanFieldGradientL3,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (euclideanFieldGradientNorm_lt_top z.val).ne]
  rw [hLeading] at hEnergy
  have hTest : ‖realPrincipalVariation C z.val w - realPrincipalVariation C z.val w₀‖ₑ ≤
      ENNReal.ofReal A₂ * ENNReal.ofReal ℓ * X ^ 3 + D₂ * Y * X ^ 2 := by
    have h := norm_real_principal_variation_sub_le S z.val U V
    have hCeq : (fun a d i j k => (S a d i j k : E → ℂ)) =
        fun a d i j k x => (C a d i j k x : ℂ) := by
      funext a d i j k x
      exact hS a d i j k x
    have hUeq : w = fun i => (U i : E → ℂ) := by
      funext i x
      simp only [w, U, smul_apply, smul_eq_mul]
    have hVeq : w₀ = fun i => (V i : E → ℂ) := by
      funext i x
      simp only [w₀, V, smul_apply, smul_eq_mul]
    simp only [realPrincipalVariation, hUeq, hVeq]
    rw [← hCeq]
    exact h.trans hEnergy
  have hCoefficient := (coefficientBound C hSmooth hSymm hGrad hValue
    c (a c) (hSphere c) (fun t ht ξ => hHom t ht c ξ) (hOdd c) hc ℓ hℓ z hz).2.2
  have hFrozen : ‖realPrincipalVariation C z.val w₀ -
      realPrincipalVariation (fun a d i j k _ => C a d i j k c) z.val w₀‖ₑ ≤
      A₁ * ENNReal.ofReal ℓ * X ^ 3 + D₁ * Y * X ^ 2 := by
    simpa only [realPrincipalVariation, w₀, hB₀] using hCoefficient
  let x := realPrincipalVariation C z.val w
  let y := realPrincipalVariation C z.val w₀
  let t := realPrincipalVariation (fun a d i j k _ => C a d i j k c) z.val w₀
  change ‖x - t‖ₑ ≤ _
  rw [show x - t = (x - y) + (y - t) by ring]
  refine ((eNorm_add_le _ _).trans (add_le_add hTest hFrozen)).trans ?_
  calc
    _ = (A₁ + ENNReal.ofReal A₂) * ENNReal.ofReal ℓ * X ^ 3 + (D₁ + D₂) * Y * X ^ 2 := by ring
    _ ≤ _ := by gcongr

end AnalysisFormalization.QuantitativeFreezing.PrincipalBounds

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
namespace AnalysisFormalization.QuantitativeFreezing.PrincipalBounds
open AnalysisFormalization.A03 AnalysisFormalization.V03

open Filter Function MeasureTheory Metric Set AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview (fieldValueArray)
open scoped ContDiff ComplexConjugate ENNReal Topology

/-- Uniform local freezing from a prescribed physical left-gap bound. The
amplitude comparison supplies this intermediate bound in the P2 theorem. -/
theorem gapFactor
    {J : Type} [Fintype J]
    (R : ℝ) (hR : 0 < R) :
    ∃ k : ℝ, 0 ≤ k ∧
      ∀ L M Ma Ms Mf : ℝ, 0 ≤ L → 0 ≤ M → 0 ≤ Ma → 0 ≤ Ms → 0 ≤ Mf →
      ∀ (cut : SchwartzMap E ℂ), (∀ ξ, ((cut ξ).re : ℂ) = cut ξ) →
      ∀ hEven : (∀ ξ, fixedRadianProfile cut (-ξ) = fixedRadianProfile cut ξ),
      (∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1) →
      (∀ ξ, 1 < ‖ξ‖ → fixedRadianProfile cut ξ = 0) →
      ∀ (U : Set E), IsOpen U →
      ∀ (P Rb : ℝ) (hP : 0 < P) (hRP : Rb < P)
        (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρSupport : tsupport ρ ⊆ ball (0 : E) P)
        (hρOne : ∀ x ∈ closedBall (0 : E) Rb, ρ x = 1),
      ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 →
      ∀ gapBudget : ℝ≥0∞, gapBudget < ⊤ → ∀ lowerSize : ℝ≥0∞, lowerSize < ⊤ →
      ∃ Dℓ : ℝ, 0 ≤ Dℓ ∧
      ∀ (C : Index → Index → J → J → J → E → ℝ)
        (hSmooth : ∀ a d i j k, ContDiff ℝ ∞ (C a d i j k))
        (hCompact : ∀ a d i j k, HasCompactSupport (C a d i j k))
        (hSymm : ∀ a d i j k, C a d i j k = C d a i k j)
        (hGrad : ∀ a d i j k x, ‖fderiv ℝ (C a d i j k) x‖ ≤ L)
        (hValue : ∀ a d i j k x, ‖C a d i j k x‖ ≤ M)
        (C₀ : J × J × J → SchwartzMap E ℂ) (C₁ : Index × J × J × J → SchwartzMap E ℂ)
        (lowerBudget : lowerCubicCoefficientSeminorm C₀ C₁ ≤ lowerSize)
        (T : SymmetricTrilinearAction (RealEnergyField J))
        (T₀ : E → SymmetricTrilinearAction (RealEnergyField J))
        (hDiag : ∀ v, T.action v v v = realPrincipalCubicPolynomial C v.val + lowerCubicPolynomial C₀ C₁ v.val)
        (hFrozenDiag : ∀ c v, (T₀ c).action v v v =
          realPrincipalCubicPolynomial (fun a d i j k _ => C a d i j k c) v.val)
        (a : E → E → ℝ) (haSmooth : ContDiffOn ℝ ∞ (uncurry a) {p : E × E | p.2 ≠ 0})
        (haSupport : ∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0)
        (hOdd : ∀ x ξ, a x (-ξ) = -a x ξ)
        (hHom : ∀ t : ℝ, 0 < t → ∀ x ξ, a x (t • ξ) = t * a x ξ)
        (hMaBudget : PrincipalSymbolJetBudget a Ma) (_ms : Mixed a Ms)
        (B BRep : SchwartzMap E ℂ → SchwartzMap E ℂ)
        (gap : SchwartzOrderZeroJetBound (fun u =>
          (BRep u : E → ℂ) - radianLeftQuantization (fun x ξ => (a x ξ : ℂ)) u) gapBudget gapBudget)
        (hLocal : ∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ U →
          EqOn (fun x => B u x) (fun x => BRep u x) U)
        (hReal : ∀ u : SchwartzMap E ℂ, (∀ x, conj (u x) = u x) →
          ∀ x, conj ((-Complex.I) * B u x) = (-Complex.I) * B u x),
        ∃ (B₀ : E → SchwartzMap E ℂ → SchwartzMap E ℂ)
          (hB₀ : ∀ c u, (B₀ c u : E → ℂ) = radianAction (fixedInfraredSymbol cut 0 (a c)) u),
          let hFrozenReal : ∀ c (u : SchwartzMap E ℂ), (∀ x, conj (u x) = u x) →
            ∀ x, conj ((-Complex.I) * B₀ c u x) = (-Complex.I) * B₀ c u x := fun c u hu x => by
              rw [congrFun (hB₀ c u) x]
              exact radianSkewAction_fixedInfrared_preserves_real cut hEven (a c) (hOdd c) u hu x
            ∀ (c : E) (z : RealEnergyField J), AtCenter (a c) Mf → ball c (R * ℓ) ⊆ U →
              tsupport (fieldValueArray z.val) ⊆ ball c (R * ℓ) →
              |T.action z z (realSkewCubicTest B hReal z) -
                (T₀ c).action z z (realSkewCubicTest (B₀ c) (hFrozenReal c) z)| ≤
                rate k M Ms L Mf * ℓ * euclideanFieldGradientL3 z.val ^ 3 +
                Dℓ * A03.euclideanFieldValueL3 z.val * euclideanFieldGradientL3 z.val ^ 2 := by
  obtain ⟨k,hk,Θ,choosePrincipal⟩ := principalFactor (J := J) R hR
  refine ⟨k,hk,?_⟩
  intro L M Ma Ms Mf hL hM hMa hs hf cut hCut hEven hLow hHigh U hU
  let A := ENNReal.ofReal (rate k M Ms L Mf)
  have hA : A < ⊤ := ENNReal.ofReal_lt_top
  intro P Rb hP hRP ρ hρ hρSupport hρOne ℓ hℓ hℓle gapBudget hGapFin lowerSize hLowerFin
  have zeroReal (ξ : E) : (((0 : SchwartzMap E ℂ) ξ).re : ℂ) = (0 : SchwartzMap E ℂ) ξ := by simp
  obtain ⟨G, hG, comparison⟩ := exists_affine_original_test_comparison_W13_uniform
    P Rb hP hRP ρ hρ hρSupport hρOne Ma hMa gapBudget gapBudget hGapFin hGapFin cut 0 hCut zeroReal Θ ℓ hℓ
  obtain ⟨E₀, hE₀, principalBound⟩ := choosePrincipal L M Ms Mf hL hM hs hf cut hCut ℓ hℓ hℓle G hG
  obtain ⟨K, hK, valueBound⟩ := CompactScalarWeylTest.exists_action_value_L3_bound_of_left_gap_uniform
    P Rb hP hRP ρ hρ hρSupport hρOne Ma hMa gapBudget hGapFin
  obtain ⟨Dℓ, hDℓ, complete⟩ := completeAt (J := J)
    R ℓ hR hℓ hℓle A E₀ K lowerSize hA hE₀ hK hLowerFin
  refine ⟨Dℓ, hDℓ, ?_⟩
  intro C hSmooth hCompact hSymm hGrad hValue C₀ C₁ lowerBudget T T₀ hDiag hFrozenDiag
    a haSmooth haSupport hOdd hHom hMaBudget mix B BRep gap hLocal hReal
  let β := fun x => fixedInfraredSymbol cut 0 (a x)
  obtain ⟨hβ, ha, budget, sphere⟩ :=
    compact_local_principal_symbol_data_of_budget a Rb haSmooth haSupport hHom cut hLow hHigh Ma hMaBudget
  have hMatch (x ξ : E) (hξ : 1 < ‖ξ‖) : β x ξ = a x ξ :=
    fixedInfraredSymbol_outside cut 0 (a x) ξ (hHigh ξ hξ) (by simp [fixedRadianProfile])
  have hOff (x : E) (hx : x ∉ closedBall (0 : E) Rb) (ξ : E) : β x ξ = 0 := by
    simp [β, fixedInfraredSymbol, haSupport x ξ hx, fixedRadianProfile]
  have frozen (c : E) := exists_order_one_frozen_schwartz_action (a c) (β c) (sphere c).1
    (hβ.comp (contDiff_const.prodMk contDiff_id)) (fun t ht ξ => hHom t ht c ξ) (hMatch c)
  choose B₀ hB₀ using frozen
  refine ⟨B₀,hB₀,?_⟩
  intro hFrozenReal
  let F (u : SchwartzMap E ℂ) := ((BRep u : E → ℂ) - radianLeftQuantization (fun x ξ => (a x ξ : ℂ)) u)
  have split (u : SchwartzMap E ℂ) :
      (BRep u : E → ℂ) = radianLeftQuantization (fun x ξ => (a x ξ : ℂ)) u + F u := by
    dsimp only [F]
    abel
  have principal := principalBound C hSmooth hCompact hSymm hGrad hValue
    a β _ (isCompact_closedBall _ _) hβ hOff hMatch hOdd hHom mix (fun c => (sphere c).1) BRep B₀ hB₀
    (fun θ shape c => by
      simpa only [hB₀] using comparison a haSupport ha hHom budget
        (fun u => (BRep u : E → ℂ)) F split gap θ shape c)
  have values := valueBound a haSupport ha hHom budget BRep gap
  have hEstimate := complete C C₀ C₁ lowerBudget (fun c => AtCenter (a c) Mf) BRep B₀ principal values
  have hMeas (a d : Index) (i j k : J) : Measurable (C a d i j k) := (hSmooth a d i j k).continuous.measurable
  intro c z center hPatch hz
  have hSupport (i : J) : tsupport (z.val i : E → ℂ) ⊆ U := by
    apply (closure_mono ?_).trans (hz.trans hPatch)
    intro x hx
    change z.val i x ≠ 0 at hx
    change fieldValueArray z.val x ≠ 0
    intro h
    exact hx (congrArg (fun v => v i) h)
  let w (i : J) := (-Complex.I) • BRep (z.val i)
  have hAgreement (i : J) :
      EqOn (fun x => (realSkewCubicTest B hReal z).val i x) (fun x => w i x) U := by
    intro x hx
    simp only [realSkewCubicTest, w, smul_apply, smul_eq_mul,
      hLocal (z.val i) (hSupport i) hx]
  rw [symmetricAction_test_of_diagonal C hMeas M hValue C₀ C₁ T hDiag z,
    symmetricFrozenAction_test_of_diagonal C c M (fun a d i j k => hValue a d i j k c) (T₀ c) (hFrozenDiag c) z,
    realCompleteCubicTest_eq_of_local_test_agreement C C₀ C₁ z.val (realSkewCubicTest B hReal z).val w hU
      hSupport hAgreement]
  have hval : A.toReal = rate k M Ms L Mf := ENNReal.toReal_ofReal (rate_nonneg hk hM hs hL hf)
  have out := hEstimate c z center hz
  rw [hval] at out
  exact out

end AnalysisFormalization.QuantitativeFreezing.PrincipalBounds

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
namespace AnalysisFormalization.QuantitativeFreezing.PrincipalBounds
open Filter Function MeasureTheory Metric Set AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview
open AnalysisFormalization.A03 AnalysisFormalization.V03 AnalysisFormalization.V03.Palatini
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology BigOperators AnalysisFormalization.A03
open AnalysisFormalization.QuantitativeFreezing.InfraredBounds AnalysisFormalization.QuantitativeFreezing.ChartModel
open AnalysisFormalization.A02.FrequencySplit.CMBilinearDual (schwartzBump schwartzBump_apply)
open AnalysisFormalization.V03.Palatini.InfraredCubicEstimates

/-- The operator gap and infrared correction only enter the secondary term. -/
theorem leftFactor {J : Type} [Fintype J]
    (R : ℝ) (hR : 0 < R) :
    ∃ k : ℝ, 0 ≤ k ∧
      ∀ L M Ma Ms Mf : ℝ, 0 ≤ L → 0 ≤ M → 0 ≤ Ma → 0 ≤ Ms → 0 ≤ Mf →
      ∀ (cut : SchwartzMap E ℂ), (∀ ξ, ((cut ξ).re : ℂ) = cut ξ) →
      (∀ ξ, fixedRadianProfile cut (-ξ) = fixedRadianProfile cut ξ) →
      (∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1) →
      (∀ ξ, 1 < ‖ξ‖ → fixedRadianProfile cut ξ = 0) →
      ∀ (U : Set E), IsOpen U →
      ∀ (ℓ : ℝ), 0 < ℓ → ℓ ≤ 1 →
      ∀ Rb RK H : ℝ, 1 ≤ H →
      ∀ (Lo Reg Tail Ker Mlower : ℝ≥0),
      ∃ D : ℝ, 0 ≤ D ∧
      ∀ (C : Index → Index → J → J → J → E → ℝ)
        (_hSmooth : ∀ a d i j k, ContDiff ℝ ∞ (C a d i j k))
        (_hCompact : ∀ a d i j k, HasCompactSupport (C a d i j k))
        (_hSymm : ∀ a d i j k, C a d i j k = C d a i k j)
        (_hGrad : ∀ a d i j k x, ‖fderiv ℝ (C a d i j k) x‖ ≤ L)
        (_hValue : ∀ a d i j k x, ‖C a d i j k x‖ ≤ M)
        (a : E → E → ℝ)
        (b K : E → E → ℂ) (_full : ClassicalRadianLeftData b a Rb H)
        (_ks : ContDiff ℝ 1 (uncurry K))
        (_support : ∀ x y, x ∉ closedBall (0 : E) RK ∨ y ∉ closedBall (0 : E) RK → K x y = 0)
        (_lo : RadianFiniteSymbolBudgetOn {ξ | ‖ξ‖ ≤ H} b Lo)
        (_reg : RadianFiniteSymbolBudgetOn {ξ | ‖ξ‖ ≤ H}
          (fun x ξ => (fixedInfraredSymbol cut 0 (a x) ξ : ℂ)) Reg)
        (_tail : RadianFiniteSymbolBudgetOn {ξ | H < ‖ξ‖} (fun x ξ => b x ξ - (a x ξ : ℂ)) Tail)
        (_kernel : CompactKernelC1Budget K Ker)
        (_hOdd : ∀ x ξ, a x (-ξ) = -a x ξ)
        (_hHom : ∀ t : ℝ, 0 < t → ∀ x ξ, a x (t • ξ) = t * a x ξ)
        (_hMaBudget : PrincipalSymbolJetBudget a Ma) (_ms : Mixed a Ms)
        (θ : SchwartzMap E ℂ) (_one : ∀ x ∈ U, θ x = 1)
        (B : SchwartzMap E ℂ → SchwartzMap E ℂ)
        (_left : ∀ u, sandwichedScalarTest θ (fun v => (B v : E → ℂ)) u = classicalLocalLeftAction b K u)
        (hReal : ∀ u : SchwartzMap E ℂ, (∀ x, conj (u x) = u x) →
          ∀ x, conj ((-Complex.I) * B u x) = (-Complex.I) * B u x)
        (C₀ : J × J × J → SchwartzMap E ℂ) (C₁ : Index × J × J × J → SchwartzMap E ℂ)
        (_lowerBudget : lowerCubicCoefficientSeminorm C₀ C₁ ≤ (Mlower : ℝ≥0∞))
        (T : SymmetricTrilinearAction (RealEnergyField J)) (T₀ : E → SymmetricTrilinearAction (RealEnergyField J))
        (_hDiag : ∀ v, T.action v v v = realPrincipalCubicPolynomial C v.val + lowerCubicPolynomial C₀ C₁ v.val)
        (_hFrozenDiag : ∀ c v, (T₀ c).action v v v =
          realPrincipalCubicPolynomial (fun a d i j k _ => C a d i j k c) v.val),
        ∀ (c : E) (z : RealEnergyField J), AtCenter (a c) Mf → ball c (R * ℓ) ⊆ U →
          tsupport (fieldValueArray z.val) ⊆ ball c (R * ℓ) →
          |T.action z z (realSkewCubicTest B hReal z) - testAt C c (a c) z.val| ≤
            rate k M Ms L Mf * ℓ * euclideanFieldGradientL3 z.val ^ 3 +
            D * A03.euclideanFieldValueL3 z.val * euclideanFieldGradientL3 z.val ^ 2 := by
  obtain ⟨k,hk,applyGap⟩ := gapFactor (J := J) R hR
  refine ⟨k,hk,?_⟩
  intro L M Ma Ms Mf hL hM hMa hs hf cut hCut hEven hLow hHigh U hU
  have scale := applyGap L M Ma Ms Mf hL hM hMa hs hf cut hCut hEven hLow hHigh U hU
  obtain ⟨E₁, positive, compare⟩ := infraredRemoval (J := J) R M Ma hR hMa cut hCut
  intro ℓ hℓ le Rb RK H hH Lo Reg Tail Ker Mlower
  let s := max 1 Rb
  have hs : 0 < s := zero_lt_one.trans_le (le_max_left _ _)
  have rs : Rb ≤ s := le_max_right _ _
  let ρ : ContDiffBump (0 : E) := ⟨s, s+1, hs, by linarith⟩
  have compact : tsupport (ρ : E → ℝ) ⊆ ball 0 (s+2) := by
    rw [ρ.tsupport_eq]
    exact closedBall_subset_ball (by change s+1 < s+2; linarith)
  have flat (x : E) (hx : x ∈ closedBall (0:E) Rb) : ρ x = 1 :=
    ρ.one_of_mem_closedBall (closedBall_subset_closedBall rs hx)
  have out (ξ : E) (h : H < ‖ξ‖) := hHigh ξ (hH.trans_lt h)
  obtain ⟨F,fin,operator⟩ := exists_classical_local_left_homogeneous_difference_W13_uniform
    (s+2) Rb H RK (by linarith) (by linarith) ρ ρ.contDiff compact flat
    cut hCut hLow out Ma hMa Lo Reg Tail Ker Lo.coe_nonneg Reg.coe_nonneg Tail.coe_nonneg Ker.coe_nonneg
  obtain ⟨D,hD,uniform⟩ := scale (s+2) Rb (by linarith) (by linarith) ρ ρ.contDiff compact flat
    ℓ hℓ le F fin Mlower ENNReal.coe_lt_top
  refine ⟨D + E₁, add_nonneg hD positive, ?_⟩
  intro C hSmooth hCompact hSymm hGrad hValue a b K full ks support lo reg tail kernel
    hOdd hHom hMaBudget mix θ one B left hReal C₀ C₁ lowerBudget T T₀ hDiag hFrozenDiag c z center region supp
  have haSmooth := full.principalSmooth
  have joint := principal_real_smooth a haSmooth
  obtain ⟨_,freq,budget,_⟩ := compact_local_principal_symbol_data_of_budget a Rb joint
    full.principalSupport hHom cut hLow hHigh Ma hMaBudget
  let BRep (u : SchwartzMap E ℂ) := energyProduct θ (B (energyProduct θ u))
  have coincide (u : SchwartzMap E ℂ) : (BRep u : E → ℂ) = classicalLocalLeftAction b K u := by
    rw [← left u]
    funext x
    simp only [BRep,energyProduct_apply,sandwichedScalarTest]
  have gap : SchwartzOrderZeroJetBound (fun u => (BRep u : E → ℂ) -
      radianLeftQuantization (fun x ξ => (a x ξ : ℂ)) u) F F := by
    simp_rw [coincide]
    exact operator b a full freq hHom budget lo reg tail K ks support kernel
  have loc : ∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ U →
      EqOn (fun x => B u x) (fun x => BRep u x) U := by
    intro u hu x hx
    have input : energyProduct θ u = u := by
      ext y
      rw [energyProduct_apply]
      by_cases hy : y ∈ U
      · rw [one y hy, one_mul]
      · have hz : u y = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hy (hu ht))
        rw [hz, mul_zero]
    simp [BRep,energyProduct_apply,input,one x hx]
  obtain ⟨B₀,hB₀,estimate⟩ := uniform C hSmooth hCompact hSymm hGrad hValue C₀ C₁
    lowerBudget T T₀ hDiag hFrozenDiag a joint full.principalSupport hOdd hHom hMaBudget mix B BRep gap loc hReal
  have smooth : ContDiffOn ℝ ∞ (a c) {ξ | ξ ≠ 0} :=
    (principal_real_smooth a haSmooth).comp (f := fun ξ : E => (c,ξ))
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ h => h)
  have diff := (compare C c (fun i j k l m => hValue i j k l m c) (a c) smooth
    (fun t ht => hHom t ht c) (fun n hn => hMaBudget.2 n (hn.trans (by decide)) c)
    ℓ hℓ z.val supp).2
  have base := estimate c z center region supp
  rw [symmetricFrozenAction_test_of_diagonal C c M (fun i j k l m => hValue i j k l m c)
    (T₀ c) (hFrozenDiag c) z] at base
  have shift (h : ∀ u : SchwartzMap E ℂ, (∀ x, conj (u x) = u x) →
      ∀ x, conj ((-Complex.I) * B₀ c u x) = (-Complex.I) * B₀ c u x) :
      realFrozenCubicTest C c z.val (realSkewCubicTest (B₀ c) h z).val =
        testAt C c (fixedInfraredSymbol cut 0 (a c)) z.val := by
    unfold realFrozenCubicTest testAt
    have identity : (fun i => ((realSkewCubicTest (B₀ c) h z).val i : E → ℂ)) =
        fun i => radianSkewAction (fixedInfraredSymbol cut 0 (a c)) (z.val i) := by
      funext i x
      change (-Complex.I) * B₀ c (z.val i) x = _
      rw [congrFun (hB₀ c (z.val i)) x]
      rfl
    rw [identity]
  rw [shift] at base
  exact (abs_sub_le _ _ _).trans ((add_le_add base diff).trans_eq (by ring))

theorem windowFactor {J : Type} [Fintype J]
    (R : ℝ) (hR : 0 < R) :
    ∃ k : ℝ, 0 ≤ k ∧
      ∀ L M Ma Ms Mf : ℝ, 0 ≤ L → 0 ≤ M → 0 ≤ Ma → 0 ≤ Ms → 0 ≤ Mf →
      ∀ (Rb : ℝ) (U : Set E), IsOpen U →
    ∀ (a : E → E → ℝ),
      (ContDiffOn ℝ ∞ (fun p : E × E => (a p.1 p.2 : ℂ)) radianPuncturedSymbolDomain) →
      (∀ x ξ, x ∉ closedBall (0:E) Rb → a x ξ = 0) →
      (∀ x ξ, a x (-ξ) = -a x ξ) →
      (∀ t : ℝ, 0 < t → ∀ x ξ, a x (t • ξ) = t * a x ξ) →
      PrincipalSymbolJetBudget a Ma → Mixed a Ms → ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 →
      ∀ RK H : ℝ, 1 ≤ H →
      ∀ (b K : E → E → ℂ), ClassicalRadianLeftData b a Rb H →
      ContDiff ℝ 1 (uncurry K) →
      (∀ x y, x ∉ closedBall (0 : E) RK ∨ y ∉ closedBall (0 : E) RK → K x y = 0) →
      ∀ (C₀ : J × J × J → SchwartzMap E ℂ) (C₁ : Index × J × J × J → SchwartzMap E ℂ),
      ∃ D : ℝ, 0 ≤ D ∧
      ∀ (C : Index → Index → J → J → J → E → ℝ)
        (_hSmooth : ∀ a d i j k, ContDiff ℝ ∞ (C a d i j k))
        (_hCompact : ∀ a d i j k, HasCompactSupport (C a d i j k))
        (_hSymm : ∀ a d i j k, C a d i j k = C d a i k j)
        (_hGrad : ∀ a d i j k x, ‖fderiv ℝ (C a d i j k) x‖ ≤ L)
        (_hValue : ∀ a d i j k x, ‖C a d i j k x‖ ≤ M)
        (θ : SchwartzMap E ℂ) (_one : ∀ x ∈ U, θ x = 1)
        (B : SchwartzMap E ℂ → SchwartzMap E ℂ)
        (_left : ∀ u, sandwichedScalarTest θ (fun v => (B v : E → ℂ)) u = classicalLocalLeftAction b K u)
        (hReal : ∀ u : SchwartzMap E ℂ, (∀ x, conj (u x) = u x) →
          ∀ x, conj ((-Complex.I) * B u x) = (-Complex.I) * B u x)
        (T : SymmetricTrilinearAction (RealEnergyField J)) (T₀ : E → SymmetricTrilinearAction (RealEnergyField J))
        (_hDiag : ∀ v, T.action v v v = realPrincipalCubicPolynomial C v.val + lowerCubicPolynomial C₀ C₁ v.val)
        (_hFrozenDiag : ∀ c v, (T₀ c).action v v v =
          realPrincipalCubicPolynomial (fun a d i j k _ => C a d i j k c) v.val),
        ∀ (c : E) (z : RealEnergyField J), AtCenter (a c) Mf → ball c (R * ℓ) ⊆ U →
          tsupport (fieldValueArray z.val) ⊆ ball c (R * ℓ) →
          |T.action z z (realSkewCubicTest B hReal z) - testAt C c (a c) z.val| ≤
            rate k M Ms L Mf * ℓ * euclideanFieldGradientL3 z.val ^ 3 +
            D * A03.euclideanFieldValueL3 z.val * euclideanFieldGradientL3 z.val ^ 2 := by
  obtain ⟨k,hk,select⟩ := leftFactor (J := J) R hR
  refine ⟨k,hk,?_⟩
  intro L M Ma Ms Mf hL hM hMa hs hf Rb U hU
  let cut := radialFreezingInfraredCutoff
  obtain ⟨hCut,hEven,low,hHigh⟩ := radialFreezingInfraredCutoff_spec
  have hLow : ∀ᶠ ξ in 𝓝 (0:E), fixedRadianProfile cut ξ = 1 := by
    filter_upwards [ball_mem_nhds (0:E) (by norm_num : (0:ℝ) < 1/2)] with ξ h
    exact low ξ (le_of_lt (by simpa only [mem_ball,dist_zero_right] using h))
  have atScale := select L M Ma Ms Mf hL hM hMa hs hf cut hCut hEven hLow hHigh U hU
  intro a smooth supported odd hom principal mix ℓ pos le RK H hH b K data ks support C₀ C₁
  obtain ⟨Lo,hLo,lo⟩ :=
    exists_finite_symbol_budget_on_bounded_frequency Rb H b data.fullSmooth data.fullSupport
  let β := fun x ξ => (fixedInfraredSymbol cut 0 (a x) ξ : ℂ)
  have off (x ξ : E) (hx : x ∉ closedBall (0:E) Rb) : β x ξ = 0 := by
    simp [β,fixedInfraredSymbol,supported x ξ hx,fixedRadianProfile]
  obtain ⟨V,hV,reg⟩ := exists_finite_symbol_budget_on_bounded_frequency Rb H β
    (compact_principal_fixed_infrared_joint_smooth cut a smooth hLow) off
  obtain ⟨F,hF,tail⟩ := data.firstRemainder.exists_finite_budget
  obtain ⟨W,hW,kernel⟩ := exists_compact_kernel_c1_budget RK K ks support
  let Y := lowerCubicCoefficientSeminorm C₀ C₁
  have finite : Y < ⊤ := lowerCubicCoefficientSeminorm_lt_top C₀ C₁
  obtain ⟨D,hD,estimate⟩ := atScale ℓ pos le Rb RK H hH ⟨Lo,hLo⟩ ⟨V,hV⟩ ⟨F,hF⟩ ⟨W,hW⟩ Y.toNNReal
  refine ⟨D,hD,?_⟩
  intro C s compact symm grad val θ one B left real Ctest frozen diag fdiag
  exact estimate C s compact symm grad val a b K data ks support lo reg tail kernel odd hom principal mix
    θ one B left real C₀ C₁ (ENNReal.coe_toNNReal finite.ne).ge Ctest frozen diag fdiag

end AnalysisFormalization.QuantitativeFreezing.PrincipalBounds

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
namespace AnalysisFormalization.QuantitativeFreezing.PrincipalBounds
open Filter Function MeasureTheory Metric Set AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview
open AnalysisFormalization.A03 AnalysisFormalization.V03 AnalysisFormalization.V03.Palatini
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology BigOperators AnalysisFormalization.A03
open AnalysisFormalization.QuantitativeFreezing.InfraredBounds AnalysisFormalization.QuantitativeFreezing.ChartModel
open AnalysisFormalization.A02.FrequencySplit.CMBilinearDual (schwartzBump schwartzBump_apply)
open AnalysisFormalization.V03.Palatini.InfraredCubicEstimates

/-- Restore the homogeneous field on the ball. Only the symbol at its center
uses the frozen angular bound. -/
theorem chartFactor {J : Type} [Fintype J]
    (R : ℝ) (hR : 0 < R) :
    ∃ k : ℝ, 0 ≤ k ∧
      ∀ L M Ma Ms Mf : ℝ, 0 ≤ L → 0 ≤ M → 0 ≤ Ma → 0 ≤ Ms → 0 ≤ Mf →
      ∀ (ψ ρ σ : ContDiffBump (0:E)), ψ.rOut ≤ ρ.rIn → ρ.rOut < σ.rIn →
    ∀ (a : E → E → ℝ),
    (ContDiffOn ℝ ∞ (uncurry a) (closedBall (0:E) σ.rOut ×ˢ {ξ : E | ξ ≠ 0})) →
    (∀ x ∈ closedBall (0:E) ψ.rOut, ∀ ξ, a x (-ξ) = -a x ξ) →
    (∀ t : ℝ, 0 < t → ∀ x ∈ closedBall (0:E) ψ.rOut, ∀ ξ, a x (t • ξ) = t * a x ξ) →
    PrincipalSymbolJetBudget (windowPrincipal ψ a) Ma → Mixed (windowPrincipal ψ a) Ms →
    ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 →
      ∀ H : ℝ, 1 ≤ H →
      ∀ (F : E → E → E → ℂ) (K : E → E → ℂ) (B : SchwartzMap E ℂ → SchwartzMap E ℂ),
      LocalChartData ψ ρ σ H F a K B →
      ∀ (C₀ : J × J × J → SchwartzMap E ℂ) (C₁ : Index × J × J × J → SchwartzMap E ℂ),
      ∃ D : ℝ, 0 ≤ D ∧
      ∀ (C : Index → Index → J → J → J → E → ℝ)
        (_hSmooth : ∀ a d i j k, ContDiff ℝ ∞ (C a d i j k))
        (_hCompact : ∀ a d i j k, HasCompactSupport (C a d i j k))
        (_hSymm : ∀ a d i j k, C a d i j k = C d a i k j)
        (_hGrad : ∀ a d i j k x, ‖fderiv ℝ (C a d i j k) x‖ ≤ L)
        (_hValue : ∀ a d i j k x, ‖C a d i j k x‖ ≤ M)
        (hReal : ∀ u : SchwartzMap E ℂ, (∀ x, conj (u x) = u x) →
          ∀ x, conj ((-Complex.I) * B u x) = (-Complex.I) * B u x)
        (T : SymmetricTrilinearAction (RealEnergyField J)) (T₀ : E → SymmetricTrilinearAction (RealEnergyField J))
        (_hDiag : ∀ v, T.action v v v = realPrincipalCubicPolynomial C v.val + lowerCubicPolynomial C₀ C₁ v.val)
        (_hFrozenDiag : ∀ c v, (T₀ c).action v v v =
          realPrincipalCubicPolynomial (fun a d i j k _ => C a d i j k c) v.val),
        ∀ (c : E) (z : RealEnergyField J), AtCenter (a c) Mf → ball c (R * ℓ) ⊆ ball (0:E) ψ.rIn →
          tsupport (fieldValueArray z.val) ⊆ ball c (R * ℓ) →
          ∃ w : RealEnergyField J,
            (∀ i x, x ∈ ball c (R * ℓ) → w.val i x = radianSkewAction (a c) (z.val i) x) ∧
            |T.action z z (realSkewCubicTest B hReal z) - (T₀ c).action z z w| ≤
              rate k M Ms L Mf * ℓ * euclideanFieldGradientL3 z.val ^ 3 +
              D * A03.euclideanFieldValueL3 z.val * euclideanFieldGradientL3 z.val ^ 2 := by
  obtain ⟨k,hk,select⟩ := windowFactor (J := J) R hR
  refine ⟨k,hk,?_⟩
  intro L M Ma Ms Mf hL hM hMa hs hf ψ ρ σ middle small
  have atScale := select L M Ma Ms Mf hL hM hMa hs hf ψ.rOut (ball (0:E) ψ.rIn) isOpen_ball
  intro a smooth odd hom principal mix
  let p := windowPrincipal ψ a
  have inclusion := middle.trans_lt (ρ.rIn_lt_rOut.trans (small.trans σ.rIn_lt_rOut))
  have ps := windowRegular ψ σ inclusion a smooth
  have support (x ξ : E) (hx : x ∉ closedBall (0:E) ψ.rOut) : p x ξ = 0 := by
    simp [p,windowPrincipal,ψ.zero_of_le_dist (le_of_lt (lt_of_not_ge hx))]
  have oddP (x ξ : E) : p x (-ξ) = -p x ξ := by
    by_cases hx : x ∈ closedBall (0:E) ψ.rOut
    · simp only [p,windowPrincipal,odd x hx,mul_neg]
    · rw [support _ _ hx,support _ _ hx,neg_zero]
  have homP (t : ℝ) (ht : 0 < t) (x ξ : E) : p x (t • ξ) = t * p x ξ := by
    by_cases hx : x ∈ closedBall (0:E) ψ.rOut
    · simp only [p,windowPrincipal,hom t ht x hx,mul_left_comm t]
    · rw [support _ _ hx,support _ _ hx,mul_zero]
  intro ℓ pos le H hH F K B chart C₀ C₁
  obtain ⟨b,data,ks,left⟩ := localChartToLeft ψ ρ σ middle small H hH F a K B chart
  obtain ⟨D,hD,est⟩ := atScale p ps support oddP homP principal mix ℓ pos le ψ.rOut H hH b (freezingWindowKernel ψ K)
    data ks (freezingWindowKernel_support ψ K) C₀ C₁
  refine ⟨D,hD,?_⟩
  intro C s compact symm grad val real T T₀ diag fdiag c z center region supp
  have one (x) (hx : x ∈ ball (0:E) ψ.rIn) : schwartzBump ψ x = 1 := by
    simp [schwartzBump_apply,ψ.one_of_mem_closedBall (ball_subset_closedBall hx)]
  have sc : ContDiffOn ℝ ∞ (p c) {ξ | ξ ≠ 0} :=
    (principal_real_smooth p ps).comp (f := fun ξ : E => (c,ξ))
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ h => h)
  have hr := mul_pos hR pos
  obtain ⟨w,onBall,exactTest⟩ := realizeFrozen C c M (fun a d i j k => val a d i j k c)
    (T₀ c) (fdiag c) (p c) sc (fun t ht => homP t ht c) (oddP c) (R*ℓ) hr z supp
  have eq : p c = a c := by
    funext ξ
    simp [p,windowPrincipal,ψ.one_of_mem_closedBall (ball_subset_closedBall (region (mem_ball_self hr)))]
  have hpc : AtCenter (p c) Mf := eq.symm ▸ center
  have base := est C s compact symm grad val (schwartzBump ψ) one B left real T T₀ diag fdiag c z hpc region supp
  rw [eq] at onBall
  refine ⟨w,onBall,?_⟩
  rw [exactTest]
  exact base

/-- All local real representatives give the same bound. -/
theorem nativeFactor {J : Type} [Fintype J]
    (R : ℝ) (hR : 0 < R) :
    ∃ k : ℝ, 0 ≤ k ∧
      ∀ L M Ma Ms Mf : ℝ, 0 ≤ L → 0 ≤ M → 0 ≤ Ma → 0 ≤ Ms → 0 ≤ Mf →
      ∀ (ψ ρ σ : ContDiffBump (0:E)), ψ.rOut ≤ ρ.rIn → ρ.rOut < σ.rIn →
    ∀ (a : E → E → ℝ),
    (ContDiffOn ℝ ∞ (uncurry a) (closedBall (0:E) σ.rOut ×ˢ {ξ : E | ξ ≠ 0})) →
    (∀ x ∈ closedBall (0:E) ψ.rOut, ∀ ξ, a x (-ξ) = -a x ξ) →
    (∀ t : ℝ, 0 < t → ∀ x ∈ closedBall (0:E) ψ.rOut, ∀ ξ, a x (t • ξ) = t * a x ξ) →
    PrincipalSymbolJetBudget (windowPrincipal ψ a) Ma → Mixed (windowPrincipal ψ a) Ms →
    ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 →
      ∀ H : ℝ, 1 ≤ H →
      ∀ (F : E → E → E → ℂ) (K : E → E → ℂ) (B : SchwartzMap E ℂ → E → ℂ),
      NativeChartData ψ ρ σ H F a K B →
      ∀ (C₀ : J × J × J → SchwartzMap E ℂ) (C₁ : Index × J × J × J → SchwartzMap E ℂ),
      ∃ D : ℝ, 0 ≤ D ∧
      ∀ (C : Index → Index → J → J → J → E → ℝ)
        (_hSmooth : ∀ a d i j k, ContDiff ℝ ∞ (C a d i j k))
        (_hCompact : ∀ a d i j k, HasCompactSupport (C a d i j k))
        (_hSymm : ∀ a d i j k, C a d i j k = C d a i k j)
        (_hGrad : ∀ a d i j k x, ‖fderiv ℝ (C a d i j k) x‖ ≤ L)
        (_hValue : ∀ a d i j k x, ‖C a d i j k x‖ ≤ M)
        (T : SymmetricTrilinearAction (RealEnergyField J)) (T₀ : E → SymmetricTrilinearAction (RealEnergyField J))
        (_hDiag : ∀ v, T.action v v v = realPrincipalCubicPolynomial C v.val + lowerCubicPolynomial C₀ C₁ v.val)
        (_hFrozenDiag : ∀ c v, (T₀ c).action v v v =
          realPrincipalCubicPolynomial (fun a d i j k _ => C a d i j k c) v.val),
        ∀ (c : E) (z : RealEnergyField J), AtCenter (a c) Mf → ball c (R * ℓ) ⊆ ball (0:E) ψ.rIn →
          tsupport (fieldValueArray z.val) ⊆ ball c (R * ℓ) →
          let agrees (v w : RealEnergyField J) :=
            (∀ i x, x ∈ ball c (R * ℓ) → v.val i x = (-Complex.I) * B (z.val i) x) ∧
            (∀ i x, x ∈ ball c (R * ℓ) → w.val i x = radianSkewAction (a c) (z.val i) x)
          (∃ v w, agrees v w) ∧
          ∀ v w, agrees v w →
            |T.action z z v - (T₀ c).action z z w| ≤
              rate k M Ms L Mf * ℓ * euclideanFieldGradientL3 z.val ^ 3 +
              D * A03.euclideanFieldValueL3 z.val * euclideanFieldGradientL3 z.val ^ 2 := by
  obtain ⟨k,hk,select⟩ := chartFactor (J := J) R hR
  refine ⟨k,hk,?_⟩
  intro L M Ma Ms Mf hL hM hMa hs hf ψ ρ σ middle small
  have atScale := select L M Ma Ms Mf hL hM hMa hs hf ψ ρ σ middle small
  intro a smooth odd hom principal mix ℓ pos le H hH F K B chart C₀ C₁
  obtain ⟨B',data,_,loc,real⟩ := localizeChart ψ ρ σ middle small H F a K B chart
  obtain ⟨D,hD,est⟩ := atScale a smooth odd hom principal mix ℓ pos le H hH F K B' data C₀ C₁
  refine ⟨D,hD,?_⟩
  intro C s compact symm grad val T T₀ diag fdiag c z center region supp agrees
  obtain ⟨w₀,frozen,base⟩ := est C s compact symm grad val real T T₀ diag fdiag c z center region supp
  let v₀ := realSkewCubicTest B' real z
  have sub : ball c (R*ℓ) ⊆ closedBall (0:E) ψ.rOut :=
    region.trans ((ball_subset_ball ψ.rIn_lt_rOut.le).trans ball_subset_closedBall)
  have actual (i : J) (x : E) (hx : x ∈ ball c (R*ℓ)) :
      v₀.val i x = (-Complex.I) * B (z.val i) x := by
    change (-Complex.I) * B' (z.val i) x = _
    rw [loc (z.val i) ((slotSupport supp i).trans sub) x (sub hx)]
  refine ⟨⟨v₀,w₀,actual,frozen⟩,?_⟩
  intro v w agree
  have same (i : J) (x : E) (hx : x ∈ ball c (R*ℓ)) : v.val i x = v₀.val i x :=
    (agree.1 i x hx).trans (actual i x hx).symm
  have other (i : J) (x : E) (hx : x ∈ ball c (R*ℓ)) : w.val i x = w₀.val i x :=
    (agree.2 i x hx).trans (frozen i x hx).symm
  have full : T.action z z v = T.action z z v₀ := by
    have rep := symmetricAction_test_of_diagonal C (fun a d i j k =>
      (s a d i j k).continuous.measurable) M val C₀ C₁ T diag z
    rw [rep v,rep v₀]
    unfold realCompleteCubicTest
    rw [principalHere C z.val v.val v₀.val _ isOpen_ball supp same,
        lowerHere C₀ C₁ z.val v.val v₀.val _ isOpen_ball supp same]
  have fixedEq : (T₀ c).action z z w = (T₀ c).action z z w₀ := by
    have rep := symmetricFrozenAction_test_of_diagonal C c M (fun a d i j k => val a d i j k c)
      (T₀ c) (fdiag c) z
    rw [rep w,rep w₀]
    unfold realFrozenCubicTest
    rw [principalHere _ z.val w.val w₀.val _ isOpen_ball supp other]
  rw [full,fixedEq]
  exact base

end AnalysisFormalization.QuantitativeFreezing.PrincipalBounds

end
