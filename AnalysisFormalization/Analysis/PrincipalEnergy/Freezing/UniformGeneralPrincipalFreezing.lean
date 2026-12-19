module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.GeneralPrincipalFreezing
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformFrozenCubicCoefficients
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformLocalizedWeylSymbolFreezeEnergy

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000

noncomputable section

namespace AnalysisFormalization.A03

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

/-- The principal coefficient and test freezing constants can be chosen
jointly from numerical bounds before fixing the coefficients or the test. -/
theorem exists_general_principal_freezing_bound_of_comparison_uniform {J : Type} [Fintype J]
    (R L M : ℝ) (hR : 0 < R) (hL : 0 ≤ L)
    (cut : SchwartzMap E ℂ) (hCut : ∀ ξ, ((cut ξ).re : ℂ) = cut ξ)
    (Ma : ℝ) (hMa : 0 ≤ Ma) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧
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
        PrincipalSymbolJetBudget a Ma →
        (∀ c : E, ContDiffOn ℝ ∞ (a c) {ξ | ξ ≠ 0} ∧
          ∀ n : ℕ, n ≤ 16 → ∀ ξ ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ n (a c) ξ‖ ≤ Ma) →
      ∀ (B : SchwartzMap E ℂ → SchwartzMap E ℂ) (B₀ : E → SchwartzMap E ℂ → SchwartzMap E ℂ),
        (∀ c u, (B₀ c u : E → ℂ) = radianAction (fixedInfraredSymbol cut 0 (a c)) u) →
        (∀ (Θ : SchwartzMap E ℂ) (θ : E → SchwartzMap E ℂ) (ℓ : ℝ), 0 < ℓ →
          (∀ c x, θ c x = Θ (ℓ⁻¹ • (x - c))) →
          ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ c : E, SchwartzOrderZeroJetBound (fun u => (-Complex.I) •
            (sandwichedScalarTest (θ c) (fun v => (B v : E → ℂ) - (B₀ c v : E → ℂ)) u -
              radianLeftQuantization (localizedFrozenPrincipalSymbol a c (θ c)) u)) D D) →
      ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∃ D : ℝ≥0∞, D < ⊤ ∧
        ∀ (c : E) (z : RealEnergyField J), tsupport (fieldValueArray z.val) ⊆ ball c (R * ℓ) →
          let X := euclideanFieldGradientNorm z.val
          let Y := eLpNorm (fieldValueArray z.val) (ENNReal.ofReal 3) volume
          let w (i : J) (x : E) := (-Complex.I) * B (z.val i) x
          let w₀ (i : J) (x : E) := (-Complex.I) * B₀ c (z.val i) x
          ‖realPrincipalVariation C z.val w - realPrincipalVariation (fun a d i j k _ => C a d i j k c) z.val w₀‖ₑ ≤
            A * ENNReal.ofReal ℓ * X ^ 3 + D * Y * X ^ 2 := by
  obtain ⟨A₁, D₁, hA₁, hD₁, coefficientBound⟩ :=
    AnalysisFormalization.V03.Palatini.exists_fixedInfrared_coefficient_freezing_bound_uniform (J := J)
      R L M hR hL cut hCut Ma hMa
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
  obtain ⟨A₂, hA₂, testBound⟩ := exists_localizedWeyl_frozen_symbol_energy_bound_uniform (J := J)
    (ENNReal.ofReal M) ENNReal.ofReal_lt_top Ma hMa
    φ hφ (R + 2) (R + 3) R (by linarith) (by linarith) (by linarith) hR hSupp
  refine ⟨A₁ + ENNReal.ofReal A₂, ENNReal.add_lt_top.mpr ⟨hA₁, ENNReal.ofReal_lt_top⟩, ?_⟩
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
  have remainder (s : ℝ) (hs : 0 < s) :=
    comparison Θ (fun c => η c s) s hs (fun c x => hη c s x hs)
  have testEstimateAtScale := testBound (ENNReal.ofReal L) ENNReal.ofReal_lt_top S
    (fun a d i j k => by simp only [S, hSymm a d i j k]) hSize hDerivative
    a β K hK hβ hOff hHigh hOdd (fun x t ht ξ => hHom t ht x ξ) hMaBudget
    η hη (fun u => (B u : E → ℂ)) (fun c u => (B₀ c u : E → ℂ)) remainder
  intro ℓ hℓ hℓ₁
  obtain ⟨D₂, hD₂, testEstimate⟩ := testEstimateAtScale ℓ hℓ hℓ₁
  refine ⟨D₁ + D₂, ENNReal.add_lt_top.mpr ⟨hD₁, hD₂⟩, ?_⟩
  intro c z hz X Y w w₀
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
    c (a c) (hSphere c).1 (fun t ht ξ => hHom t ht c ξ) (hOdd c) (hSphere c).2 ℓ hℓ z hz).2.2
  have hFrozen : ‖realPrincipalVariation C z.val w₀ -
      realPrincipalVariation (fun a d i j k _ => C a d i j k c) z.val w₀‖ₑ ≤
      A₁ * ENNReal.ofReal ℓ * X ^ 3 + D₁ * Y * X ^ 2 := by
    simpa only [realPrincipalVariation, w₀, hB₀] using hCoefficient
  let x := realPrincipalVariation C z.val w
  let y := realPrincipalVariation C z.val w₀
  let t := realPrincipalVariation (fun a d i j k _ => C a d i j k c) z.val w₀
  change ‖x - t‖ₑ ≤ _
  rw [show x - t = (x - y) + (y - t) by ring]
  exact ((eNorm_add_le _ _).trans (add_le_add hTest hFrozen)).trans_eq (by ring)

end AnalysisFormalization.A03
