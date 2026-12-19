module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.FixedInfraredCubicCoefficients

@[expose] public section

/-!
Uniform coefficient freezing with the derivative and value budgets fixed before the coefficients.
-/

set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 4200

noncomputable section

namespace AnalysisFormalization.A03

open Filter MeasureTheory Metric Set AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview
open scoped ContDiff ENNReal Topology BigOperators ComplexConjugate AnalysisFormalization.A03

private theorem norm_fderiv_one_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) : ‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := by
  simpa only [norm_iteratedFDeriv_zero, zero_add] using
    (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (x := x) (n := 0))

/-- The homogeneous coefficient-freezing bound uses a single leading constant
for every smooth symmetric coefficient family with derivative bound `L`. -/
theorem exists_actual_frozen_cubic_coefficient_bound_uniform {J : Type} [Fintype J]
    (R L : ℝ) (hR : 0 < R) (hL : 0 ≤ L) :
    ∃ (φ : E → ℝ) (A : ℝ≥0∞), ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ A < ⊤ ∧
      ∀ (c : E) (ℓ : ℝ), 0 < ℓ →
        let θ (x : E) := φ (ℓ⁻¹ • (x - c))
        (∀ x ∈ closedBall c ((R + 1) * ℓ), θ x = 1) ∧
        ∀ (C : Index → Index → J → J → J → E → ℝ),
          (∀ a b i j k, ContDiff ℝ ∞ (C a b i j k)) →
          (∀ a b i j k, C a b i j k = C b a i k j) →
          (∀ a b i j k x, ‖fderiv ℝ (C a b i j k) x‖ ≤ L) →
          ∀ (b : E → ℝ), ContDiffOn ℝ ∞ b {ξ | ξ ≠ 0} →
            (∀ t : ℝ, 0 < t → ∀ ξ, b (t • ξ) = t * b ξ) →
            (∀ ξ, b (-ξ) = -b ξ) → ∀ D : ℝ, 0 ≤ D →
            (∀ n : ℕ, n ≤ 16 → ∀ ξ ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ n b ξ‖ ≤ D) →
            ∀ z : J → SchwartzMap E ℂ, (∀ j x, conj (z j x) = z j x) →
              tsupport (fieldValueArray z) ⊆ ball c (R * ℓ) →
              let w (i : J) := radianSkewAction b (z i)
              let Cvar a b i j k x := (C a b i j k x : ℂ)
              let Cc a b i j k (_ : E) := (C a b i j k c : ℂ)
              ‖∫ x, principalVariationDensity Cvar z w x - principalVariationDensity Cc z w x‖ₑ ≤
                A * ENNReal.ofReal D * ENNReal.ofReal ℓ * euclideanFieldGradientNorm z ^ 3 := by
  obtain ⟨φ, Q, hφ, hφc, hQ, scaled, _⟩ := exists_nested_localized_coefficient_difference R hR.le
  obtain ⟨K, hK, freeze⟩ := exists_frozen_coefficient_principal_energy_bound (J := J)
  let U := ENNReal.ofReal (L * (R + 2))
  let B := ENNReal.ofReal ((1 + (R + 2) * Q) * L)
  let P := ENNReal.ofReal (3 * R)
  let V := ENNReal.ofReal Q
  let T := U + (U * V + B) * P + U * V * P ^ 2
  have hT : T < ⊤ := by
    dsimp only [T]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
        ENNReal.ofReal_lt_top⟩) ENNReal.ofReal_lt_top⟩,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)⟩
  refine ⟨φ, K * T, hφ, hφc, ENNReal.mul_lt_top hK hT, ?_⟩
  intro c ℓ hℓ θ
  obtain ⟨hθ, hθc, one, _, _, _, hθJet, difference⟩ := scaled c ℓ hℓ
  refine ⟨one, ?_⟩
  intro C hSmooth hSymm hGrad b hb hom odd D hD hJets z hReal hz w Cvar Cc
  let F (x : E) := (θ x : ℂ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hθ
  let f : SchwartzMap E ℂ := (hθc.comp_left Complex.ofReal_zero).toSchwartzMap hF
  have hf : ∀ x, f x = F x := fun _ => rfl
  let d₀ (a b : Index) (i j k : J) := localizedCoefficientDifference θ (C a b i j k) c
  have bound (a b : Index) (i j k : J) :=
    difference (C a b i j k) (hSmooth a b i j k) L hL (fun x _ => hGrad a b i j k x)
  let d (a b : Index) (i j k : J) : SchwartzMap E ℂ :=
    ((bound a b i j k).2.1.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (bound a b i j k).1)
  have hSame (a b : Index) (i j k : J) (x : E) : d a b i j k x = (d₀ a b i j k x : ℂ) := rfl
  have hSymD (a b : Index) (i j k : J) : d a b i j k = d b a i k j := by
    ext x
    simp only [hSame, d₀, hSymm a b i j k]
  have hPlateau (x : E) (hx : x ∈ ball c (R * ℓ)) : x ∈ closedBall c ((R + 1) * ℓ) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by nlinarith))) hx
  have hDifference (a b : Index) (i j k : J) (x : E) (hx : x ∈ ball c (R * ℓ)) :
      d a b i j k x = Cvar a b i j k x - Cc a b i j k x := by
    have hEq : d₀ a b i j k x = C a b i j k x - C a b i j k c :=
      (bound a b i j k).2.2.2.1 x (hPlateau x hx)
    rw [hSame, hEq]
    exact Complex.ofReal_sub _ _
  have hVal (a b : Index) (i j k : J) : eLpNorm (d a b i j k : E → ℂ) ⊤ volume ≤ U * ENNReal.ofReal ℓ := by
    rw [eLpNorm_exponent_top (d a b i j k).continuous.aestronglyMeasurable]
    have hnorm : ENNReal.ofReal (L * ((R + 2) * ℓ)) = U * ENNReal.ofReal ℓ := by
      rw [← mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ L * (R + 2))]
    rw [← hnorm]
    apply eLpNormEssSup_le_of_ae_bound
    exact Eventually.of_forall fun x => by
      rw [hSame, Complex.norm_real]
      exact ((bound a b i j k).2.2.2.2.1 x).1
  have hDval (a b : Index) (i j k : J) (l : Index) :
      eLpNorm (energyPartial l (d a b i j k) : E → ℂ) ⊤ volume ≤ B := by
    rw [eLpNorm_exponent_top (energyPartial l (d a b i j k)).continuous.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    refine Eventually.of_forall fun x => ?_
    have hOp : ‖fderiv ℝ (d a b i j k : E → ℂ) x‖ = ‖fderiv ℝ (d₀ a b i j k) x‖ := by
      rw [norm_fderiv_one_jet, norm_fderiv_one_jet]
      exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left (bound a b i j k).1.contDiffAt (by simp)
    change ‖fderiv ℝ (d a b i j k : E → ℂ) x (EuclideanSpace.single l 1)‖ ≤ (1 + (R + 2) * Q) * L
    refine ((fderiv ℝ (d a b i j k : E → ℂ) x).le_opNorm _).trans ?_
    rw [show ‖EuclideanSpace.single l (1 : ℝ)‖ = 1 by simp, mul_one, hOp]
    exact ((bound a b i j k).2.2.2.2.1 x).2
  have hF0 : eLpNorm (f : E → ℂ) ⊤ volume ≤ 1 := by
    rw [← ENNReal.ofReal_one, eLpNorm_exponent_top f.continuous.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => by
      rw [hf, Complex.norm_real]
      exact (hθJet x).1)
  have hF1 : eLpNorm (fderiv ℝ (f : E → ℂ)) ⊤ volume ≤ ENNReal.ofReal (Q / ℓ) := by
    have hMeas : AEStronglyMeasurable (fderiv ℝ (f : E → ℂ)) (volume : Measure E) :=
      (SchwartzMap.fderivCLM ℝ E ℂ f).continuous.aestronglyMeasurable
    rw [eLpNorm_exponent_top hMeas]
    apply eLpNormEssSup_le_of_ae_bound
    refine Eventually.of_forall fun x => ?_
    rw [norm_fderiv_one_jet]
    have heq : ‖iteratedFDeriv ℝ 1 (f : E → ℂ) x‖ = ‖iteratedFDeriv ℝ 1 θ x‖ :=
      Complex.ofRealLI.norm_iteratedFDeriv_comp_left hθ.contDiffAt (by simp)
    exact heq.trans_le (hθJet x).2.2.2.1
  have hF2 : eLpNorm (iteratedFDeriv ℝ 2 (f : E → ℂ)) ⊤ volume ≤ ENNReal.ofReal (Q / ℓ ^ 2) := by
    rw [eLpNorm_exponent_top ((f.smooth 2).continuous_iteratedFDeriv (m := 2) le_rfl).aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    refine Eventually.of_forall fun x => ?_
    have heq : ‖iteratedFDeriv ℝ 2 (f : E → ℂ) x‖ = ‖iteratedFDeriv ℝ 2 θ x‖ :=
      Complex.ofRealLI.norm_iteratedFDeriv_comp_left hθ.contDiffAt
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    exact heq.trans_le (hθJet x).2.2.2.2
  have scale1 : eLpNorm (fderiv ℝ (f : E → ℂ)) ⊤ volume * ENNReal.ofReal ℓ ≤ V := by
    refine (mul_le_mul_of_nonneg_right hF1 (by positivity)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (div_nonneg hQ hℓ.le), div_mul_cancel₀ _ hℓ.ne']
  have scale2 : eLpNorm (iteratedFDeriv ℝ 2 (f : E → ℂ)) ⊤ volume * ENNReal.ofReal ℓ ^ 2 ≤ V := by
    refine (mul_le_mul_of_nonneg_right hF2 (by positivity)).trans_eq ?_
    rw [← ENNReal.ofReal_pow hℓ.le, ← ENNReal.ofReal_mul (div_nonneg hQ (sq_nonneg ℓ)),
      div_mul_cancel₀ _ (pow_ne_zero _ hℓ.ne')]
  have hOne (x : E) (hx : x ∈ ball c (R * ℓ)) : f x = 1 := by
    have he : θ x = 1 := one x (hPlateau x hx)
    rw [hf, show F x = (θ x : ℂ) from rfl, he, Complex.ofReal_one]
  have hBound := freeze b hb hom odd D hD hJets Cvar d z f c R ℓ hR hℓ hz hOne
    (fun x => by rw [hf]; exact Complex.conj_ofReal _) hReal hSymD hDifference
    U B V V hVal hDval hF0 scale1 scale2
  exact hBound.trans_eq (by dsimp only [T]; ring)

end AnalysisFormalization.A03

namespace AnalysisFormalization.V03.Palatini

open Filter MeasureTheory Metric Set AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.RicciSymbol AnalysisFormalization.A03
open AnalysisFormalization.A02.FieldAndCoefficientReview (fieldValueArray)
open scoped ENNReal BigOperators ContDiff ComplexConjugate AnalysisFormalization.A03

open InfraredCubicEstimates (principal_variation_density_integrable
  principalVariationDensity_congr_on_field_support principalVariationDensity_add_smooth_test compactRealCoefficient)

/-- The fixed infrared test gives uniform coefficient-freezing constants for
all coefficient families satisfying the prescribed value and derivative bounds. -/
theorem exists_fixedInfrared_coefficient_freezing_bound_uniform {J : Type} [Fintype J]
    (R L M : ℝ) (hR : 0 < R) (hL : 0 ≤ L)
    (cut : SchwartzMap E ℂ) (hcut : ∀ ξ, ((cut ξ).re : ℂ) = cut ξ)
    (D : ℝ) (hD : 0 ≤ D) :
    ∃ A B : ℝ≥0∞, A < ⊤ ∧ B < ⊤ ∧
      ∀ (C : Index → Index → J → J → J → E → ℝ),
        (∀ a d i j k, ContDiff ℝ ∞ (C a d i j k)) →
        (∀ a d i j k, C a d i j k = C d a i k j) →
        (∀ a d i j k x, ‖fderiv ℝ (C a d i j k) x‖ ≤ L) →
        (∀ a d i j k x, ‖C a d i j k x‖ ≤ M) →
        ∀ (c : E) (b : E → ℝ), ContDiffOn ℝ ∞ b {ξ | ξ ≠ 0} →
          (∀ t : ℝ, 0 < t → ∀ ξ, b (t • ξ) = t * b ξ) →
          (∀ ξ, b (-ξ) = -b ξ) →
          (∀ n : ℕ, n ≤ 16 → ∀ ξ ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ n b ξ‖ ≤ D) →
          ∀ (ℓ : ℝ), 0 < ℓ → ∀ z : RealEnergyField J,
            tsupport (fieldValueArray z.val) ⊆ ball c (R * ℓ) →
            let β := fixedInfraredSymbol cut 0 b
            let w (i : J) (x : E) := (-Complex.I) * radianAction β (z.val i) x
            let F := principalVariationDensity (fun a d i j k x => (C a d i j k x : ℂ)) z.val w
            let F₀ := principalVariationDensity (fun a d i j k _ => (C a d i j k c : ℂ)) z.val w
            let X := euclideanFieldGradientNorm z.val
            let Y := eLpNorm (fieldValueArray z.val) (ENNReal.ofReal 3) volume
            Integrable F ∧ Integrable F₀ ∧
              ‖(∫ x, (F x).re) - (∫ x, (F₀ x).re)‖ₑ ≤
                A * ENNReal.ofReal ℓ * X ^ 3 + B * Y * X ^ 2 := by
  obtain ⟨_, A, _, _, hA, hFreeze⟩ :=
    exists_actual_frozen_cubic_coefficient_bound_uniform (J := J) R L hR hL
  obtain ⟨χ, _, _, _, _, hWindows, _⟩ := exists_nested_localized_coefficient_difference R hR.le
  obtain ⟨K, hK, hIR⟩ := exists_frozen_fixed_infrared_difference_W13 cut 0 hcut (fun _ => by simp) D hD
  let P : ℝ≥0∞ := Fintype.card (Index × Index × J × J × J) * ENNReal.ofReal (2 * M)
  have hP : P < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top
  refine ⟨A * ENNReal.ofReal D, P * (3 * K), ENNReal.mul_lt_top hA ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top hP (ENNReal.mul_lt_top (by norm_num) hK), ?_⟩
  intro C hSmooth hSymm hGrad hValue c b hb hom odd hJets ℓ hℓ z hz β w F F₀ X Y
  let Cvar (a d : Index) (i j k : J) (x : E) := (C a d i j k x : ℂ)
  let Cc (a d : Index) (i j k : J) (_ : E) := (C a d i j k c : ℂ)
  let θ (x : E) := χ (ℓ⁻¹ • (x - c))
  obtain ⟨hθ, hθc, hOne, _, _, _, hθJet, _⟩ := hWindows c ℓ hℓ
  have hPatch (x : E) (hx : x ∈ ball c (R * ℓ)) : θ x = 1 :=
    hOne x (ball_subset_closedBall.trans (closedBall_subset_closedBall (by nlinarith)) hx)
  let localize (q : E → ℝ) (hq : ContDiff ℝ ∞ q) : SchwartzMap E ℂ :=
    compactRealCoefficient (θ * q) (hθ.mul hq) hθc.mul_right
  have hLoc (q : E → ℝ) (hq : ContDiff ℝ ∞ q) (x : E) :
      localize q hq x = (θ x * q x : ℝ) := rfl
  let S (a d : Index) (i j k : J) := localize (C a d i j k) (hSmooth a d i j k)
  let S₀ (a d : Index) (i j k : J) := localize (fun _ => C a d i j k c) contDiff_const
  have equalOnPatch (q : E → ℝ) (hq : ContDiff ℝ ∞ q) (x : E) (hx : x ∈ ball c (R * ℓ)) :
      (q x : ℂ) = localize q hq x := by rw [hLoc q hq x, hPatch x hx, one_mul]
  have hWJet (i : J) : BoundedCoordinateJet (w i) :=
    fixedInfraredTest_global_coordinateBounds cut hcut b hb hom (z.val i)
  have intF : Integrable F := by
    change Integrable (principalVariationDensity Cvar z.val w)
    rw [principalVariationDensity_congr_on_field_support Cvar (fun a d i j k => S a d i j k) z.val w _ hz
      (fun a d i j k x hx => equalOnPatch (C a d i j k) (hSmooth a d i j k) x hx)]
    exact principal_variation_density_integrable S z.val w hWJet
  have intF₀ : Integrable F₀ := by
    change Integrable (principalVariationDensity Cc z.val w)
    rw [principalVariationDensity_congr_on_field_support Cc (fun a d i j k => S₀ a d i j k) z.val w _ hz
      (fun a d i j k x hx => equalOnPatch (fun _ => C a d i j k c) contDiff_const x hx)]
    exact principal_variation_density_integrable S₀ z.val w hWJet
  let Q (u : SchwartzMap E ℂ) := (-Complex.I) • (radianAction β u - radianAction b u)
  have hQ : SchwartzOrderZeroJetBound Q K 0 := by
    have h := hIR b hb hom (fun n hn => hJets n (hn.trans (by decide)))
    have hI : ‖(-Complex.I)‖ₑ = 1 := by rw [← ofReal_norm, norm_neg, Complex.norm_I, ENNReal.ofReal_one]
    simpa only [Q, hI, one_mul] using schwartz_order_zero_jet_bound_const_mul _ K 0 h (-Complex.I)
  let v (i : J) := Q (z.val i)
  let wHom (i : J) := radianSkewAction b (z.val i)
  have hWdiff : wHom = w - v := by
    funext i x
    change (-Complex.I) * radianAction b (z.val i) x =
      (-Complex.I) * radianAction β (z.val i) x -
        (-Complex.I) * (radianAction β (z.val i) x - radianAction b (z.val i) x)
    ring
  have hV (i : J) : Differentiable ℝ (v i) := (hQ (z.val i)).2.2.1
  have hHom (i : J) : Differentiable ℝ (wHom i) := by
    rw [hWdiff, Pi.sub_apply]
    exact (hWJet i).1.sub (hV i)
  have hWadd : w = wHom + v := by rw [hWdiff, sub_add_cancel]
  let Cdiff (a d : Index) (i j k : J) (x : E) := C a d i j k x - C a d i j k c
  let T (a d : Index) (i j k : J) := localize (Cdiff a d i j k) ((hSmooth a d i j k).sub contDiff_const)
  have hT (a d : Index) (i j k : J) : eLpNorm (T a d i j k : E → ℂ) ⊤ volume ≤ ENNReal.ofReal (2 * M) := by
    rw [eLpNorm_exponent_top (T a d i j k).continuous.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    refine Eventually.of_forall fun x => ?_
    rw [hLoc (Cdiff a d i j k) ((hSmooth a d i j k).sub contDiff_const) x, Complex.norm_real, norm_mul]
    have hdiff : ‖Cdiff a d i j k x‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith only [hValue a d i j k x, hValue a d i j k c])
    simpa only [one_mul] using mul_le_mul ((hθJet x).1) hdiff (norm_nonneg _) (show 0 ≤ (1 : ℝ) by norm_num)
  let Err := principalVariationDensity (fun a d i j k => T a d i j k) z.val v
  have hErr : principalVariationDensity Cvar z.val v - principalVariationDensity Cc z.val v = Err := by
    have hDiff : principalVariationDensity Cvar z.val v - principalVariationDensity Cc z.val v =
        principalVariationDensity (fun a d i j k x => (Cdiff a d i j k x : ℂ)) z.val v := by
      funext x
      simp only [principalVariationDensity, Cvar, Cc, Cdiff, Complex.ofReal_sub, Pi.sub_apply,
        sub_mul, Finset.sum_sub_distrib]
    rw [hDiff]
    exact principalVariationDensity_congr_on_field_support _ _ z.val v _ hz
      (fun a d i j k x hx => equalOnPatch (Cdiff a d i j k) ((hSmooth a d i j k).sub contDiff_const) x hx)
  obtain ⟨hZ, hDZ, _⟩ := separated_field_component_L3_bounds z.val
  have hErrBound := principalVariation_cutoff_error_integral_bound T z.val v (ENNReal.ofReal (2 * M))
    Y X (K * Y) (K * X) hT hZ (fun a i => hDZ (a,i))
    (fun i => ⟨(hQ (z.val i)).1, (hQ (z.val i)).2.1.trans (mul_le_mul_of_nonneg_left (hZ i) (zero_le : 0 ≤ K))⟩)
    (fun a i => ⟨((hQ (z.val i)).2.2.2 a).1,
      (((hQ (z.val i)).2.2.2 a).2.trans_eq (by rw [zero_mul, add_zero])).trans
        (mul_le_mul_of_nonneg_left (hDZ (a,i)) (zero_le : 0 ≤ K))⟩)
  let HomErr := principalVariationDensity Cvar z.val wHom - principalVariationDensity Cc z.val wHom
  have hSplit : F - F₀ = HomErr + Err := by
    change principalVariationDensity Cvar z.val w - principalVariationDensity Cc z.val w = _
    rw [hWadd, principalVariationDensity_add_smooth_test Cvar z.val wHom v hHom hV,
      principalVariationDensity_add_smooth_test Cc z.val wHom v hHom hV, ← hErr]
    dsimp only [HomErr]
    abel
  have intHom : Integrable HomErr := by
    have he : HomErr = F - F₀ - Err := by rw [hSplit, add_sub_cancel_right]
    rw [he]
    exact (intF.sub intF₀).sub hErrBound.1
  have hRaw : ‖∫ x, HomErr x‖ₑ ≤ A * ENNReal.ofReal D * ENNReal.ofReal ℓ * X ^ 3 :=
    (hFreeze c ℓ hℓ).2 C hSmooth hSymm hGrad b hb hom odd D hD hJets z.val z.property hz
  have hRegular : ‖∫ x, Err x‖ₑ ≤ P * (3 * K) * Y * X ^ 2 :=
    hErrBound.2.trans_eq (by dsimp only [P]; ring)
  refine ⟨intF, intF₀, ?_⟩
  have hRe : ‖(∫ x, (F x).re) - (∫ x, (F₀ x).re)‖ₑ ≤ ‖∫ x, (F - F₀) x‖ₑ := by
    have hReF : (∫ x, (F x).re) = (∫ x, F x).re := integral_re intF
    have hReF₀ : (∫ x, (F₀ x).re) = (∫ x, F₀ x).re := integral_re intF₀
    have hSub : (∫ x, (F - F₀) x) = (∫ x, F x) - ∫ x, F₀ x := integral_sub intF intF₀
    rw [hReF, hReF₀, ← Complex.sub_re, hSub, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)
  refine hRe.trans ?_
  have hSum : (∫ x, (HomErr + Err) x) = (∫ x, HomErr x) + ∫ x, Err x := integral_add intHom hErrBound.1
  rw [hSplit, hSum]
  exact (eNorm_add_le _ _).trans (add_le_add hRaw hRegular)

end AnalysisFormalization.V03.Palatini
