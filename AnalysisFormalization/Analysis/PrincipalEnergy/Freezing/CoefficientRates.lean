module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.LowerCubicCoefficientBudget
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformLocalPrincipalSymbolData

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
namespace AnalysisFormalization.QuantitativeFreezing.PrincipalBounds
open Filter Function MeasureTheory Metric Set AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview
open AnalysisFormalization.A03 AnalysisFormalization.V03 AnalysisFormalization.V03.Palatini
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology BigOperators AnalysisFormalization.A03

/-- The first seminorm only uses positive spatial orders. -/
def Mixed (a : E → E → ℝ) (M : ℝ) : Prop :=
  ∀ r : ℕ, r ≤ 16 → ∀ j : ℕ, 0 < j → j ≤ 8 → ∀ x ξ, ξ ∈ principalSymbolAnnulus →
    ‖iteratedFDeriv ℝ j (fun y => iteratedFDeriv ℝ r (a y) ξ) x‖ ≤ M

def AtCenter (b : E → ℝ) (D : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ 16 → ∀ ξ ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ n b ξ‖ ≤ D

theorem Mixed.spatial {a : E → E → ℝ} {M : ℝ} (bound : Mixed a M)
    (S : ℝ) {U : Set E} (sub : U ⊆ principalSymbolAnnulus) :
    SpatialAngularJetBound a univ U S 8 16 M := by
  intro c _ ξ hξ r hr j hj₀ hj x _
  exact bound r hr j hj₀ (by simpa only [max_eq_right (by decide : (1 : ℕ) ≤ 8)] using hj)
    x ξ (sub hξ)

/-- Least admissible nonnegative upper bound of the spatial-frequency derivatives. -/
def mixedSize (a : E → E → ℝ) := sInf {m : ℝ | 0 ≤ m ∧ Mixed a m}

theorem attainedMixed (a : E → E → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (budget : PrincipalSymbolJetBudget a M) :
    0 ≤ mixedSize a ∧ mixedSize a ≤ M ∧ Mixed a (mixedSize a) := by
  let V := {m : ℝ | 0 ≤ m ∧ Mixed a m}
  have mem : M ∈ V := ⟨hM,budget.1⟩
  have nonempty : V.Nonempty := ⟨M,mem⟩
  have lower : ∀ m ∈ V, 0 ≤ m := fun _ h => h.1
  refine ⟨le_csInf nonempty lower,csInf_le (show BddBelow V from ⟨0,fun {_} h => h.1⟩) mem,?_⟩
  intro r hr j hj jb x ξ hξ
  exact le_csInf nonempty (fun _ h => h.2 r hr j hj jb x ξ hξ)

/-- M and L bound the value and first derivative of the coefficients.
Ms and Mf measure the spatial change and the frozen symbol respectively. -/
def rate (k M Ms L Mf : ℝ) := k * (M * Ms + L * Mf)

theorem rate_nonneg {k M Ms L Mf : ℝ} (hk : 0 ≤ k) (hM : 0 ≤ M) (hs : 0 ≤ Ms)
    (hL : 0 ≤ L) (hf : 0 ≤ Mf) : 0 ≤ rate k M Ms L Mf :=
  mul_nonneg hk (add_nonneg (mul_nonneg hM hs) (mul_nonneg hL hf))

theorem combineRates (u : ℝ≥0∞) (v M Ms L Mf : ℝ) (finite : u < ⊤)
    (hv : 0 ≤ v) (hM : 0 ≤ M) (hs : 0 ≤ Ms) (hL : 0 ≤ L) (hf : 0 ≤ Mf) :
    u * ENNReal.ofReal L * ENNReal.ofReal Mf + ENNReal.ofReal (v * M * Ms) ≤
      ENNReal.ofReal (rate (max u.toReal v) M Ms L Mf) := by
  have hu : 0 ≤ u.toReal := ENNReal.toReal_nonneg
  have eq : u * ENNReal.ofReal L * ENNReal.ofReal Mf = ENNReal.ofReal (u.toReal * L * Mf) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hu hL), ENNReal.ofReal_mul hu, ENNReal.ofReal_toReal finite.ne]
  rw [eq, ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hu hL) hf) (mul_nonneg (mul_nonneg hv hM) hs)]
  apply ENNReal.ofReal_le_ofReal
  rw [rate, mul_add, add_comm (u.toReal * L * Mf), mul_assoc v, mul_assoc u.toReal]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hM hs))
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hL hf))

end AnalysisFormalization.QuantitativeFreezing.PrincipalBounds

end

noncomputable section
/-!
Coefficient freezing with a factored leading constant. The localization
profile and the common coefficient in front of L D are chosen before
both budgets, the infrared cutoff and the coefficient family.
-/

set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 4200
namespace AnalysisFormalization.QuantitativeFreezing.PrincipalBounds

open AnalysisFormalization.A03
open Filter MeasureTheory Metric Set AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview
open scoped ContDiff ENNReal Topology BigOperators ComplexConjugate AnalysisFormalization.A03

private theorem norm_fderiv_one_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) : ‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := by
  simpa only [norm_iteratedFDeriv_zero, zero_add] using
    (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (x := x) (n := 0))

/-- The homogeneous bound factors the first derivative and spherical jet
budgets multiplicatively, including when either is zero. -/
theorem homogeneousCoeffFactor {J : Type} [Fintype J] (R : ℝ) (hR : 0 < R) :
    ∃ (φ : E → ℝ) (Kc : ℝ≥0∞), ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ Kc < ⊤ ∧
      ∀ L : ℝ, 0 ≤ L →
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
                (Kc * ENNReal.ofReal L * ENNReal.ofReal D) * ENNReal.ofReal ℓ *
                  euclideanFieldGradientNorm z ^ 3 := by
  obtain ⟨φ, Q, hφ, hφc, hQ, scaled, _⟩ := exists_nested_localized_coefficient_difference R hR.le
  obtain ⟨K, hK, freeze⟩ := exists_frozen_coefficient_principal_energy_bound (J := J)
  let U₀ := ENNReal.ofReal (R + 2)
  let B₀ := ENNReal.ofReal (1 + (R + 2) * Q)
  let P := ENNReal.ofReal (3 * R)
  let V := ENNReal.ofReal Q
  let T := U₀ + (U₀ * V + B₀) * P + U₀ * V * P ^ 2
  have hT : T < ⊤ := by
    dsimp only [T]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
        ENNReal.ofReal_lt_top⟩) ENNReal.ofReal_lt_top⟩,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)⟩
  refine ⟨φ, K * T, hφ, hφc, ENNReal.mul_lt_top hK hT, ?_⟩
  intro L hL
  let U := ENNReal.ofReal (L * (R + 2))
  let B := ENNReal.ofReal ((1 + (R + 2) * Q) * L)
  have scaledU : U = ENNReal.ofReal L * U₀ := ENNReal.ofReal_mul hL
  have scaledB : B = B₀ * ENNReal.ofReal L :=
    ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + (R + 2) * Q)
  have scaledT : U + (U * V + B) * P + U * V * P ^ 2 = T * ENNReal.ofReal L := by
    rw [scaledU,scaledB]
    dsimp only [T]
    ring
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
  exact hBound.trans_eq (by rw [scaledT]; ring)

open AnalysisFormalization.V03 AnalysisFormalization.V03.Palatini
open InfraredCubicEstimates (principal_variation_density_integrable
  principalVariationDensity_congr_on_field_support principalVariationDensity_add_smooth_test compactRealCoefficient)

/-- For the actual fixed-infrared action the new term depends on the
infrared correction through a separate lower-order constant. -/
theorem coeffFactor {J : Type} [Fintype J] (R : ℝ) (hR : 0 < R) :
    ∃ Kc : ℝ≥0∞, Kc < ⊤ ∧
      ∀ L M : ℝ, 0 ≤ L →
      ∀ (cut : SchwartzMap E ℂ), (∀ ξ, ((cut ξ).re : ℂ) = cut ξ) →
      ∀ D : ℝ, 0 ≤ D → ∃ B : ℝ≥0∞, B < ⊤ ∧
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
                (Kc * ENNReal.ofReal L * ENNReal.ofReal D) * ENNReal.ofReal ℓ * X ^ 3 +
                  B * Y * X ^ 2 := by
  obtain ⟨_, Kc, _, _, hKc, hFreeze⟩ := homogeneousCoeffFactor (J := J) R hR
  refine ⟨Kc,hKc,?_⟩
  intro L M hL cut hcut D hD
  obtain ⟨χ, _, _, _, _, hWindows, _⟩ := exists_nested_localized_coefficient_difference R hR.le
  obtain ⟨K, hK, hIR⟩ := exists_frozen_fixed_infrared_difference_W13 cut 0 hcut (fun _ => by simp) D hD
  let P : ℝ≥0∞ := Fintype.card (Index × Index × J × J × J) * ENNReal.ofReal (2 * M)
  have hP : P < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top
  refine ⟨P * (3 * K), ENNReal.mul_lt_top hP (ENNReal.mul_lt_top (by norm_num) hK), ?_⟩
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
  have hRaw : ‖∫ x, HomErr x‖ₑ ≤
      (Kc * ENNReal.ofReal L * ENNReal.ofReal D) * ENNReal.ofReal ℓ * X ^ 3 :=
    (hFreeze L hL c ℓ hℓ).2 C hSmooth hSymm hGrad b hb hom odd D hD hJets z.val z.property hz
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

end AnalysisFormalization.QuantitativeFreezing.PrincipalBounds

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
namespace AnalysisFormalization.QuantitativeFreezing.PrincipalBounds
open AnalysisFormalization.A03 AnalysisFormalization.V03

open MeasureTheory Metric Set AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview (fieldValueArray)
open scoped ContDiff ENNReal

open CompleteCubicEstimates (norm_div_three_le)

/-- At a fixed scale, the secondary constant is chosen from the principal
remainder, scalar value bound, and lower coefficient seminorm, before fixing
any coefficients or tests. -/
theorem completeAt {J : Type} [Fintype J]
    (R ℓ : ℝ) (hR : 0 < R) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (A E₀ K D : ℝ≥0∞) (hA : A < ⊤) (hE₀ : E₀ < ⊤) (hK : K < ⊤) (hD : D < ⊤) :
    ∃ Dℓ : ℝ, 0 ≤ Dℓ ∧
      ∀ (C : Index → Index → J → J → J → E → ℝ)
        (C₀ : J × J × J → SchwartzMap E ℂ) (C₁ : Index × J × J × J → SchwartzMap E ℂ),
        lowerCubicCoefficientSeminorm C₀ C₁ ≤ D →
      ∀ (ok : E → Prop) (B : SchwartzMap E ℂ → SchwartzMap E ℂ) (B₀ : E → SchwartzMap E ℂ → SchwartzMap E ℂ),
        (∀ (c : E) (z : RealEnergyField J), ok c → tsupport (fieldValueArray z.val) ⊆ ball c (R * ℓ) →
          let X := euclideanFieldGradientNorm z.val
          let Y := eLpNorm (fieldValueArray z.val) (ENNReal.ofReal 3) volume
          let w (i : J) (x : E) := (-Complex.I) * B (z.val i) x
          let w₀ (i : J) (x : E) := (-Complex.I) * B₀ c (z.val i) x
          ‖realPrincipalVariation C z.val w - realPrincipalVariation (fun a d i j k _ => C a d i j k c) z.val w₀‖ₑ ≤
            A * ENNReal.ofReal ℓ * X ^ 3 + E₀ * Y * X ^ 2) →
        (∀ u : SchwartzMap E ℂ,
          eLpNorm (B u : E → ℂ) (ENNReal.ofReal 3) volume ≤
            K * (energyGradientNorm u + eLpNorm (u : E → ℂ) (ENNReal.ofReal 3) volume)) →
      ∀ (c : E) (z : RealEnergyField J), ok c → tsupport (fieldValueArray z.val) ⊆ ball c (R * ℓ) →
        let w (i : J) := (-Complex.I) • B (z.val i)
        let w₀ (i : J) := (-Complex.I) • B₀ c (z.val i)
        |realCompleteCubicTest C C₀ C₁ z.val w - realFrozenCubicTest C c z.val w₀| ≤
          A.toReal * ℓ * euclideanFieldGradientL3 z.val ^ 3 +
          Dℓ * A03.euclideanFieldValueL3 z.val * euclideanFieldGradientL3 z.val ^ 2 := by
  let P := ENNReal.ofReal (3 * R)
  let K₀ := D * (P + 1) * (K * (4 + P))
  have hP : P < ⊤ := ENNReal.ofReal_lt_top
  have hK₀ : K₀ < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top hD (ENNReal.add_lt_top.mpr ⟨hP,by norm_num⟩))
    (ENNReal.mul_lt_top hK (ENNReal.add_lt_top.mpr ⟨by norm_num,hP⟩))
  have hSum : E₀ + K₀ < ⊤ := ENNReal.add_lt_top.mpr ⟨hE₀,hK₀⟩
  refine ⟨(E₀ + K₀).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro C C₀ C₁ budget ok B B₀ patch valueBound c z hc hz w w₀
  have lower := general_lower_cubic_variation_bound_of_budget D C₀ C₁ budget
  let p := ENNReal.ofReal 3
  let X := euclideanFieldGradientNorm z.val
  let Y := eLpNorm (fieldValueArray z.val) p volume
  have hX : X < ⊤ := euclideanFieldGradientNorm_lt_top z.val
  have Poincare : Y ≤ P * X := by
    refine (euclidean_field_local_poincare_eLpNorm z.val c (R * ℓ) (mul_pos hR hℓ) hz).trans ?_
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by nlinarith)) (zero_le : 0 ≤ X)
  have hY : Y < ⊤ := lt_of_le_of_lt Poincare (ENNReal.mul_lt_top hP hX)
  obtain ⟨hZ, hDZ, hGradZ⟩ := separated_field_component_L3_bounds z.val
  let Z := K * (4 + P) * X
  have hW (i : J) : eLpNorm (w i : E → ℂ) p volume ≤ Z := by
    have hI : ‖(-Complex.I : ℂ)‖ₑ = 1 := by rw [← ofReal_norm, norm_neg, Complex.norm_I, ENNReal.ofReal_one]
    change eLpNorm ((-Complex.I) • (B (z.val i) : E → ℂ)) p volume ≤ Z
    rw [eLpNorm_const_smul, hI, one_mul]
    refine (valueBound (z.val i)).trans ?_
    have gradient : energyGradientNorm (z.val i) ≤ 4 * X := by simpa [Index, X] using hGradZ i
    refine (mul_le_mul_of_nonneg_left (add_le_add gradient ((hZ i).trans Poincare)) (zero_le : 0 ≤ K)).trans_eq ?_
    dsimp only [Z]
    ring
  have lowerBound : ‖realLowerCubicVariation C₀ C₁ z.val w‖ₑ ≤ K₀ * Y * X ^ 2 := by
    refine (lower z.val w X Y Z hZ (fun a i => hDZ (a,i)) hW).trans ?_
    have squared : Y ^ 2 ≤ (P * X) * Y := by rw [sq]; exact mul_le_mul_of_nonneg_right Poincare (zero_le : 0 ≤ Y)
    have hFactor : Y ^ 2 + Y * X ≤ (P + 1) * Y * X :=
      (add_le_add squared le_rfl).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFactor (zero_le : 0 ≤ D)) (zero_le : 0 ≤ Z)).trans_eq (by dsimp only [K₀, Z]; ring)
  have principalBound : ‖realPrincipalVariation C z.val (fun i => w i) -
      realPrincipalVariation (fun a d i j k _ => C a d i j k c) z.val (fun i => w₀ i)‖ₑ ≤
      A * ENNReal.ofReal ℓ * X ^ 3 + E₀ * Y * X ^ 2 := by
    have hw : (fun i => (w i : E → ℂ)) = fun i x => (-Complex.I) * B (z.val i) x := by
      funext i x
      simp only [w, smul_apply, smul_eq_mul]
    have hw₀ : (fun i => (w₀ i : E → ℂ)) = fun i x => (-Complex.I) * B₀ c (z.val i) x := by
      funext i x
      simp only [w₀, smul_apply, smul_eq_mul]
    rw [hw, hw₀]
    exact patch c z hc hz
  let U := realPrincipalVariation C z.val (fun i => w i)
  let V := realPrincipalVariation (fun a d i j k _ => C a d i j k c) z.val (fun i => w₀ i)
  let W := realLowerCubicVariation C₀ C₁ z.val w
  let E := realCompleteCubicTest C C₀ C₁ z.val w - realFrozenCubicTest C c z.val w₀
  have same : E = ((U - V) + W) / 3 := by
    change (U + W) / 3 - V / 3 = _
    ring
  have estimate : ‖E‖ₑ ≤ A * ENNReal.ofReal ℓ * X ^ 3 + (E₀ + K₀) * Y * X ^ 2 := by
    rw [same]
    exact (((norm_div_three_le _).trans (eNorm_add_le _ _)).trans
      (add_le_add principalBound lowerBound)).trans_eq (by ring)
  have finite₁ : A * ENNReal.ofReal ℓ * X ^ 3 < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hA ENNReal.ofReal_lt_top) (ENNReal.pow_lt_top hX)
  have finite₂ : (E₀ + K₀) * Y * X ^ 2 < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hSum hY) (ENNReal.pow_lt_top hX)
  have realBound := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨finite₁,finite₂⟩).ne estimate
  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_eq_abs,
    ENNReal.toReal_add finite₁.ne finite₂.ne] at realBound
  simpa only [E, X, Y, p, A03.euclideanFieldValueL3, euclideanFieldGradientL3, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hℓ.le] using realBound

end AnalysisFormalization.QuantitativeFreezing.PrincipalBounds

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace AnalysisFormalization.QuantitativeFreezing.PrincipalBounds

open Metric Set AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open scoped ContDiff

def CoefficientRatesAux.componentNorms {J F : Type} [NormedAddCommGroup F]
    (f : Index → Index → J → J → J → E → F) : Set ℝ :=
  {r | r = 0 ∨ ∃ a d i j k x, r = ‖f a d i j k x‖}

open CoefficientRatesAux

private theorem componentBounds {J F : Type} [Fintype J] [NormedAddCommGroup F]
    (f : Index → Index → J → J → J → E → F)
    (hc : ∀ a d i j k, Continuous (f a d i j k))
    (hp : ∀ a d i j k, HasCompactSupport (f a d i j k)) :
    0 ≤ sSup (componentNorms f) ∧
    ∀ a d i j k x, ‖f a d i j k x‖ ≤ sSup (componentNorms f) := by
  have bound (t : Index × Index × J × J × J) :
      ∃ m : ℝ, ∀ x, ‖f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 x‖ ≤ m := by
    exact (hc _ _ _ _ _).bounded_above_of_compact_support (hp _ _ _ _ _)
  choose m hm using bound
  obtain ⟨M,hM⟩ := (Set.finite_range m).bddAbove
  have bdd : BddAbove (componentNorms f) := by
    refine ⟨max 0 M, ?_⟩
    rintro r (rfl | ⟨a,d,i,j,k,x,rfl⟩)
    · exact le_max_left _ _
    · exact (hm (a,d,i,j,k) x).trans ((hM (mem_range_self _)).trans (le_max_right _ _))
  exact ⟨le_csSup bdd (Or.inl rfl),
    fun a d i j k x => le_csSup bdd (Or.inr ⟨a,d,i,j,k,x,rfl⟩)⟩

/-- Supremum over all coefficient entries and points, with zero included. -/
def coeffSize {J : Type} (C : Index → Index → J → J → J → E → ℝ) : ℝ :=
  sSup (componentNorms C)

/-- Supremum of the operator norms of the first spatial differentials. -/
def gradSize {J : Type} (C : Index → Index → J → J → J → E → ℝ) : ℝ :=
  sSup (componentNorms (fun a d i j k => fderiv ℝ (C a d i j k)))

theorem coeffNorms {J : Type} [Fintype J] (C : Index → Index → J → J → J → E → ℝ)
    (sm : ∀ a d i j k, ContDiff ℝ ∞ (C a d i j k))
    (cp : ∀ a d i j k, HasCompactSupport (C a d i j k)) :
    0 ≤ coeffSize C ∧ 0 ≤ gradSize C ∧
    (∀ a d i j k x, ‖C a d i j k x‖ ≤ coeffSize C) ∧
    (∀ a d i j k x, ‖fderiv ℝ (C a d i j k) x‖ ≤ gradSize C) := by
  obtain ⟨hm,hv⟩ := componentBounds C (fun a d i j k => (sm a d i j k).continuous) cp
  obtain ⟨hl,hd⟩ := componentBounds (fun a d i j k => fderiv ℝ (C a d i j k))
    (fun a d i j k => (sm a d i j k).continuous_fderiv (by simp))
    (fun a d i j k => (cp a d i j k).fderiv ℝ)
  exact ⟨hm,hl,hv,hd⟩

def CoefficientRatesAux.frozenNorms (a : E → E → ℝ) (S : Set E) : Set ℝ :=
  {r | r = 0 ∨ ∃ c ∈ S, ∃ n : ℕ, n ≤ 16 ∧
    ∃ ξ ∈ sphere (0 : E) 1, r = ‖iteratedFDeriv ℝ n (a c) ξ‖}

/-- Pure frequency derivatives of orders zero through sixteen on the unit sphere.
The value for an empty set of centers is zero. -/
def frozenSize (a : E → E → ℝ) (S : Set E) : ℝ :=
  sSup (frozenNorms a S)

theorem frozenNorm (a : E → E → ℝ) (S : Set E) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ c ∈ S, ∀ n : ℕ, n ≤ 16 → ∀ ξ ∈ sphere (0 : E) 1,
      ‖iteratedFDeriv ℝ n (a c) ξ‖ ≤ M) :
    0 ≤ frozenSize a S ∧ frozenSize a S ≤ M ∧
    ∀ c ∈ S, ∀ n : ℕ, n ≤ 16 → ∀ ξ ∈ sphere (0 : E) 1,
      ‖iteratedFDeriv ℝ n (a c) ξ‖ ≤ frozenSize a S := by
  have upper : ∀ r ∈ frozenNorms a S, r ≤ M := by
    rintro r (rfl | ⟨c,hc,n,hn,ξ,hξ,rfl⟩)
    · exact hM
    · exact h c hc n hn ξ hξ
  have bdd : BddAbove (frozenNorms a S) := ⟨M, fun _ hr => upper _ hr⟩
  have zero : 0 ∈ frozenNorms a S := Or.inl rfl
  exact ⟨le_csSup bdd zero, csSup_le ⟨0,zero⟩ upper,
    fun c hc n hn ξ hξ => le_csSup bdd (Or.inr ⟨c,hc,n,hn,ξ,hξ,rfl⟩)⟩

end AnalysisFormalization.QuantitativeFreezing.PrincipalBounds

end
