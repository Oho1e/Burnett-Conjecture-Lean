module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.CoefficientRates

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8900000
set_option maxRecDepth 4300
namespace AnalysisFormalization.QuantitativeFreezing.PrincipalBounds
open AnalysisFormalization.A03

open Filter MeasureTheory Metric Set AnalysisFormalization.Geometry.ConnectionDifference AnalysisFormalization.RicciSymbol
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A02.FieldAndCoefficientReview
open scoped BigOperators ContDiff ENNReal ComplexConjugate AnalysisFormalization.A03 Topology

/-- Bound the Euclidean coefficient array by a common component budget. -/
private theorem arrayLInfinity {I : Type} [Fintype I]
    (f : I → SchwartzMap E ℂ) (M : ℝ≥0∞)
    (hM : ∀ i, eLpNorm (f i : E → ℂ) ⊤ volume ≤ M) :
    eLpNorm (fieldValueArray f) ⊤ volume ≤ (Fintype.card I : ℝ≥0∞) * M := by
  classical
  let g (i : I) (x : E) : EuclideanSpace ℂ I := f i x • EuclideanSpace.single i 1
  have hSum : (∑ i, g i) = fieldValueArray f := by
    funext x
    rw [Finset.sum_apply]
    change (∑ i, fieldValueArray f x i • EuclideanSpace.single i (1 : ℂ)) = fieldValueArray f x
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun I ℂ).sum_repr (fieldValueArray f x)
  have hContinuous (i : I) : Continuous (g i) := (f i).continuous.smul continuous_const
  rw [← hSum]
  calc
    _ ≤ ∑ i, eLpNorm (g i) ⊤ volume :=
      eLpNorm_sum_le le_top
    _ ≤ ∑ _i : I, M := by
      apply Finset.sum_le_sum
      intro i _
      have hNorm (x : E) : ‖g i x‖ = ‖f i x‖ := by simp [g, norm_smul]
      have hNormLp : eLpNorm (g i) ⊤ volume = eLpNorm (f i : E → ℂ) ⊤ volume :=
        eLpNorm_congr_norm_ae (hContinuous i).aestronglyMeasurable (f i).continuous.aestronglyMeasurable
          (Eventually.of_forall hNorm)
      exact hNormLp.trans_le (hM i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem coordinateLInfinity (f : SchwartzMap E ℂ) (i : Index) :
    eLpNorm (energyPartial i f : E → ℂ) ⊤ volume ≤ eLpNorm (fderiv ℝ (f : E → ℂ)) ⊤ volume := by
  apply eLpNorm_mono (energyPartial i f).continuous.aestronglyMeasurable
  intro x
  change ‖fderiv ℝ (f : E → ℂ) x (EuclideanSpace.single i 1)‖ ≤ ‖fderiv ℝ (f : E → ℂ) x‖
  simpa only [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one] using
    (fderiv ℝ (f : E → ℂ) x).le_opNorm (EuclideanSpace.single i 1)

/-- The three value terms carry the common factor
`card I₀ * C₀.toReal`. Only the derivative term uses the gradient budget. -/
private theorem finiteModeFactor {J : Type} [Fintype J]
    (R : ℝ) (hR : 0 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ C₀ : ℝ≥0∞, C₀ < ⊤ →
      ∀ C₁ : ℝ≥0∞, C₁ < ⊤ → ∃ Q : ℝ, 0 ≤ Q ∧
      ∀ (C : Index → Index → J → J → J → SchwartzMap E ℂ),
        (∀ a d i j k, C a d i j k = C d a i k j) →
        (∀ u v i j k, eLpNorm (C u v i j k : E → ℂ) ⊤ volume ≤ C₀) →
        (∀ u v i j k, eLpNorm (fderiv ℝ (C u v i j k : E → ℂ)) ⊤ volume ≤ C₁) →
      ∀ A : ℝ, 0 ≤ A →
      ∀ (I : Type) (c : E) (ℓ : ℝ), 0 < ℓ → ℓ ≤ 1 →
      ∀ z : J → SchwartzMap E ℂ, (∀ i x, conj (z i x) = z i x) →
      tsupport (fieldValueArray z) ⊆ ball c (R * ℓ) →
      ∀ (modes : Finset I) (f : I → Fin 2 → SchwartzMap E ℂ) (b : I → Fin 2 → E → ℝ)
        (D : I → Fin 2 → ℝ),
        (∀ k j, ContDiffOn ℝ ∞ (b k j) {ξ | ξ ≠ 0}) →
        (∀ k j (t : ℝ), 0 < t → ∀ ξ, b k j (t • ξ) = t * b k j ξ) →
        (∀ k j ξ, b k j (-ξ) = -b k j ξ) → (∀ k j, 0 ≤ D k j) →
        (∀ k j n, n ≤ 16 → ∀ ξ ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ n (b k j) ξ‖ ≤ D k j) →
        (∀ k j x, conj (f k j x) = f k j x) →
        (∀ r : ℕ, r ≤ 2 →
          (∑ k ∈ modes, ∑ j : Fin 2, D k j * schwartzProfileJetLInfinity r (f k j)) ≤ A * ℓ * (ℓ⁻¹)^r) →
        (∑ k ∈ modes, ∑ j : Fin 2, ‖separatedModeEnergy C z (f k j) (b k j)‖) ≤
          (K * C₀.toReal) * A * ℓ * euclideanFieldGradientL3 z ^ 3 +
          Q * A * A02.FrequencySplit.euclideanFieldValueL3 z * euclideanFieldGradientL3 z ^ 2 := by
  classical
  obtain ⟨Kmode, hKmode, estimate⟩ := exists_separated_mode_energy_real_bound (J := J)
  let I₀ := Index × Index × J × J × J
  let P := 3 * R
  let K := Kmode * (Fintype.card I₀ : ℝ) * (1 + P + P ^ 2)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro C₀ hCfin C₁ hC₁fin
  let V : ℝ≥0∞ := (Fintype.card I₀ : ℝ≥0∞) * C₀
  let m := V.toReal
  have hmEq : m = (Fintype.card I₀ : ℝ) * C₀.toReal := by
    simp only [m, V, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hV : V < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hCfin
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  let G : ℝ≥0∞ := (Fintype.card (Index × I₀) : ℝ≥0∞) * C₁
  let l := G.toReal
  let Q := Kmode * l
  have hG : G < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hC₁fin
  have hl : 0 ≤ l := ENNReal.toReal_nonneg
  refine ⟨Q, mul_nonneg hKmode hl, ?_⟩
  intro C symm hC₀ hC₁ A hA I c ℓ hℓ hSmall z hz hSupp modes f b D smooth hom odd hD jet hReal profileSums
  let u := separatedCubicCoefficientField C
  let mActual := (eLpNorm (fieldValueArray u) ⊤ volume).toReal
  let lActual := (eLpNorm (euclideanFieldGradient u) ⊤ volume).toReal
  have hmActual : mActual ≤ m := by
    apply ENNReal.toReal_mono hV.ne (arrayLInfinity u C₀ ?_)
    rintro ⟨a, d, i, j, k⟩
    exact hC₀ a d i j k
  have hlActual : lActual ≤ l := by
    apply ENNReal.toReal_mono hG.ne
    change eLpNorm (fieldValueArray (fun p : Index × I₀ => energyPartial p.1 (u p.2))) ⊤ volume ≤ G
    apply arrayLInfinity _ C₁
    rintro ⟨e, a, d, i, j, k⟩
    exact (coordinateLInfinity (C a d i j k) e).trans (hC₁ a d i j k)
  let X := euclideanFieldGradientL3 z
  let Y := A02.FrequencySplit.euclideanFieldValueL3 z
  let w (r : ℕ) (k : I) (j : Fin 2) := D k j * schwartzProfileJetLInfinity r (f k j)
  let W (r : ℕ) := ∑ k ∈ modes, ∑ j : Fin 2, w r k j
  have hX : 0 ≤ X := ENNReal.toReal_nonneg
  have hY : 0 ≤ Y := ENNReal.toReal_nonneg
  have hW (r : ℕ) : 0 ≤ W r := Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hD k j) (schwartz_profile_jet_Linfinity_nonnegative r (f k j))
  have hPoincare : Y ≤ P * ℓ * X := euclidean_field_patch_poincare z c R ℓ hR hℓ hSupp
  have invScale : ℓ * ℓ⁻¹ = 1 := mul_inv_cancel₀ hℓ.ne'
  have scale₀ : W 0 ≤ A * ℓ := by
    simpa only [W, w, pow_zero, mul_one] using profileSums 0 (by decide)
  have scale₁ : W 1 ≤ A := calc
    _ ≤ A * ℓ * ℓ⁻¹ := by simpa only [W, w, pow_one] using profileSums 1 (by decide)
    _ = A := by rw [mul_assoc, invScale, mul_one]
  have scale₂ : W 2 ≤ A * ℓ⁻¹ := calc
    _ ≤ A * ℓ * (ℓ⁻¹)^2 := profileSums 2 (by decide)
    _ = A * (ℓ * ℓ⁻¹) * ℓ⁻¹ := by ring
    _ = _ := by rw [invScale, mul_one]
  have oneMode (k : I) (j : Fin 2) :
      ‖separatedModeEnergy C z (f k j) (b k j)‖ ≤ Kmode *
        ((m * X ^ 3) * w 0 k j + (m * Y * X ^ 2) * w 1 k j +
          (l * Y * X ^ 2) * w 0 k j + (m * Y ^ 2 * X) * w 2 k j) := by
    have hw (r : ℕ) : 0 ≤ w r k j :=
      mul_nonneg (hD k j) (schwartz_profile_jet_Linfinity_nonnegative r (f k j))
    calc
      _ ≤ Kmode * D k j *
          (mActual * schwartzProfileJetLInfinity 0 (f k j) * X ^ 3 +
            (mActual * schwartzProfileJetLInfinity 1 (f k j) +
              lActual * schwartzProfileJetLInfinity 0 (f k j)) * Y * X ^ 2 +
            mActual * schwartzProfileJetLInfinity 2 (f k j) * Y ^ 2 * X) :=
        estimate (b k j) (smooth k j) (hom k j) (odd k j) (D k j) (hD k j) (jet k j)
          (f k j) C z (hReal k j) symm hz
      _ = Kmode * ((mActual * X ^ 3) * w 0 k j + (mActual * Y * X ^ 2) * w 1 k j +
            (lActual * Y * X ^ 2) * w 0 k j + (mActual * Y ^ 2 * X) * w 2 k j) := by
        dsimp only [w]
        ring
      _ ≤ _ := by
        have hFirst := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmActual (pow_nonneg hX 3)) (hw 0)
        have hSecond := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmActual hY) (sq_nonneg X)) (hw 1)
        have hGradient := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlActual hY) (sq_nonneg X)) (hw 0)
        have hThird := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmActual (sq_nonneg Y)) hX) (hw 2)
        exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hFirst hSecond) hGradient) hThird) hKmode
  have sumMode : (∑ k ∈ modes, ∑ j : Fin 2, ‖separatedModeEnergy C z (f k j) (b k j)‖) ≤ Kmode *
      ((m * X ^ 3) * W 0 + (m * Y * X ^ 2) * W 1 +
        (l * Y * X ^ 2) * W 0 + (m * Y ^ 2 * X) * W 2) := by
    refine (Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun j _ => oneMode k j))).trans_eq ?_
    simp only [W, Finset.sum_add_distrib, ← Finset.mul_sum]
  have term₀ : (m * X ^ 3) * W 0 ≤ (m * A) * ℓ * X ^ 3 :=
    (mul_le_mul_of_nonneg_left scale₀ (by positivity)).trans_eq (by ring)
  have term₁ : (m * Y * X ^ 2) * W 1 ≤ (m * P * A) * ℓ * X ^ 3 := calc
    _ ≤ (m * (P * ℓ * X) * X ^ 2) * A :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPoincare hm) (sq_nonneg X))
        scale₁ (hW 1) (by positivity)
    _ = _ := by ring
  have derivativeCoefficient : (l * Y * X ^ 2) * W 0 ≤ l * A * Y * X ^ 2 := calc
    _ ≤ (l * Y * X ^ 2) * (A * ℓ) := mul_le_mul_of_nonneg_left scale₀ (by positivity)
    _ ≤ (l * Y * X ^ 2) * A :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hA hSmall) (by positivity)
    _ = _ := by ring
  have term₂ : (m * Y ^ 2 * X) * W 2 ≤ (m * P ^ 2 * A) * ℓ * X ^ 3 := calc
    _ ≤ (m * (P * ℓ * X) ^ 2 * X) * (A * ℓ⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hY hPoincare 2) hm) hX) scale₂ (hW 2) (by positivity)
    _ = (m * P ^ 2 * A) * ℓ * X ^ 3 * (ℓ * ℓ⁻¹) := by ring
    _ = _ := by rw [invScale, mul_one]
  refine sumMode.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add term₀ term₁) derivativeCoefficient) term₂) hKmode |>.trans_eq ?_)
  change Kmode * _ = (K * C₀.toReal) * A * ℓ * X ^ 3 + Q * A * Y * X ^ 2
  rw [hmEq]
  dsimp only [K, Q]
  ring

/-- The extension window and the normalized leading constant are fixed before
the two coefficient budgets. The value factor persists through the jet limit. -/
private theorem summedModeFactor {J : Type} [Fintype J]
    (χ : CoordinateSpace → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (S P R : ℝ) (hS : 0 ≤ S) (hP : 0 < P) (hSP : S < P) (hR : 0 < R)
    (support : tsupport χ ⊆ closedBall (0 : CoordinateSpace) S) (L : ℕ) (hL : 7 < L) :
    ∃ (ρ : CoordinateSpace → ℝ) (hρ : ContDiff ℝ ∞ ρ)
      (hSuppρ : tsupport ρ ⊆ ball (0 : CoordinateSpace) P) (K : ℝ),
      0 ≤ K ∧ HasCompactSupport ρ ∧
      (∀ (a : CoordinateSpace → CoordinateSpace → ℝ) (c : CoordinateSpace) (ℓ : ℝ),
        0 < ℓ → ℓ ≤ 1 → ∀ ξ : CoordinateSpace, ContDiff ℝ ∞ (fun x => a x ξ) →
        ∀ x : CoordinateSpace,
          HasSum (fun k : Index → ℤ => ∑ j : Fin 2, localizedRealSpatialModeProfile P k ρ c ℓ j x *
            localizedRealSpatialAngularMode P k χ a c ℓ j ξ)
            ((χ (ℓ⁻¹ • (x - c))) ^ 2 * (a x ξ - a c ξ))) ∧
      ∀ C₀ : ℝ≥0∞, C₀ < ⊤ →
      ∀ C₁ : ℝ≥0∞, C₁ < ⊤ → ∃ Q : ℝ, 0 ≤ Q ∧
      ∀ (C : Index → Index → J → J → J → SchwartzMap E ℂ),
        (∀ a d i j k, C a d i j k = C d a i k j) →
        (∀ u v i j k, eLpNorm (C u v i j k : E → ℂ) ⊤ volume ≤ C₀) →
        (∀ u v i j k, eLpNorm (fderiv ℝ (C u v i j k : E → ℂ)) ⊤ volume ≤ C₁) →
      ∀ (a : CoordinateSpace → CoordinateSpace → ℝ) (centers U : Set CoordinateSpace),
        IsOpen U → sphere (0 : CoordinateSpace) 1 ⊆ U →
        (∀ x : CoordinateSpace, ContDiffOn ℝ ∞ (a x) U) →
        (∀ r : ℕ, ∀ ξ ∈ U, ContDiff ℝ ∞ (fun x => iteratedFDeriv ℝ r (a x) ξ)) →
        (∀ H : ℕ, ∃ B : ℝ, 0 ≤ B ∧ SpatialAngularJetBound a centers U S L H B) →
        (∀ x ξ, a x (-ξ) = -a x ξ) →
        (∀ x (t : ℝ), 0 < t → ∀ ξ, a x (t • ξ) = t * a x ξ) →
        ∀ M : ℝ, 0 ≤ M → SpatialAngularJetBound a centers U S L 16 M →
        ∀ c ∈ centers, ∀ (ℓ : ℝ) (hℓ : 0 < ℓ), ℓ ≤ 1 →
        ∀ z : J → SchwartzMap CoordinateSpace ℂ, (∀ i x, conj (z i x) = z i x) →
          tsupport (fieldValueArray z) ⊆ ball c (R * ℓ) →
          let f (k : Index → ℤ) (j : Fin 2) := localizedRealSpatialModeSchwartz P k ρ hρ hSuppρ c ℓ hℓ j
          let b (k : Index → ℤ) (j : Fin 2) := localizedRealSpatialAngularMode P k χ a c ℓ j
          ∃ h : ∀ k j i, SeparatedModeLpJet (f k j) (b k j) (z i),
            (∀ i : J, Summable (fun k : Index → ℤ => ∑ j : Fin 2, ‖(h k j i).valueLp‖)) ∧
            (∀ p : Index × J, Summable (fun k : Index → ℤ => ∑ j : Fin 2, ‖(h k j p.2).coordinateLp p.1‖)) ∧
            ∃ V : PatchFieldLpJet J,
              HasSum (fun k : Index → ℤ => ∑ j : Fin 2, separatedModeFieldLpJet (f k j) (b k j) z (h k j)) V ∧
              (∀ p : Index × J, HasWeakCoordinateDerivative3 (V.1 p.2) (V.2 p) p.1) ∧
              ‖principalCubicLpFunctional C z V‖ ≤ (K * C₀.toReal) * M * ℓ * euclideanFieldGradientL3 z ^ 3 +
                Q * M * A02.FrequencySplit.euclideanFieldValueL3 z * euclideanFieldGradientL3 z ^ 2 := by
  classical
  obtain ⟨ρ, Rρ, hρ, compact, _, hSuppρ, _, rangeρ, jetρ, expansion⟩ :=
    exists_localized_spatial_real_fourier_expansion χ hχ S P hS hP hSP support
  obtain ⟨Kprofile, hKprofile, profileSum⟩ := exists_weighted_spatial_profile_sum_bound P L hL
  obtain ⟨Kangular, hKangular, angular⟩ :=
    exists_localized_angular_mode_sphere_jet_bound χ hχ S P hS hP hSP.le support L
  obtain ⟨Kenergy, hKenergy, selectFinite⟩ :=
    finiteModeFactor (J := J) R hR
  let B := max 1 Rρ
  have hB : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
  have profileJets (r : ℕ) (hr : r ≤ 2) (y : CoordinateSpace) : ‖iteratedFDeriv ℝ r ρ y‖ ≤ B := by
    interval_cases r
    · rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (rangeρ y).1]
      exact (rangeρ y).2.trans (le_max_left _ _)
    · exact (jetρ y).1.trans (le_max_right _ _)
    · exact (jetρ y).2.trans (le_max_right _ _)
  let K := Kenergy * Kprofile * B * Kangular
  refine ⟨ρ, hρ, hSuppρ, K, by dsimp only [K]; positivity, compact, ?_, ?_⟩
  · intro a c ℓ hℓ hSmall ξ hξ x
    simpa [Fin.sum_univ_two, localizedRealSpatialModeProfile, localizedRealSpatialAngularMode] using
      expansion a c ℓ hℓ hSmall ξ hξ x
  · intro C₀ hCfin C₁ hC₁fin
    obtain ⟨Qenergy, hQenergy, finite⟩ := selectFinite C₀ hCfin C₁ hC₁fin
    let Q := Qenergy * Kprofile * B * Kangular
    refine ⟨Q, by dsimp only [Q]; positivity, ?_⟩
    intro C symm hC₀ hC₁ a centers U hU hSphere hfreq hspatial hHigher hOdd hHom M hM hJets
      c hc ℓ hℓ hSmall z hz hSupp f b
    let I := Index → ℤ
    let D (k : I) (_ : Fin 2) := Kangular * M * ℓ / (spatialLatticeWeight k)^L
    have hMode (k : I) (j : Fin 2) :=
      angular a centers U hU hSphere hfreq hspatial hHigher hOdd hHom M hM hJets c hc ℓ hℓ hSmall k j
    have hSmooth (k : I) (j : Fin 2) : ContDiffOn ℝ ∞ (b k j) {ξ | ξ ≠ 0} := (hMode k j).1
    have hHomogeneous (k : I) (j : Fin 2) (t : ℝ) (ht : 0 < t) (ξ : CoordinateSpace) :
        b k j (t • ξ) = t * b k j ξ := (hMode k j).2.1 t ht ξ
    have hD (k : I) (j : Fin 2) : 0 ≤ D k j := by dsimp only [D, spatialLatticeWeight]; positivity
    let A := Kprofile * B * (Kangular * M)
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    have weights (r : ℕ) (hr : r ≤ 2) :
        Summable (fun k : I => ∑ j : Fin 2, D k j * schwartzProfileJetLInfinity r (f k j)) ∧
          ∀ modes : Finset I,
            (∑ k ∈ modes, ∑ j : Fin 2, D k j * schwartzProfileJetLInfinity r (f k j)) ≤ A * ℓ * (ℓ⁻¹)^r := by
      have each (k : I) :
          (∑ j : Fin 2, D k j * schwartzProfileJetLInfinity r (f k j)) =
            D k 0 * spatialProfileJetLInfinity r (localizedSpatialCosineProfile P k ρ c ℓ) +
            D k 1 * spatialProfileJetLInfinity r (localizedSpatialSineProfile P k ρ c ℓ) := by
        have profileNorm (j : Fin 2) : schwartzProfileJetLInfinity r (f k j) =
            spatialProfileJetLInfinity r (localizedRealSpatialModeProfile P k ρ c ℓ j) :=
          localized_real_spatial_mode_schwartz_Linfinity P k ρ hρ hSuppρ c ℓ hℓ j r
        rw [Fin.sum_univ_two, profileNorm 0, profileNorm 1]
        simp [localizedRealSpatialModeProfile]
      simp_rw [each]
      have hProfile := profileSum ρ B hρ hB profileJets c ℓ hℓ (fun k => D k 0) (fun k => D k 1)
        (Kangular * M) (mul_nonneg hKangular hM) (fun k => ⟨hD k 0, le_rfl⟩)
        (fun k => ⟨hD k 1, le_rfl⟩) r hr
      exact ⟨hProfile.1, hProfile.2.2⟩
    choose h certify using fun i : J =>
      exists_summable_separated_mode_jets f b D hSmooth hHomogeneous hD
        (fun k j => (hMode k j).2.2.2) (fun r hr => (weights r hr).1) (z i)
    refine ⟨fun k j i => h i k j, fun i => (certify i).1, fun p => (certify p.2).2.1 p.1, ?_⟩
    let modeJet (k : I) (j : Fin 2) := separatedModeFieldLpJet (f k j) (b k j) z (fun i => h i k j)
    let v (k : I) (i : J) := ∑ j : Fin 2, (h i k j).valueLp
    let d (k : I) (p : Index × J) := ∑ j : Fin 2, (h p.2 k j).coordinateLp p.1
    let V : PatchFieldLpJet J := (fun i => ∑' k, v k i, fun p => ∑' k, d k p)
    let series (k : I) := ∑ j : Fin 2, modeJet k j
    have phaseSum (k : I) : series k = (v k, d k) := by
      apply Prod.ext
      · funext i
        simp only [series, Prod.fst_sum, Finset.sum_apply, modeJet, separatedModeFieldLpJet, v]
      · funext p
        simp only [series, Prod.snd_sum, Finset.sum_apply, modeJet, separatedModeFieldLpJet, d]
    have valueSum : HasSum v V.1 := Pi.hasSum.mpr fun i => (certify i).2.2.1
    have derivativeSum : HasSum d V.2 :=
      Pi.hasSum.mpr fun p => ((certify p.2).2.2.2 p.1).1
    have jetSum : HasSum series V := by
      rw [show series = (fun k => (v k, d k)) from funext phaseSum]
      exact valueSum.prodMk derivativeSum
    refine ⟨V, jetSum, fun p => ((certify p.2).2.2.2 p.1).2, ?_⟩
    let F := principalCubicLpFunctional C z
    have hLimit := (continuous_norm.tendsto (F V)).comp (jetSum.mapL F)
    apply le_of_tendsto hLimit
    apply Eventually.of_forall
    intro truncation
    have hModeFunctional (k : I) (j : Fin 2) : F (modeJet k j) = separatedModeEnergy C z (f k j) (b k j) :=
      principal_cubic_Lp_functional_mode C z (f k j) (b k j) (hSmooth k j) (hHomogeneous k j) (fun i => h i k j)
    have hReal (k : I) (j : Fin 2) (x : CoordinateSpace) : conj (f k j x) = f k j x := by
      change conj (localizedRealSpatialModeSchwartz P k ρ hρ hSuppρ c ℓ hℓ j x) =
        localizedRealSpatialModeSchwartz P k ρ hρ hSuppρ c ℓ hℓ j x
      rw [localized_real_spatial_mode_schwartz_apply]
      simp
    change ‖∑ k ∈ truncation, F (series k)‖ ≤ (K * C₀.toReal) * M * ℓ * euclideanFieldGradientL3 z ^ 3 +
      Q * M * A02.FrequencySplit.euclideanFieldValueL3 z * euclideanFieldGradientL3 z ^ 2
    simp only [series, map_sum, hModeFunctional]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_sum_le _ _)).trans ?_
    have hFinite := finite C symm hC₀ hC₁ A hA I c ℓ hℓ hSmall z hz hSupp truncation f b D
      hSmooth hHomogeneous (fun k j => (hMode k j).2.2.1) hD
      (fun k j => (hMode k j).2.2.2) hReal (fun r hr => (weights r hr).2 truncation)
    exact hFinite.trans_eq (by dsimp only [A, K, Q]; ring)

/-- Localized left freezing with an exact linear leading factor in the value
budget, including the zero budget. The symmetrization cost enters the remainder. -/
theorem fourierFactor {J : Type} [Fintype J]
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (S P R : ℝ) (hS : 0 ≤ S) (hP : 0 < P) (hSP : S < P) (hR : 0 < R)
    (support : tsupport χ ⊆ closedBall (0 : E) S) (N : ℕ) (hN : 7 < N) :
    ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ C₀ : ℝ≥0∞, C₀ < ⊤ →
      ∀ C₁ : ℝ≥0∞, C₁ < ⊤ → ∃ B : ℝ, 0 ≤ B ∧
      ∀ (C : Index → Index → J → J → J → SchwartzMap E ℂ),
        (∀ a d i j k, C a d i j k = C d a i k j) →
        (∀ u v i j k, eLpNorm (C u v i j k : E → ℂ) ⊤ volume ≤ C₀) →
        (∀ u v i j k, eLpNorm (fderiv ℝ (C u v i j k : E → ℂ)) ⊤ volume ≤ C₁) →
      ∀ (a : E → E → ℝ) (centers U : Set E),
        IsOpen U → sphere (0 : E) 1 ⊆ U →
        (∀ x : E, ContDiffOn ℝ ∞ (a x) U) →
        (∀ ξ : E, ContDiff ℝ ∞ (fun x => a x ξ)) →
        (∀ r : ℕ, ∀ ξ ∈ U, ContDiff ℝ ∞ (fun x => iteratedFDeriv ℝ r (a x) ξ)) →
        (∀ H : ℕ, ∃ D : ℝ, 0 ≤ D ∧ SpatialAngularJetBound a centers U S N H D) →
        (∀ x ξ, a x (-ξ) = -a x ξ) →
        (∀ x (t : ℝ), 0 < t → ∀ ξ, a x (t • ξ) = t * a x ξ) →
        ∀ D : ℝ, 0 ≤ D → SpatialAngularJetBound a centers U S N 16 D →
        ∀ c ∈ centers, ∀ (ℓ : ℝ), 0 < ℓ → ℓ ≤ 1 →
        ∀ z : J → SchwartzMap E ℂ, (∀ i x, conj (z i x) = z i x) →
          tsupport (fieldValueArray z) ⊆ ball c (R * ℓ) →
          ∃ V : PatchFieldLpJet J,
            (∀ i : J, (V.1 i : E → ℂ) =ᵐ[volume] fun x =>
              radianSkewAction (fun ξ => (χ (ℓ⁻¹ • (x - c))) ^ 2 * (a x ξ - a c ξ)) (z i) x) ∧
            (∀ p : Index × J, HasWeakCoordinateDerivative3 (V.1 p.2) (V.2 p) p.1) ∧
            ‖principalCubicLpFunctional C z V‖ₑ ≤
              ENNReal.ofReal ((Kt * C₀.toReal) * D * ℓ * euclideanFieldGradientL3 z ^ 3) +
              ENNReal.ofReal (B * D) * eLpNorm (fieldValueArray z) (ENNReal.ofReal 3) volume *
                euclideanFieldGradientNorm z ^ 2 := by
  classical
  obtain ⟨ρ, hρ, hSupport, Kt, hKt, hCompact, hExpansion, selectModeBound⟩ :=
    summedModeFactor (J := J) χ hχ S P R hS hP hSP hR support N hN
  obtain ⟨K₁, K₂, hK₁, hK₂, hSymmBound⟩ :=
    exists_localized_symmetrization_remainder_energy_bound (J := J) N hN P R hP hR ρ hρ hSupport
  obtain ⟨Ka, hKa, hAngles⟩ := exists_localized_angular_mode_sphere_jet_bound χ hχ S P hS hP hSP.le support N
  refine ⟨Kt, hKt, ?_⟩
  intro C₀ hCfin C₁ hC₁fin
  let A := Kt * C₀.toReal
  have hA : 0 ≤ A := mul_nonneg hKt ENNReal.toReal_nonneg
  obtain ⟨Q, hQ, hModeBound⟩ := selectModeBound C₀ hCfin C₁ hC₁fin
  let Bsymm := (3 * K₁ + 6 * R * K₂) * Ka
  have hBsymm : 0 ≤ Bsymm := by dsimp only [Bsymm]; positivity
  let P₀ : ℝ≥0∞ := (Fintype.card ((Index × J) × (Index × J)) : ℝ≥0∞) * Fintype.card J * C₀
  have hP₀ : P₀ < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _)) hCfin
  let B := Q + P₀.toReal * Bsymm
  refine ⟨B, add_nonneg hQ (mul_nonneg ENNReal.toReal_nonneg hBsymm), ?_⟩
  intro C symm hC₀ hC₁ a centers U hU hSphere hFreq hSlice hSpat hHigh hOdd hHom D hD hSpec
    c hc ℓ hℓ hSmall z hz hZ
  let I := Index → ℤ
  let f (k : I) (j : Fin 2) := localizedRealSpatialModeSchwartz P k ρ hρ hSupport c ℓ hℓ j
  let b (k : I) (j : Fin 2) := localizedRealSpatialAngularMode P k χ a c ℓ j
  let budget (k : I) (_ : Fin 2) := Ka * D * ℓ / spatialLatticeWeight k ^ N
  have hAngle (k : I) (j : Fin 2) :=
    hAngles a centers U hU hSphere hFreq hSpat hHigh hOdd hHom
      D hD hSpec c hc ℓ hℓ hSmall k j
  have hBudget (k : I) (j : Fin 2) : 0 ≤ budget k j ∧
      budget k j ≤ (Ka * D) * ℓ / spatialLatticeWeight k ^ N := by
    exact ⟨by dsimp only [budget, spatialLatticeWeight]; positivity, le_rfl⟩
  obtain ⟨h, _, _, Vmode, hSumMode, hWeakMode, hNormMode⟩ :=
    hModeBound C symm hC₀ hC₁ a centers U hU hSphere hFreq hSpat hHigh hOdd hHom D hD hSpec
      c hc ℓ hℓ hSmall z hz hZ
  obtain ⟨v, _, Vsymm, hAe, _, hSumSymm, hWeakSymm, hNormSymm⟩ :=
    hSymmBound b budget (fun k j => (hAngle k j).1)
      (fun k j => (hAngle k j).2.1)
      (fun k j n hn => (hAngle k j).2.2.2 n (hn.trans (by norm_num)))
      c ℓ hℓ (Ka * D) (mul_nonneg hKa hD) hBudget C C₀ hC₀ z hZ
  let W := Vmode - Vsymm
  refine ⟨W, ?_, ?_, ?_⟩
  · intro i
    let valueSlot : PatchFieldLpJet J →L[ℂ] PatchLp3 :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (J → PatchLp3) (Index × J → PatchLp3))
    have hVsum : HasSum (fun k => ∑ j, (h k j i).valueLp) (Vmode.1 i) := by
      have hMapped := hSumMode.mapL valueSlot
      simp only [map_sum valueSlot] at hMapped
      exact hMapped
    apply actual_left_series_L3_eq_sub_symmetrization_remainder f b (z i)
      (fun x ξ => (χ (ℓ⁻¹ • (x - c))) ^ 2 * (a x ξ - a c ξ))
      (fun k j => (h k j i).valueLp) (v i) (Vmode.1 i) (Vsymm.1 i)
      hVsum (hSumSymm i) (fun k j => MemLp.coeFn_toLp (h k j i).value) (hAe i)
    intro x
    exact actual_left_radian_skew_series χ hχ S P hS hP hSP.le support N hN
      ρ hρ hCompact a centers U hU hSphere hFreq hSpat hHigh hOdd hHom D hD hSpec
      c hc ℓ hℓ hSmall (z i) x (fun ξ => hExpansion a c ℓ hℓ hSmall ξ (hSlice ξ) x)
  · intro p
    exact left_weak_coordinate_of_symmetrization_remainder _ _ _ _ p.1 (hWeakMode p) (hWeakSymm p).2
  · let F := principalCubicLpFunctional C z
    let M := ENNReal.ofReal (A * D * ℓ * euclideanFieldGradientL3 z ^ 3)
    let X := euclideanFieldGradientNorm z
    let Y := eLpNorm (fieldValueArray z) (ENNReal.ofReal 3) volume
    have hX : X < ⊤ := euclideanFieldGradientNorm_lt_top z
    have hY : Y < ⊤ := (fieldValueArray_memLp z _).eLpNorm_lt_top
    have hQD : 0 ≤ Q * D := mul_nonneg hQ hD
    have h1 : ‖F Vmode‖ₑ ≤ M + ENNReal.ofReal (Q * D) * Y * X ^ 2 := by
      rw [← ofReal_norm]
      have hMode := ENNReal.ofReal_le_ofReal hNormMode
      change ENNReal.ofReal ‖F Vmode‖ ≤ ENNReal.ofReal
        (A * D * ℓ * euclideanFieldGradientL3 z ^ 3 + Q * D * Y.toReal * X.toReal ^ 2) at hMode
      have hMain : 0 ≤ A * D * ℓ * euclideanFieldGradientL3 z ^ 3 :=
        mul_nonneg (mul_nonneg (mul_nonneg hA hD) hℓ.le) (pow_nonneg ENNReal.toReal_nonneg 3)
      have hValue : 0 ≤ Q * D * Y.toReal := mul_nonneg hQD ENNReal.toReal_nonneg
      rw [ENNReal.ofReal_add hMain (mul_nonneg hValue (sq_nonneg _)), ENNReal.ofReal_mul hValue,
        ENNReal.ofReal_mul hQD, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hX.ne, ENNReal.ofReal_toReal hY.ne] at hMode
      exact hMode
    have h2 := hNormSymm
    rw [show ENNReal.ofReal (K₁ * (Ka * D)) +
        2 * (ENNReal.ofReal (K₁ * (Ka * D)) + ENNReal.ofReal (3 * R * K₂ * (Ka * D))) =
        ENNReal.ofReal (Bsymm * D) by
      have h1 : 0 ≤ K₁ * (Ka * D) := by positivity
      have h2 : 0 ≤ 3 * R * K₂ * (Ka * D) := by positivity
      have hTwo : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [← ENNReal.ofReal_add h1 h2, hTwo,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add h1 (by positivity)]
      congr 1
      dsimp only [Bsymm]
      ring] at h2
    change ‖F Vsymm‖ₑ ≤ P₀ * ENNReal.ofReal (Bsymm * D) * Y * X ^ 2 at h2
    have hCombine : ENNReal.ofReal (Q * D) + P₀ * ENNReal.ofReal (Bsymm * D) =
        ENNReal.ofReal (B * D) := by
      have hSymmScale : P₀ * ENNReal.ofReal (Bsymm * D) =
          ENNReal.ofReal (P₀.toReal * (Bsymm * D)) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hP₀.ne]
      rw [hSymmScale,
        ← ENNReal.ofReal_add hQD (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hBsymm hD))]
      congr 1
      dsimp only [B]
      ring
    rw [show F W = F Vmode - F Vsymm by simp only [W, map_sub]]
    calc
      _ ≤ ‖F Vmode‖ₑ + ‖F Vsymm‖ₑ := by
        rw [← ofReal_norm (F Vmode - F Vsymm), ← ofReal_norm (F Vmode),
          ← ofReal_norm (F Vsymm), ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
      _ ≤ (M + ENNReal.ofReal (Q * D) * Y * X ^ 2) + P₀ * ENNReal.ofReal (Bsymm * D) * Y * X ^ 2 :=
        add_le_add h1 h2
      _ = M + (ENNReal.ofReal (Q * D) + P₀ * ENNReal.ofReal (Bsymm * D)) * Y * X ^ 2 := by ring
      _ = _ := by rw [hCombine]

end AnalysisFormalization.QuantitativeFreezing.PrincipalBounds

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace AnalysisFormalization.QuantitativeFreezing.PrincipalBounds
open AnalysisFormalization.A03 AnalysisFormalization.V03

open Filter Function MeasureTheory Metric Set AnalysisFormalization.A03 AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.RicciSymbol
open AnalysisFormalization.A02.FieldAndCoefficientReview (fieldValueArray)
open scoped ComplexConjugate ContDiff ENNReal Topology

/-- Localized freezing with both constants uniform. At fixed scale a numerical
comparison bound selects the secondary constant before all concrete data. -/
theorem symbolFactor {J : Type} [Fintype J]
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (S P R : ℝ)
    (hS : 0 ≤ S) (hP : 0 < P) (hSP : S < P) (hR : 0 < R)
    (hφS : tsupport φ ⊆ closedBall (0 : E) S) :
    ∃ Kt : ℝ, 0 ≤ Kt ∧
      ∀ C₀ : ℝ≥0∞, C₀ < ⊤ → ∀ Ma : ℝ, 0 ≤ Ma →
      ∀ (C₁ : ℝ≥0∞), C₁ < ⊤ →
      ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∀ G : ℝ≥0∞, G < ⊤ →
      ∃ D : ℝ≥0∞, D < ⊤ ∧
      ∀ (C : Index → Index → J → J → J → SchwartzMap E ℂ),
        (∀ a b i j k, C a b i j k = C b a i k j) →
        (∀ a b i j k, eLpNorm (C a b i j k : E → ℂ) ⊤ volume ≤ C₀) →
        (∀ a b i j k, eLpNorm (fderiv ℝ (C a b i j k : E → ℂ)) ⊤ volume ≤ C₁) →
      ∀ (a β : E → E → ℝ) (K : Set E), IsCompact K →
        ContDiff ℝ ∞ (uncurry β) → (∀ x ∉ K, ∀ ξ, β x ξ = 0) →
        (∀ x ξ, 1 < ‖ξ‖ → β x ξ = a x ξ) →
        (∀ x ξ, a x (-ξ) = -a x ξ) →
        (∀ x (t : ℝ), 0 < t → ∀ ξ, a x (t • ξ) = t * a x ξ) →
        Mixed a Ma →
      ∀ (η : E → ℝ → SchwartzMap E ℂ),
        (∀ c ℓ x, 0 < ℓ → η c ℓ x = (φ (ℓ⁻¹ • (x - c)) : ℂ)) →
      ∀ (B : SchwartzMap E ℂ → E → ℂ) (B₀ : E → SchwartzMap E ℂ → E → ℂ),
        (∀ c : E,
          SchwartzOrderZeroJetBound
            (fun u => (-Complex.I) •
              (sandwichedScalarTest (η c ℓ) (fun v => B v - B₀ c v) u -
                radianLeftQuantization (localizedFrozenPrincipalSymbol a c (η c ℓ)) u)) G G) →
      ∀ (c : E) (z : J → SchwartzMap E ℂ),
        (∀ i x, conj (z i x) = z i x) →
        tsupport (fieldValueArray z) ⊆ ball c (R * ℓ) →
        ∀ w : J → SchwartzMap E ℂ,
        (∀ i x, w i x = (-Complex.I) * sandwichedScalarTest (η c ℓ) (fun v => B v - B₀ c v) (z i) x) →
        ‖principalPatchTestEnergy C z (fun i => w i)‖ₑ ≤
          ENNReal.ofReal (Kt * C₀.toReal * Ma * ℓ * euclideanFieldGradientL3 z ^ 3) +
          D * eLpNorm (fieldValueArray z) (ENNReal.ofReal 3) volume * euclideanFieldGradientNorm z ^ 2 := by
  obtain ⟨A, hA, chooseSecondary⟩ :=
    fourierFactor (J := J) φ hφ S P R hS hP hSP hR
      hφS 8 (by decide)
  refine ⟨A, hA, ?_⟩
  intro C₀ hCfin Ma hMa C₁ hC₁fin
  obtain ⟨L, _, estimate⟩ := chooseSecondary C₀ hCfin C₁ hC₁fin
  intro ℓ hℓ hℓ₁ G hG
  let P₀ : ℝ≥0∞ := (Fintype.card ((Index × J) × (Index × J)) : ℝ≥0∞) * Fintype.card J * C₀
  let E₀ : ℝ≥0∞ := ENNReal.ofReal (L * Ma)
  let E₁ : ℝ≥0∞ := G + 2 * (G + G * ENNReal.ofReal (3 * (R * ℓ)))
  have hP₀ : P₀ < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _)) hCfin
  have hTwo : (2 : ℝ≥0∞) < ⊤ := by simp
  have hE₁ : E₁ < ⊤ := ENNReal.add_lt_top.mpr ⟨hG, ENNReal.mul_lt_top hTwo
    (ENNReal.add_lt_top.mpr ⟨hG, ENNReal.mul_lt_top hG ENNReal.ofReal_lt_top⟩)⟩
  refine ⟨E₀ + P₀ * E₁, ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top hP₀ hE₁⟩, ?_⟩
  intro C hSymm hC hC₁ a β K hK hβ hOff hHigh hOdd hHom hMaBudget η hη B B₀ comm
  obtain ⟨U, hU, hSphere, hSubset, hFreq, hBase, hMixed, hBudget⟩ :=
    local_principal_symbol_annulus_data a β K hK hβ hOff hHigh hHom
  have hAngular (H : ℕ) :
      ∃ D : ℝ, 0 ≤ D ∧ SpatialAngularJetBound a univ U S 8 H D := by
    obtain ⟨D, hD, h⟩ := hBudget H 8
    refine ⟨D, hD, ?_⟩
    intro c _ ξ hξ r hr j _ hj x _
    exact h r hr j (by simpa only [max_eq_right (by decide : (1 : ℕ) ≤ 8)] using hj) x ξ hξ
  intro c z hz hSupport w hw
  obtain ⟨V, hV, hWeak, hEnergy⟩ := estimate C hSymm hC hC₁ a univ U hU hSphere hFreq hBase hMixed
    hAngular hOdd hHom Ma hMa (hMaBudget.spatial S hSubset) c (mem_univ c) ℓ hℓ hℓ₁ z hz hSupport
  let M := ENNReal.ofReal (A * C₀.toReal * Ma * ℓ * euclideanFieldGradientL3 z ^ 3)
  let Y := eLpNorm (fieldValueArray z) (ENNReal.ofReal 3) volume
  let X := euclideanFieldGradientNorm z
  have hEnergy' : ‖principalCubicLpFunctional C z V‖ₑ ≤ M + E₀ * Y * X ^ 2 := hEnergy
  have hTest := localized_weyl_principal_freezing_of_left_bound C z B (B₀ c) a c (η c ℓ)
    (fun x => φ (ℓ⁻¹ • (x - c))) (fun x => hη c ℓ x hℓ) R ℓ hR hℓ hSupport
    C₀ hC G (M + E₀ * Y * X ^ 2) (comm c) V hV hWeak hEnergy' w hw
  change ‖principalPatchTestEnergy C z (fun i => w i)‖ₑ ≤ M + (E₀ + P₀ * E₁) * Y * X ^ 2
  calc
    _ ≤ M + E₀ * Y * X ^ 2 + P₀ * E₁ * Y * X ^ 2 := hTest
    _ = _ := by ring

end AnalysisFormalization.QuantitativeFreezing.PrincipalBounds

end
