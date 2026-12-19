module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.OriginalCubicFreezing

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace AnalysisFormalization.QuantitativeFreezing.InfraredBounds
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview
open AnalysisFormalization.A03 AnalysisFormalization.V03 AnalysisFormalization.V03.Palatini
open AnalysisFormalization.V03.Palatini.InfraredCubicEstimates
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology BigOperators AnalysisFormalization.A03

/-- The polarized frozen density on a multiplier output, without assuming
the homogeneous multiplier takes Schwartz fields into Schwartz fields. -/
def testAt {J : Type} [Fintype J]
    (C : Index → Index → J → J → J → E → ℝ) (c : E)
    (b : E → ℝ) (z : J → SchwartzMap E ℂ) : ℝ :=
  realPrincipalVariation (fun a d i j k _ => C a d i j k c) z
    (fun i => radianSkewAction b (z i)) / 3

private theorem realPartSub (F G E₀ : E → ℂ) (iF : Integrable F) (iG : Integrable G) (sub : F - G = E₀) :
    (∫ x, (F x).re) - (∫ x, (G x).re) = (∫ x, E₀ x).re := by
  have h₁ : (∫ x, (F x).re) = (∫ x, F x).re := integral_re iF
  have h₂ : (∫ x, (G x).re) = (∫ x, G x).re := integral_re iG
  have h₃ : (∫ x, (F - G) x) = (∫ x, F x) - ∫ x, G x := integral_sub iF iG
  rw [h₁, h₂, ← Complex.sub_re, ← sub, h₃]

/-- All three placements. One constant works for all centers, scales,
frequencies and fields. No low-frequency gap for the field is assumed. -/
theorem infraredRemoval {J : Type} [Fintype J]
    (R M D : ℝ) (hR : 0 < R) (hD : 0 ≤ D)
    (cut : SchwartzMap E ℂ) (hcut : ∀ ξ, ((cut ξ).re : ℂ) = cut ξ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (C : Index → Index → J → J → J → E → ℝ) (c : E),
        (∀ a d i j k, ‖C a d i j k c‖ ≤ M) →
        ∀ (b : E → ℝ), ContDiffOn ℝ ∞ b {ξ | ξ ≠ 0} →
        (∀ t : ℝ, 0 < t → ∀ ξ, b (t • ξ) = t * b ξ) →
        (∀ n : ℕ, n ≤ 6 → ∀ ξ ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ n b ξ‖ ≤ D) →
        ∀ (ℓ : ℝ), 0 < ℓ → ∀ z : J → SchwartzMap E ℂ,
          tsupport (fieldValueArray z) ⊆ ball c (R * ℓ) →
          Integrable (principalVariationDensity (fun a d i j k _ => (C a d i j k c : ℂ))
            z (fun i => radianSkewAction b (z i))) ∧
          |testAt C c (fixedInfraredSymbol cut 0 b) z - testAt C c b z| ≤
            B * A03.euclideanFieldValueL3 z * euclideanFieldGradientL3 z ^ 2 := by
  obtain ⟨K, hK, low⟩ := exists_frozen_fixed_infrared_difference_W13 cut 0 hcut (fun _ => by simp) D hD
  let N : ℝ≥0∞ := Fintype.card (Index × Index × J × J × J) * ENNReal.ofReal M * (3 * K)
  have fin : N < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top)
    (ENNReal.mul_lt_top (by norm_num) hK)
  refine ⟨N.toReal / 3, by positivity, ?_⟩
  intro C c size b hb hom jets ℓ hℓ z hz
  let β := fixedInfraredSymbol cut 0 b
  let Q (u : SchwartzMap E ℂ) := (-Complex.I) • (radianAction β u - radianAction b u)
  have hQ : SchwartzOrderZeroJetBound Q K 0 := by
    have unit : ‖(-Complex.I)‖ₑ = 1 := by rw [← ofReal_norm, norm_neg, Complex.norm_I, ENNReal.ofReal_one]
    simpa only [Q, β, unit, one_mul] using
      schwartz_order_zero_jet_bound_const_mul _ K 0 (low b hb hom jets) (-Complex.I)
  let v (i : J) := Q (z i)
  let u (i : J) := radianSkewAction b (z i)
  let w (i : J) := radianSkewAction β (z i)
  have jet (i : J) : BoundedCoordinateJet (w i) :=
    fixedInfraredTest_global_coordinateBounds cut hcut b hb hom (z i)
  have split : w = u + v := by
    funext i x
    change (-Complex.I) * radianAction β (z i) x =
      (-Complex.I) * radianAction b (z i) x +
      (-Complex.I) * (radianAction β (z i) x - radianAction b (z i) x)
    ring
  have dv (i : J) : Differentiable ℝ (v i) := (hQ (z i)).2.2.1
  have du (i : J) : Differentiable ℝ (u i) := by
    rw [show u = w - v by rw [split, add_sub_cancel_right], Pi.sub_apply]
    exact (jet i).1.sub (dv i)
  -- Only the coefficient is localized. No derivative of the auxiliary window enters.
  obtain ⟨χ, _, _, _, _, windows, _⟩ := exists_nested_localized_coefficient_difference R hR.le
  obtain ⟨hθ, hθc, one, _, _, _, bound, _⟩ := windows c ℓ hℓ
  let θ (x : E) := χ (ℓ⁻¹ • (x - c))
  let S (a d : Index) (i j k : J) :=
    compactRealCoefficient (fun x => θ x * C a d i j k c) (hθ.mul contDiff_const) hθc.mul_right
  let Cc (a d : Index) (i j k : J) (_ : E) := (C a d i j k c : ℂ)
  have localize (t : J → E → ℂ) :
      principalVariationDensity Cc z t =
        principalVariationDensity (fun a d i j k => S a d i j k) z t := by
    apply principalVariationDensity_congr_on_field_support _ _ z t _ hz
    intro a d i j k x hx
    have hx' : θ x = 1 :=
      one x (ball_subset_closedBall.trans (closedBall_subset_closedBall (by nlinarith)) hx)
    change (C a d i j k c : ℂ) = ((θ x * C a d i j k c : ℝ) : ℂ)
    rw [hx',one_mul]
  have supS (a d : Index) (i j k : J) :
      eLpNorm (S a d i j k : E → ℂ) ⊤ volume ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top (S a d i j k).continuous.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    refine Eventually.of_forall fun x => ?_
    change ‖((θ x * C a d i j k c : ℝ) : ℂ)‖ ≤ M
    rw [Complex.norm_real,norm_mul]
    exact (mul_le_mul_of_nonneg_right (bound x).1 (norm_nonneg _)).trans
      ((one_mul _).le.trans (size a d i j k))
  let F := principalVariationDensity Cc z w
  let G := principalVariationDensity Cc z u
  let E₀ := principalVariationDensity (fun a d i j k => S a d i j k) z v
  have iF : Integrable F := by
    dsimp only [F]
    rw [localize]
    exact principal_variation_density_integrable S z w jet
  have sub : F - G = E₀ := by
    dsimp only [F,G,E₀]
    rw [split, principalVariationDensity_add_smooth_test Cc z u v du dv, add_sub_cancel_left, localize v]
  let X := euclideanFieldGradientNorm z
  let Y := eLpNorm (fieldValueArray z) (ENNReal.ofReal 3) volume
  obtain ⟨valZ, derZ, _⟩ := separated_field_component_L3_bounds z
  obtain ⟨iE, leE⟩ := principalVariation_cutoff_error_integral_bound S z v (ENNReal.ofReal M)
    Y X (K * Y) (K * X) supS valZ (fun a i => derZ (a,i))
    (fun i => ⟨(hQ (z i)).1, (hQ (z i)).2.1.trans (mul_le_mul_of_nonneg_left (valZ i) (zero_le : 0 ≤ K))⟩)
    (fun a i => ⟨((hQ (z i)).2.2.2 a).1,
      (((hQ (z i)).2.2.2 a).2.trans_eq (by rw [zero_mul, add_zero])).trans
        (mul_le_mul_of_nonneg_left (derZ (a,i)) (zero_le : 0 ≤ K))⟩)
  have iG : Integrable G := by
    rw [show G = F - E₀ by rw [← sub, sub_sub_cancel]]
    exact iF.sub iE
  refine ⟨iG, ?_⟩
  have hx : X < ⊤ := euclideanFieldGradientNorm_lt_top z
  have hy : Y < ⊤ := lt_of_le_of_lt
    (euclidean_field_local_poincare_eLpNorm z c (R * ℓ) (mul_pos hR hℓ) hz)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx)
  have hn : N * Y * X^2 < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top fin hy) (ENNReal.pow_lt_top hx)
  have main : ‖∫ x, E₀ x‖ₑ ≤ N * Y * X^2 := leE.trans_eq (by dsimp only [N]; ring)
  have raw := ENNReal.toReal_mono hn.ne main
  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_pow] at raw
  have eq := realPartSub F G E₀ iF iG sub
  change |(∫ x, (F x).re) / 3 - (∫ x, (G x).re) / 3| ≤ N.toReal / 3 * Y.toReal * X.toReal^2
  rw [← sub_div,eq,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  exact (div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans raw)
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

open scoped FourierTransform

/-- Finite moments give smooth output even at a non-Schwartz low-frequency cusp. -/
theorem uncutSmooth (b : E → ℝ) (hb : ContDiffOn ℝ ∞ b {ξ | ξ ≠ 0})
    (hom : ∀ t : ℝ, 0 < t → ∀ ξ, b (t • ξ) = t * b ξ)
    (u : SchwartzMap E ℂ) : ContDiff ℝ ∞ (radianSkewAction b u) := by
  have ft : ContDiff ℝ ∞ (𝓕 (radianActionSpectrum b u)) :=
    Real.contDiff_fourier (N := ⊤) (fun n _ => radian_spectrum_norm_moment b hb hom u n)
  have eq : radianAction b u = (𝓕 (radianActionSpectrum b u)) ∘ (fun x : E => -x) :=
    (radianActionSpectrum_inverse b u).symm.trans (funext fun x => Real.fourierInv_eq_fourier_neg _ x)
  unfold radianSkewAction
  rw [eq]
  exact contDiff_const.mul (ft.comp contDiff_id.neg)

/-- Give the raw action an actual real Schwartz representative near the
field, and identify its value in the original symmetric trilinear form. -/
theorem realizeFrozen {J : Type} [Fintype J]
    (C : Index → Index → J → J → J → E → ℝ) (c : E) (M : ℝ)
    (size : ∀ a d i j k, ‖C a d i j k c‖ ≤ M)
    (T₀ : SymmetricTrilinearAction (RealEnergyField J))
    (diag : ∀ v, T₀.action v v v = realPrincipalCubicPolynomial (fun a d i j k _ => C a d i j k c) v.val)
    (b : E → ℝ) (hb : ContDiffOn ℝ ∞ b {ξ | ξ ≠ 0})
    (hom : ∀ t : ℝ, 0 < t → ∀ ξ, b (t • ξ) = t * b ξ) (odd : ∀ ξ, b (-ξ) = -b ξ)
    (r : ℝ) (hr : 0 < r) (z : RealEnergyField J)
    (hz : tsupport (fieldValueArray z.val) ⊆ ball c r) :
    ∃ w : RealEnergyField J,
      (∀ i x, x ∈ ball c r → w.val i x = radianSkewAction b (z.val i) x) ∧
      T₀.action z z w = testAt C c b z.val := by
  let θ : ContDiffBump c := ⟨r, r+1, hr, by linarith⟩
  let χ := compactRealCoefficient θ θ.contDiff θ.hasCompactSupport
  have one (x : E) (hx : x ∈ ball c r) : χ x = 1 := by
    change (θ x : ℂ) = 1
    rw [θ.one_of_mem_closedBall (ball_subset_closedBall hx), Complex.ofReal_one]
  have supp (i : J) : tsupport (z.val i : E → ℂ) ⊆ ball c r := by
    apply (closure_mono ?_).trans hz
    intro x hx
    change z.val i x ≠ 0 at hx
    change fieldValueArray z.val x ≠ 0
    exact fun h => hx (congrArg (fun v => v i) h)
  have inp (i : J) : energyProduct χ (z.val i) = z.val i := by
    ext x
    rw [energyProduct_apply]
    by_cases h : x ∈ ball c r
    · rw [one x h, one_mul]
    · have off : z.val i x = 0 := image_eq_zero_of_notMem_tsupport (fun hx => h (supp i hx))
      rw [off,mul_zero]
  let W (i : J) := sandwichedScalarTest χ (radianSkewAction b) (z.val i)
  have smooth (i : J) : ContDiff ℝ ∞ (W i) :=
    (χ.smooth _).mul (uncutSmooth b hb hom (energyProduct χ (z.val i)))
  have compact (i : J) : HasCompactSupport (W i) := by
    have hχ : HasCompactSupport (χ : E → ℂ) := θ.hasCompactSupport.comp_left Complex.ofReal_zero
    exact hχ.mul_right
  let Y (i : J) := (compact i).toSchwartzMap (smooth i)
  have real (i : J) (x : E) : conj (Y i x) = Y i x := by
    change conj (W i x) = W i x
    simp only [W,sandwichedScalarTest,inp,map_mul, radianSkewAction_preserves_real b odd _ (z.property i)]
    exact congrArg (fun v => v * radianSkewAction b (z.val i) x) (Complex.conj_ofReal (θ x))
  let w : RealEnergyField J := ⟨Y,real⟩
  refine ⟨w, ?_, ?_⟩
  · intro i x hx
    change W i x = _
    simp only [W,sandwichedScalarTest,inp,one x hx,one_mul]
  · rw [symmetricFrozenAction_test_of_diagonal C c M size T₀ diag z w]
    let A (a d : Index) (i j k : J) (_ : E) := (C a d i j k c : ℂ)
    let F (v : J → E → ℂ) := principalVariationDensity A z.val v
    have same : F W = F (fun i => radianSkewAction b (z.val i)) :=
      principal_variation_sandwiched_test A z.val (radianSkewAction b) χ _ isOpen_ball supp one
    change (∫ x, (F W x).re) / 3 = (∫ x, (F (fun i => radianSkewAction b (z.val i)) x).re) / 3
    rw [same]

end AnalysisFormalization.QuantitativeFreezing.InfraredBounds

end

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3800
set_option maxHeartbeats 2400000
namespace AnalysisFormalization.QuantitativeFreezing.ChartModel

open Set Filter Metric
open scoped ContDiff Topology
open AnalysisFormalization.A02.FrequencySplit (E symbol_sphere_jet_to_annulus)
open AnalysisFormalization.P01 (gaugeProjectionInfrared gaugeProjectionInfrared_contDiff
  gaugeProjectionInfrared_zero)

def HomogeneousMultiplierAux.jetValues (N : ℕ) (f : E → ℝ) (K : Set E) : Set ℝ :=
  ⋃ n ∈ Finset.range (N + 1), (fun x => ‖iteratedFDeriv ℝ n f x‖) '' K

open HomogeneousMultiplierAux

private theorem jetValues_compact (N : ℕ) {f : E → ℝ} {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    IsCompact (jetValues N f K) := by
  apply (Finset.range (N + 1)).isCompact_biUnion
  intro n _
  have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hc : ContinuousOn (iteratedFDeriv ℝ n f) U :=
    (hf.continuousOn_iteratedFDerivWithin hn hU.uniqueDiffOn).congr
      (fun x hx => (iteratedFDerivWithin_of_isOpen n hU hx).symm)
  exact hK.image_of_continuousOn (hc.norm.mono hKU)

private theorem jetValues_mem {N n : ℕ} (f : E → ℝ) {K : Set E} {x : E}
    (hn : n ≤ N) (hx : x ∈ K) :
    ‖iteratedFDeriv ℝ n f x‖ ∈ jetValues N f K :=
  mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), mem_image_of_mem _ hx⟩

/-- Supremum of the pure frequency derivatives of orders 0 through N on the unit sphere. -/
def sphereJetWeight (N : ℕ) (f : E → ℝ) : ℝ :=
  sSup (jetValues N f (sphere (0 : E) 1))

theorem le_sphereJetWeight {N : ℕ} {f : E → ℝ}
    (sm : ContDiffOn ℝ ∞ f {ξ | ξ ≠ 0}) (n : ℕ) (hn : n ≤ N)
    (ξ : E) (hξ : ξ ∈ sphere (0 : E) 1) :
    ‖iteratedFDeriv ℝ n f ξ‖ ≤ sphereJetWeight N f := by
  have hs : sphere (0 : E) 1 ⊆ {ξ | ξ ≠ 0} := by
    intro x hx h0
    simpa [h0] using mem_sphere_zero_iff_norm.mp hx
  have hc := jetValues_compact N (isCompact_sphere (0 : E) 1) isOpen_ne hs sm
  exact le_csSup hc.bddAbove (jetValues_mem f hn hξ)

theorem sphereJetWeight_le {N : ℕ} {f : E → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n, n ≤ N → ∀ ξ ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ n f ξ‖ ≤ b) :
    sphereJetWeight N f ≤ b := by
  apply Real.sSup_le _ hb
  intro y hy
  obtain ⟨n, hn, x, hx, rfl⟩ := mem_iUnion₂.mp hy
  exact h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) x hx

end AnalysisFormalization.QuantitativeFreezing.ChartModel

end
