module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.SelfAdjointDomain

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace AnalysisFormalization.QuantitativeFreezing.OperatorDomain
open AnalysisFormalization.QuantitativeFreezing.AmplitudeReduction
open AnalysisFormalization.QuantitativeFreezing.TestSymbols AnalysisFormalization.QuantitativeFreezing.PrincipalBounds
open AnalysisFormalization.QuantitativeFreezing.ChartModel AnalysisFormalization.QuantitativeFreezing.Localization
open AnalysisFormalization.QuantitativeFreezing.InfraredBounds
open AnalysisFormalization.A02.FrequencySplit.CMBilinearDual (schwartzBump schwartzBump_apply)
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview
open AnalysisFormalization.A03 AnalysisFormalization.V03 AnalysisFormalization.V03.Palatini
open AnalysisFormalization.V03.Palatini.InfraredCubicEstimates
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology BigOperators AnalysisFormalization.A03

variable {Ω : Set E} {b B : ChartOp} {a : E → E → ℝ}

/-- Equality on the ball is a property of the class, once the two
continuous representatives to be compared have been constructed. -/
theorem sameAction {J : Type} [Fintype J] {r : ℝ} {c : E} (sub : ball c r ⊆ Ω)
    (sym : SymmetricTest Ω B)
    (eq : ∀ u : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) → tsupport (u : E → ℂ) ⊆ Ω →
      b u =ᵐ[volume.restrict Ω] B u)
    (z : RealEnergyField J) (supp : tsupport (fieldValueArray z.val) ⊆ ball c r)
    (v : RealEnergyField J) :
    (∀ i, ∀ᵐ x ∂volume.restrict (ball c r), v.val i x = (-Complex.I) * b (z.val i) x) ↔
    (∀ i x, x ∈ ball c r → v.val i x = (-Complex.I) * B (z.val i) x) := by
  have cp (i : J) : HasCompactSupport (z.val i : E → ℂ) :=
    (isCompact_closedBall c r).of_isClosed_subset (isClosed_tsupport _)
      ((slotSupport supp i).trans ball_subset_closedBall)
  have agree (i : J) : b (z.val i) =ᵐ[volume.restrict (ball c r)] B (z.val i) :=
    ae_restrict_of_ae_restrict_of_subset sub (eq _ (cp i) ((slotSupport supp i).trans sub))
  constructor
  · intro h i
    have ae : (v.val i : E → ℂ) =ᵐ[volume.restrict (ball c r)]
        (fun x => (-Complex.I) * B (z.val i) x) := by
      filter_upwards [h i,agree i] with x hx ax
      exact hx.trans (congrArg ((-Complex.I) * ·) ax)
    have co := (sym.continuous _ (cp i) ((slotSupport supp i).trans sub)).mono sub
    exact fun x hx => Measure.eqOn_open_of_ae_eq ae isOpen_ball
      (v.val i).continuous.continuousOn (continuousOn_const.mul co) hx
  · intro h i
    filter_upwards [agree i,ae_restrict_mem (show MeasurableSet (ball c r) from isOpen_ball.measurableSet)] with x ax hx
    exact (h i x hx).trans (congrArg ((-Complex.I) * ·) ax.symm)

/-- Construct the precise input representation on every real test window. -/
theorem operatorInputs (op : IsOpen Ω) {T : ChartOperator Ω} (h : IsSelfAdjoint T)
    (g : TestGraph Ω T b) (s : LocalOrderAE Ω a b) (re : PreservesRealAE Ω b)
    (sa : ContDiffOn ℝ ∞ (uncurry a) (Ω ×ˢ {ξ : E | ξ ≠ 0}))
    (η : E → ℝ) (χ : SchwartzMap E ℂ) (eq : ∀ x, χ x = (η x : ℂ))
    (cp : HasCompactSupport (χ : E → ℂ)) (sub : tsupport (χ : E → ℂ) ⊆ Ω) :
    ∃ B : ChartOp, (∀ u : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) →
      tsupport (u : E → ℂ) ⊆ Ω → b u =ᵐ[volume.restrict Ω] B u) ∧
    ∃ (H : ℝ) (F : E → E → E → ℂ) (K : E → E → ℂ)
      (Q : SchwartzMap E ℂ → SchwartzMap E ℂ) (κ : ℕ → SchwartzMap E ℂ),
    1 ≤ H ∧ FreezingAmplitudeInput F ∧
    (∀ N, ∃ M : ℝ≥0, AmplitudePartialBudget F N M) ∧
    HighFrequencyTailCoordinateEstimates H (fun x ξ => F x x ξ - (cutPrincipal η a x ξ : ℂ)) ∧
    (∀ N, ∃ M : ℝ≥0, FiniteHighFrequencyTailCoordinateBudget H
      (fun x ξ => F x x ξ - (cutPrincipal η a x ξ : ℂ)) N M) ∧
    K = (fun _ _ => 0) ∧ FreezingKernelInput K ∧ CompactKernelC1Budget K 0 ∧
    RealAction Q ∧
    (∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ tsupport (χ : E → ℂ) →
      ∀ x ∈ tsupport (χ : E → ℂ), Q u x = B u x) ∧
    (∀ n ξ, ‖κ n ξ‖ ≤ 1) ∧ (∀ ξ, Tendsto (fun n => κ n ξ) atTop (𝓝 1)) ∧
    ∀ u v : SchwartzMap E ℂ,
      Tendsto (fun n => weylLebesguePairing (radianTwoPointCutoffAction F (κ n) u) v)
        atTop (𝓝 (weylLebesguePairing
          (sandwichedScalarTest χ (fun w => (Q w : E → ℂ)) u - compactKernelAction K u) v)) := by
  obtain ⟨B,sym,model,real,eqb⟩ := testsOfOperator op sa h g s re
  refine ⟨B,eqb,?_⟩
  exact freezingInputs op sym model real sa η χ eq cp sub

/-- Fixed regularization with the same leading constant for all
localized operators with the prescribed principal symbol. -/
theorem operatorFixed {J : Type} [Fintype J]
    (R L M : ℝ) (hR : 0 < R) (hL : 0 ≤ L)
    (cut : SchwartzMap E ℂ) (hCut : ∀ ξ, ((cut ξ).re : ℂ) = cut ξ)
    (hEven : ∀ ξ, fixedRadianProfile cut (-ξ) = fixedRadianProfile cut ξ)
    (hLow : ∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1)
    (hHigh : ∀ ξ, 1 < ‖ξ‖ → fixedRadianProfile cut ξ = 0)
    (Ω : Set E) (op : IsOpen Ω) (S : Set E) (cp : IsCompact S) (inc : S ⊆ Ω) :
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ℓ₀ ≤ 1 ∧
    ∀ (a : E → E → ℝ),
    ContDiffOn ℝ ∞ (uncurry a) (Ω ×ˢ {ξ : E | ξ ≠ 0}) →
    (∀ x ∈ Ω, ∀ ξ, a x (-ξ) = -a x ξ) →
    (∀ t : ℝ, 0 < t → ∀ x ∈ Ω, ∀ ξ, a x (t • ξ) = t * a x ξ) →
    ∃ A : ℝ, 0 ≤ A ∧
    ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ →
      ∀ (P : ChartOperator Ω) (b : ChartOp), IsSelfAdjoint P → TestGraph Ω P b →
      LocalOrderAE Ω a b → PreservesRealAE Ω b →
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
        ∀ c ∈ S, ∀ z : RealEnergyField J,
          tsupport (fieldValueArray z.val) ⊆ ball c (R * ℓ) →
          let agrees (v w : RealEnergyField J) :=
            (∀ i, ∀ᵐ x ∂volume.restrict (ball c (R * ℓ)), v.val i x = (-Complex.I) * b (z.val i) x) ∧
            (∀ i x, x ∈ ball c (R * ℓ) → w.val i x = radianSkewAction (fixedInfraredSymbol cut 0 (a c)) (z.val i) x)
          (∃ v w, agrees v w) ∧
          ∀ v w, agrees v w →
            |T.action z z v - (T₀ c).action z z w| ≤
              A * ℓ * euclideanFieldGradientL3 z.val ^ 3 +
              D * A03.euclideanFieldValueL3 z.val * euclideanFieldGradientL3 z.val ^ 2 := by
  obtain ⟨δ,pos,le,main⟩ := probeFixed (J:=J) R L M hR hL cut hCut hEven hLow hHigh Ω op S cp inc
  obtain ⟨p⟩ := hasPlateau op cp inc hR
  refine ⟨min δ p.limit,lt_min pos p.pos,(min_le_left _ _).trans le,?_⟩
  intro a sa odd hom
  obtain ⟨A,hA,est⟩ := main a sa odd hom
  refine ⟨A,hA,?_⟩
  intro ℓ hl small P b self graph symbols re
  obtain ⟨B,sym,model,real,eq⟩ := testsOfOperator op sa self graph symbols re
  intro C₀ C₁
  obtain ⟨D,d,all⟩ := est ℓ hl (small.trans (min_le_left _ _)) B sym model real C₀ C₁
  refine ⟨D,d,?_⟩
  intro C sc cc sy gr va T T₀ diag frozen c hc z supp
  have sub : ball c (R * ℓ) ⊆ Ω := by
    intro x hx
    apply p.inside
    apply subset_tsupport
    change p.χ x ≠ 0
    rw [p.eq,p.one c hc ℓ (small.trans (min_le_right _ _)) x hx,Complex.ofReal_one]
    exact one_ne_zero
  have same := sameAction sub sym eq z supp
  simp only [same]
  exact all C sc cc sy gr va T T₀ diag frozen c hc z supp

/-- Direct homogeneous multiplier, with the window fixed before any
coefficients, principal symbol, full symbols, scale or field. -/
theorem operatorFreezing {J : Type} [Fintype J] (R : ℝ) (hR : 0 < R) :
    ∀ (Ω : Set E), IsOpen Ω → ∀ S : Set E, IsCompact S → S ⊆ Ω →
    ∃ (k ℓ₀ : ℝ) (W : Set E), 0 ≤ k ∧ 0 < ℓ₀ ∧ ℓ₀ ≤ 1 ∧
      IsCompact W ∧ W ⊆ Ω ∧ (∀ c ∈ S, ball c (R * ℓ₀) ⊆ W) ∧
      ∀ (a : E → E → ℝ),
      ContDiffOn ℝ ∞ (uncurry a) (Ω ×ˢ {ξ : E | ξ ≠ 0}) →
      (∀ x ∈ Ω, ∀ ξ, a x (-ξ) = -a x ξ) →
      (∀ t : ℝ, 0 < t → ∀ x ∈ Ω, ∀ ξ, a x (t • ξ) = t * a x ξ) →
      let Ms := rawSize a W
      let Mf := centerSup a S
      0 ≤ Ms ∧ 0 ≤ Mf ∧
      ∀ (C : Index → Index → J → J → J → E → ℝ)
        (_hSmooth : ∀ a d i j k, ContDiff ℝ ∞ (C a d i j k))
        (_hCompact : ∀ a d i j k, HasCompactSupport (C a d i j k))
        (_hSymm : ∀ a d i j k, C a d i j k = C d a i k j),
      ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ →
      ∀ (P : ChartOperator Ω) (b : ChartOp), IsSelfAdjoint P → TestGraph Ω P b →
      LocalOrderAE Ω a b → PreservesRealAE Ω b →
      ∀ (C₀ : J × J × J → SchwartzMap E ℂ) (C₁ : Index × J × J × J → SchwartzMap E ℂ),
      ∃ D : ℝ, 0 ≤ D ∧
      ∀ (T : SymmetricTrilinearAction (RealEnergyField J)) (T₀ : E → SymmetricTrilinearAction (RealEnergyField J))
        (_hDiag : ∀ v, T.action v v v = realPrincipalCubicPolynomial C v.val + lowerCubicPolynomial C₀ C₁ v.val)
        (_hFrozenDiag : ∀ c v, (T₀ c).action v v v =
          realPrincipalCubicPolynomial (fun a d i j k _ => C a d i j k c) v.val),
        ∀ c ∈ S, ∀ z : RealEnergyField J,
          tsupport (fieldValueArray z.val) ⊆ ball c (R * ℓ) →
          let agrees (v w : RealEnergyField J) :=
            (∀ i, ∀ᵐ x ∂volume.restrict (ball c (R * ℓ)), v.val i x = (-Complex.I) * b (z.val i) x) ∧
            (∀ i x, x ∈ ball c (R * ℓ) → w.val i x = radianSkewAction (a c) (z.val i) x)
          (∃ v w, agrees v w) ∧
          ∀ v w, agrees v w →
            |T.action z z v - (T₀ c).action z z w| ≤
              (k * (coeffSize C * Ms + gradSize C * Mf)) * ℓ * euclideanFieldGradientL3 z.val ^ 3 +
              D * A03.euclideanFieldValueL3 z.val * euclideanFieldGradientL3 z.val ^ 2 := by
  intro Ω op S comp sub
  obtain ⟨k,δ,W,hk,hd,small,cW,wΩ,inside,main⟩ := probeFreezing (J:=J) R hR Ω op S comp sub
  refine ⟨k,δ,W,hk,hd,small,cW,wΩ,inside,?_⟩
  intro a sm odd hom Ms Mf
  obtain ⟨hs,hf,freeze⟩ := main a sm odd hom
  refine ⟨hs,hf,?_⟩
  intro C sc cc sy ℓ pos le P b self graph symbols re
  obtain ⟨B,sym,model,real,eq⟩ := testsOfOperator op sm self graph symbols re
  intro C₀ C₁
  obtain ⟨D,d,all⟩ := freeze C sc cc sy ℓ pos le B sym model real C₀ C₁
  refine ⟨D,d,?_⟩
  intro T T₀ diag frozen c hc z supp
  have region : ball c (R * ℓ) ⊆ Ω :=
    (ball_subset_ball (mul_le_mul_of_nonneg_left le hR.le)).trans ((inside c hc).trans wΩ)
  have same := sameAction region sym eq z supp
  simp only [same]
  exact all T T₀ diag frozen c hc z supp

end AnalysisFormalization.QuantitativeFreezing.OperatorDomain

end
