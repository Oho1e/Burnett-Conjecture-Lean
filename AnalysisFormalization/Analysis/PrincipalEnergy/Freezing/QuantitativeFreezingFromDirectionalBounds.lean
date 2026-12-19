module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.QuantitativeFreezing
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.DirectionalFreezingJetBounds

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000

noncomputable section

namespace AnalysisFormalization.A03

open Filter Function MeasureTheory Metric Set AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview (fieldValueArray)
open AnalysisFormalization.A02.FrequencySplit.CMBilinearDual (schwartzBump schwartzBump_apply)
open scoped ContDiff ComplexConjugate ENNReal NNReal Topology

private theorem legacy_window_representation
    (ψ : ContDiffBump (0 : E)) (outer : SchwartzMap E ℂ)
    (amp : E → E → E → ℂ) (K : E → E → ℂ) (κ : ℕ → SchwartzMap E ℂ)
    (B : SchwartzMap E ℂ → SchwartzMap E ℂ)
    (hAmp : freezingWindowAmplitude ψ amp = amp) (hK : freezingWindowKernel ψ K = K)
    (representation : ∀ (u v : SchwartzMap E ℂ),
      Tendsto (fun n => weylLebesguePairing (radianTwoPointCutoffAction amp (κ n) u) v) atTop
        (𝓝 (weylLebesguePairing
          (sandwichedScalarTest outer (fun w => (B w : E → ℂ)) u - compactKernelAction K u) v))) :
    let χ := energyProduct (schwartzBump ψ) outer
    ∀ u v : SchwartzMap E ℂ,
      Tendsto (fun n => weylLebesguePairing (radianTwoPointCutoffAction amp (κ n) u) v) atTop
        (𝓝 (weylLebesguePairing
          (sandwichedScalarTest χ (fun w => (B w : E → ℂ)) u - compactKernelAction K u) v)) := by
  intro χ u v
  let uψ := energyProduct (schwartzBump ψ) u
  let Q := fun χ' => sandwichedScalarTest χ' (fun w => (B w : E → ℂ))
  have input : energyProduct outer uψ = energyProduct χ u := by
    ext x
    simp only [χ, uψ, energyProduct_apply, schwartzBump_apply]
    ring
  have cutoff (n : ℕ) : (fun x => (ψ x : ℂ) * radianTwoPointCutoffAction amp (κ n) uψ x) =
      radianTwoPointCutoffAction amp (κ n) u := by
    have h := radianTwoPointCutoffAction_freezingWindowAmplitude ψ amp (κ n) u
    rw [hAmp] at h
    exact h.symm
  have kernel (x : E) : (ψ x : ℂ) * compactKernelAction K uψ x = compactKernelAction K u x := by
    have h := congrFun (compactKernelAction_freezingWindowKernel ψ K u) x
    rw [hK] at h
    exact h.symm
  have target : (fun x => (ψ x : ℂ) * ((Q outer uψ - compactKernelAction K uψ) x)) =
      Q χ u - compactKernelAction K u := by
    funext x
    change (ψ x : ℂ) * (Q outer uψ x - compactKernelAction K uψ x) =
      Q χ u x - compactKernelAction K u x
    rw [mul_sub, kernel]
    simp only [Q, sandwichedScalarTest, input, χ, energyProduct_apply, schwartzBump_apply, mul_assoc]
  have limit := representation uψ (energyProduct (schwartzBump ψ) v)
  simp only [← weylLebesguePairing_freezingWindow, cutoff] at limit
  change Tendsto _ _ (𝓝 (weylLebesguePairing
    (fun x => (ψ x : ℂ) * ((Q outer uψ - compactKernelAction K uψ) x)) v)) at limit
  rw [target] at limit
  exact limit

private theorem legacy_sandwiched_output_zero
    (amp : E → E → E → ℂ) (Rb Ry : ℝ) (hAmp : CompactRadianTwoPointOrderOne amp Rb Ry)
    (K : E → E → ℂ) (RK : ℝ) (hK : ContDiff ℝ 1 (uncurry K))
    (hKSupport : ∀ x y, x ∉ closedBall (0 : E) RK ∨ y ∉ closedBall (0 : E) RK → K x y = 0)
    (κ : ℕ → SchwartzMap E ℂ) (hκBound : ∀ n ξ, ‖κ n ξ‖ ≤ 1)
    (hκLimit : ∀ ξ, Tendsto (fun n => κ n ξ) atTop (𝓝 1))
    (B : SchwartzMap E ℂ → SchwartzMap E ℂ) (outer : SchwartzMap E ℂ)
    (representation : ∀ (u v : SchwartzMap E ℂ),
      Tendsto (fun n => weylLebesguePairing (radianTwoPointCutoffAction amp (κ n) u) v) atTop
        (𝓝 (weylLebesguePairing
          (sandwichedScalarTest outer (fun w => (B w : E → ℂ)) u - compactKernelAction K u) v)))
    (u : SchwartzMap E ℂ) (x : E) (hx : x ∉ closedBall (0 : E) Rb) (hxK : x ∉ closedBall (0 : E) RK) :
    sandwichedScalarTest outer (fun w => (B w : E → ℂ)) u x = 0 := by
  have hContinuous (v : SchwartzMap E ℂ) :
      Continuous (sandwichedScalarTest outer (fun w => (B w : E → ℂ)) v) :=
    (energyProduct outer (B (energyProduct outer v))).continuous
  have action := compact_radian_amplitude_test_eq_of_pairing_limit amp Rb Ry hAmp K RK hK hKSupport
    κ hκBound hκLimit _ hContinuous representation
  have zeroSymbol (ξ : E) : compactRadianReducedAmplitudeSymbol amp Rb Ry hAmp x ξ = 0 :=
    compact_radian_two_point_amplitude_reduced_support amp Rb Ry hAmp x ξ hx
  rw [congrFun (congrFun action u) x]
  simp [compactRadianAmplitudeTestAction, radianLeftQuantization, compactKernelAction, zeroSymbol,
    fun y => hKSupport x y (Or.inl hxK)]

theorem exists_symmetric_action_freezing_of_local_classical_amplitude_of_quantitative
    {J : Type} [Fintype J] (C : Index → Index → J → J → J → E → ℝ)
    (hSmooth : ∀ a d i j k, ContDiff ℝ ∞ (C a d i j k))
    (hCompact : ∀ a d i j k, HasCompactSupport (C a d i j k))
    (hSymm : ∀ a d i j k, C a d i j k = C d a i k j)
    (C₀ : J × J × J → SchwartzMap E ℂ) (C₁ : Index × J × J × J → SchwartzMap E ℂ)
    (T : SymmetricTrilinearAction (RealEnergyField J)) (T₀ : E → SymmetricTrilinearAction (RealEnergyField J))
    (hDiag : ∀ v, T.action v v v = realPrincipalCubicPolynomial C v.val + lowerCubicPolynomial C₀ C₁ v.val)
    (hFrozenDiag : ∀ c v, (T₀ c).action v v v = realPrincipalCubicPolynomial (fun a d i j k _ => C a d i j k c) v.val)
    (R L M ℓ₀ : ℝ) (hR : 0 < R) (hL : 0 ≤ L) (hℓ₀ : ℓ₀ ≤ 1)
    (hGrad : ∀ a d i j k x, ‖fderiv ℝ (C a d i j k) x‖ ≤ L)
    (hValue : ∀ a d i j k x, ‖C a d i j k x‖ ≤ M)
    (P Rb Ry H : ℝ) (hP : 0 < P) (hRP : Rb < P) (hH : 1 ≤ H)
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρSupport : tsupport ρ ⊆ ball (0 : E) P)
    (hρOne : ∀ x ∈ closedBall (0 : E) Rb, ρ x = 1)
    (A : E → E → E → ℂ) (hA : CompactRadianTwoPointOrderOne A Rb Ry)
    (directions : RadianOrdinaryDirectionalAmplitudeBounds A)
    (a : E → E → ℝ)
    (haSmooth : ContDiffOn ℝ ∞ (fun p : E × E => (a p.1 p.2 : ℂ)) radianPuncturedSymbolDomain)
    (haSupport : ∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0)
    (hOdd : ∀ x ξ, a x (-ξ) = -a x ξ)
    (hHom : ∀ t : ℝ, 0 < t → ∀ x ξ, a x (t • ξ) = t * a x ξ)
    (tail : RadianOrderZeroSymbolTail H (fun x ξ => A x x ξ - (a x ξ : ℂ)))
    (cut : SchwartzMap E ℂ) (hCut : ∀ ξ, ((cut ξ).re : ℂ) = cut ξ)
    (hEven : ∀ ξ, fixedRadianProfile cut (-ξ) = fixedRadianProfile cut ξ)
    (hLow : ∀ᶠ ξ in 𝓝 (0 : E), fixedRadianProfile cut ξ = 1)
    (hHigh : ∀ ξ, 1 < ‖ξ‖ → fixedRadianProfile cut ξ = 0)
    (K : E → E → ℂ) (RK : ℝ) (hK : ContDiff ℝ 1 (uncurry K))
    (hKSupport : ∀ x y, x ∉ closedBall (0 : E) RK ∨ y ∉ closedBall (0 : E) RK → K x y = 0)
    (κ : ℕ → SchwartzMap E ℂ) (hκBound : ∀ n ξ, ‖κ n ξ‖ ≤ 1)
    (hκLimit : ∀ ξ, Tendsto (fun n => κ n ξ) atTop (𝓝 1))
    (B : SchwartzMap E ℂ → SchwartzMap E ℂ) (outer : SchwartzMap E ℂ)
    (representation : ∀ (u v : SchwartzMap E ℂ),
      Tendsto (fun n => weylLebesguePairing (radianTwoPointCutoffAction A (κ n) u) v) atTop
        (𝓝 (weylLebesguePairing
          (sandwichedScalarTest outer (fun w => (B w : E → ℂ)) u - compactKernelAction K u) v)))
    (U : Set E) (hU : IsOpen U) (hOuter : ∀ x ∈ U, outer x = 1)
    (hReal : ∀ u : SchwartzMap E ℂ, (∀ x, conj (u x) = u x) →
      ∀ x, conj ((-Complex.I) * B u x) = (-Complex.I) * B u x) :
    ∃ (B₀ : E → SchwartzMap E ℂ → SchwartzMap E ℂ)
      (hB₀ : ∀ c u, (B₀ c u : E → ℂ) = radianAction (fixedInfraredSymbol cut 0 (a c)) u),
      let hFrozenReal : ∀ c (u : SchwartzMap E ℂ), (∀ x, conj (u x) = u x) →
        ∀ x, conj ((-Complex.I) * B₀ c u x) = (-Complex.I) * B₀ c u x := fun c u hu x => by
          rw [congrFun (hB₀ c u) x]
          exact radianSkewAction_fixedInfrared_preserves_real cut hEven (a c) (hOdd c) u hu x
      ∃ A : ℝ, 0 ≤ A ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ → ∃ D : ℝ, 0 ≤ D ∧
        ∀ (c : E) (z : RealEnergyField J), ball c (R * ℓ) ⊆ U → tsupport (fieldValueArray z.val) ⊆ ball c (R * ℓ) →
          |T.action z z (realSkewCubicTest B hReal z) -
            (T₀ c).action z z (realSkewCubicTest (B₀ c) (hFrozenReal c) z)| ≤
            A * ℓ * euclideanFieldGradientL3 z.val ^ 3 +
            D * euclideanFieldValueL3 z.val * euclideanFieldGradientL3 z.val ^ 2 := by
  classical
  let coefficientSupport : Set E := ⋃ p : Index × Index × J × J × J,
    tsupport (C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  have hCoefficientSupport : IsCompact coefficientSupport :=
    isCompact_iUnion (fun p => (hCompact p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).isCompact)
  obtain ⟨Rc, hRc⟩ := hCoefficientSupport.isBounded.subset_closedBall (0 : E)
  let W := max P (max Rb (max Ry (max RK Rc)))
  have hW : 0 ≤ W := hP.le.trans (le_max_left _ _)
  have hbW : Rb ≤ W := hRP.le.trans (le_max_left _ _)
  have hyW : Ry ≤ W := (le_max_left _ _).trans ((le_max_right Rb _).trans (le_max_right _ _))
  have hkW : RK ≤ W := (le_max_left _ _).trans ((le_max_right Ry _).trans
    ((le_max_right Rb _).trans (le_max_right _ _)))
  have hcW : Rc ≤ W := (le_max_right RK _).trans ((le_max_right Ry _).trans
    ((le_max_right Rb _).trans (le_max_right _ _)))
  let ψ : ContDiffBump (0 : E) := ⟨W+3*R, W+4*R, by linarith, by linarith⟩
  have covers (s : ℝ) (hs : s ≤ W) : closedBall (0 : E) s ⊆ closedBall (0 : E) ψ.rIn :=
    closedBall_subset_closedBall (by change s ≤ W+3*R; linarith)
  have ampWindow : freezingWindowAmplitude ψ A = A := by
    funext x y ξ
    by_cases hx : x ∈ closedBall (0 : E) Rb
    · by_cases hy : y ∈ closedBall (0 : E) Ry
      · simp [freezingWindowAmplitude, ψ.one_of_mem_closedBall (covers Rb hbW hx),
          ψ.one_of_mem_closedBall (covers Ry hyW hy)]
      · simp [freezingWindowAmplitude, hA.inputSupport x y ξ hy]
    · simp [freezingWindowAmplitude, hA.outputSupport x y ξ hx]
  have kernelWindow : freezingWindowKernel ψ K = K := by
    funext x y
    by_cases hx : x ∈ closedBall (0 : E) RK
    · by_cases hy : y ∈ closedBall (0 : E) RK
      · simp [freezingWindowKernel, ψ.one_of_mem_closedBall (covers RK hkW hx),
          ψ.one_of_mem_closedBall (covers RK hkW hy)]
      · simp [freezingWindowKernel, hKSupport x y (Or.inr hy)]
    · simp [freezingWindowKernel, hKSupport x y (Or.inl hx)]
  let χ := energyProduct (schwartzBump ψ) outer
  have hχ : HasCompactSupport (χ : E → ℂ) := by
    simp only [χ, show (energyProduct (schwartzBump ψ) outer : E → ℂ) =
      (fun x => (ψ x : ℂ) * outer x) from funext (fun _ => rfl)]
    exact (ψ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  let V := U ∩ ball (0 : E) ψ.rIn
  have hV : IsOpen V := hU.inter isOpen_ball
  have hχOne (x : E) (hx : x ∈ V) : χ x = 1 := by
    simp [χ, energyProduct_apply, schwartzBump_apply, hOuter x hx.1,
      ψ.one_of_mem_closedBall (ball_subset_closedBall hx.2)]
  have windowRep := legacy_window_representation ψ outer A K κ B ampWindow kernelWindow representation
  have hAmpW : CompactRadianTwoPointOrderOne A W W :=
    ⟨hA.jointSmooth, fun x y ξ hx => hA.outputSupport x y ξ (fun hh => hx (closedBall_subset_closedBall hbW hh)),
      fun x y ξ hy => hA.inputSupport x y ξ (fun hh => hy (closedBall_subset_closedBall hyW hh)),
      hA.orderOneInputDeriv⟩
  have hKW (x y : E) (h : x ∉ closedBall (0 : E) W ∨ y ∉ closedBall (0 : E) W) : K x y = 0 :=
    hKSupport x y (h.imp (fun hx hxK => hx (closedBall_subset_closedBall hkW hxK))
      (fun hy hyK => hy (closedBall_subset_closedBall hkW hyK)))
  obtain ⟨Ma, hMa, principalBudget⟩ :=
    exists_smooth_principal_symbol_jet_budget a Rb (principal_real_smooth a haSmooth) haSupport
  obtain ⟨N, atMain⟩ := exists_quantitative_freezing (J := J) R hR χ hχ V hV hχOne Rb cut
    hCut hEven hLow hHigh
  obtain ⟨lead, hLead, atScale⟩ := atMain L M Ma hL hMa
  obtain ⟨coordinateEstimates, amplitudeBudgets⟩ := amplitude_partials_of_directional_bounds A Rb Ry hA directions
  obtain ⟨Mamp, amplitudeBudget⟩ := amplitudeBudgets N
  have amplitudeInput : FreezingAmplitudeInput A := by
    -- The plateau of the given cutoff is a compact output window.
    have plateau : IsCompact (ρ ⁻¹' ({1} : Set ℝ)) := by
      refine (isCompact_closedBall (0 : E) P).of_isClosed_subset
        (isClosed_singleton.preimage hρ.continuous) ?_
      intro x hx
      have hxOne : ρ x = 1 := hx
      exact ball_subset_closedBall (hρSupport (subset_tsupport ρ (show ρ x ≠ 0 from hxOne.symm ▸ one_ne_zero)))
    refine ⟨hA.jointSmooth, ⟨(ρ ⁻¹' ({1} : Set ℝ)) ×ˢ closedBall (0 : E) Ry,
      plateau.prod (isCompact_closedBall _ _), ?_⟩, coordinateEstimates⟩
    intro x y ξ hxy
    by_cases hx : x ∈ closedBall (0 : E) Rb
    · exact hA.inputSupport x y ξ (fun hy => hxy ⟨hρOne x hx,hy⟩)
    · exact hA.outputSupport x y ξ hx
  have kernelInput : FreezingKernelInput K := by
    refine ⟨hK, ?_⟩
    let support := closedBall (0 : E) RK ×ˢ closedBall (0 : E) RK
    have hSupport : IsCompact support := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    refine hSupport.of_isClosed_subset isClosed_closure (closure_minimal ?_ hSupport.isClosed)
    intro p hp
    by_contra hn
    exact hp (hKSupport p.1 p.2 (not_and_or.mp hn))
  obtain ⟨coordinateTail, Mtail, coordinateTailBudget⟩ := tail_coordinates_of_directional_bounds tail N
  obtain ⟨_, _, _, Mreg, MK, Mlower, _, _, _, regBudget, kernelBudget, lowerBudget⟩ :=
    exists_fixed_window_freezing_budgets N W Rb H cut hLow A hAmpW directions a haSmooth tail K hK hKW C₀ C₁
  have estimates (scale : ℝ) (hScale : 0 < scale) (hScaleLe : scale ≤ 1) :=
    (atScale 1 scale le_rfl hScale hScaleLe H Mamp Mtail Mreg MK Mlower).imp fun _ data =>
      And.intro data.1 (data.2 C hSmooth hCompact hSymm hGrad hValue a haSmooth haSupport hOdd hHom
        principalBudget A amplitudeInput amplitudeBudget hH coordinateTail coordinateTailBudget regBudget
        K kernelInput kernelBudget κ hκBound hκLimit B windowRep hReal C₀ C₁ lowerBudget T T₀ hDiag hFrozenDiag)
  obtain ⟨_, _, B₀, hB₀, _⟩ := estimates 1 zero_lt_one le_rfl
  refine ⟨B₀, hB₀, lead, hLead, ?_⟩
  intro ℓ hℓ hℓle
  have hScaleLe := hℓle.trans hℓ₀
  obtain ⟨D, hD, B₁, hB₁, estimate⟩ := estimates ℓ hℓ hScaleLe
  have frozenEqual : B₁ = B₀ := by
    funext c u
    ext x
    exact congrFun ((hB₁ c u).trans (hB₀ c u).symm) x
  subst B₁
  refine ⟨D, hD, ?_⟩
  intro c z hPatch hz
  have hSmall : R * ℓ ≤ R := by simpa using mul_le_mul_of_nonneg_left hScaleLe hR.le
  by_cases hcenter : ‖c‖ ≤ W+2*R
  · apply estimate c z _ hz
    intro x hx
    refine ⟨hPatch hx, ?_⟩
    have hDist := dist_triangle x c (0 : E)
    rw [dist_zero_right, dist_zero_right] at hDist
    change dist x c < R * ℓ at hx
    change dist x 0 < W+3*R
    rw [dist_zero_right]
    linarith
  · have far (x : E) (hx : x ∈ ball c (R*ℓ)) : W < ‖x‖ := by
      have hDist := dist_triangle c x (0 : E)
      rw [dist_zero_right, dist_zero_right, dist_comm c x] at hDist
      change dist x c < R * ℓ at hx
      exact lt_of_not_ge (fun h => hcenter (by linarith))
    have outside (s : ℝ) (hs : s ≤ W) {x : E} (hx : W < ‖x‖) : x ∉ closedBall (0 : E) s := by
      simpa only [mem_closedBall, dist_zero_right, not_le] using hs.trans_lt hx
    have hSupp (i : J) : tsupport (z.val i : E → ℂ) ⊆ ball c (R*ℓ) := by
      refine (closure_mono ?_).trans hz
      intro x hx hn
      exact hx (congrArg (fun v => v i) hn)
    have fieldZeroTest (i : J) : EqOn (fun x => (realSkewCubicTest B hReal z).val i x)
        (fun x => (0 : RealEnergyField J).val i x) (ball c (R*ℓ)) := by
      intro x hx
      let u := z.val i
      have input : energyProduct outer u = u := by
        ext y
        rw [energyProduct_apply]
        by_cases hy : y ∈ U
        · rw [hOuter y hy, one_mul]
        · have hZero : u y = 0 := image_eq_zero_of_notMem_tsupport (fun hh => hy (hPatch (hSupp i hh)))
          rw [hZero, mul_zero]
      have output := legacy_sandwiched_output_zero A Rb Ry hA K RK hK hKSupport κ hκBound hκLimit
        B outer representation u x (outside Rb hbW (far x hx)) (outside RK hkW (far x hx))
      have zero : B u x = 0 := by simpa only [sandwichedScalarTest, input, hOuter x (hPatch hx), one_mul] using output
      change ((-Complex.I) • B u) x = 0
      simp [zero]
    have actualZero : T.action z z (realSkewCubicTest B hReal z) = 0 := by
      have meas (a d i j k) : Measurable (C a d i j k) := (hSmooth a d i j k).continuous.measurable
      rw [symmetricAction_test_of_diagonal C meas M hValue C₀ C₁ T hDiag z,
        realCompleteCubicTest_eq_of_local_test_agreement C C₀ C₁ z.val _ _ isOpen_ball hSupp fieldZeroTest,
        ← symmetricAction_test_of_diagonal C meas M hValue C₀ C₁ T hDiag z, map_zero]
    have centerOutside : c ∉ closedBall (0 : E) Rc :=
      outside Rc hcW (by linarith [lt_of_not_ge hcenter])
    have coefficientZero (a d i j k) : C a d i j k c = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hh
      apply centerOutside
      exact hRc (mem_iUnion.mpr ⟨(a,d,i,j,k),hh⟩)
    have diagonalZero (v : RealEnergyField J) : (T₀ c).action v v v = 0 := by
      simp [hFrozenDiag, realPrincipalCubicPolynomial, principalCubicMixedDensity, coefficientZero]
    have frozenZero (w : RealEnergyField J) : (T₀ c).action z z w = 0 := by
      have polarization := (T₀ c).diagonal_difference z w
      simp only [diagonalZero, sub_zero, mul_zero] at polarization
      linarith
    rw [actualZero, frozenZero, sub_zero, abs_zero]
    have hGradNorm : 0 ≤ euclideanFieldGradientL3 z.val := ENNReal.toReal_nonneg
    have hValueNorm : 0 ≤ euclideanFieldValueL3 z.val := ENNReal.toReal_nonneg
    positivity

end AnalysisFormalization.A03
