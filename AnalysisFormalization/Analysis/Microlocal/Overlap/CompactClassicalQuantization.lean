module

public import AnalysisFormalization.Analysis.Microlocal.Overlap.ActualClassicalFullSymbol

@[expose] public section

/-! Bounded L² quantization for compact-base classical full symbols. -/

set_option autoImplicit false
set_option maxRecDepth 3200
set_option maxHeartbeats 2400000

noncomputable section

namespace AnalysisFormalization.Microlocal.Overlap

open Filter Function MeasureTheory Set AnalysisFormalization.Fourier
open AnalysisFormalization.Analysis.FirstOrderDyadic (firstOrderAction)
open AnalysisFormalization.Microlocal.AngularCommutator (DegreeZero)
open AnalysisFormalization.Microlocal.AngularDyadicKernel (E radialCore radialCore_eq_zero radialCore_nonneg radialCore_le_one)
open AnalysisFormalization.Microlocal.BesselLocalization (physicalCoefficient coeffMul coeffMul_toLp)
open AnalysisFormalization.Microlocal.CompactFrequencyCutoff (smoothCutoffSymbol)
open AnalysisFormalization.Microlocal.SeparablePositive
open AnalysisFormalization.X02.SobolevTestJet (D)
open scoped ComplexConjugate ContDiff FourierTransform InnerProduct Topology

private def oscillatoryCutoff (ψ : BoundedSymbol E) (k : E) : BoundedSymbol E where
  toFun x := Real.fourierChar (inner ℝ k x) • ψ x
  measurable := (Real.continuous_fourierChar.comp
    (continuous_const.inner continuous_id)).aestronglyMeasurable.smul ψ.measurable
  bound := ψ.bound
  bound_nonneg := ψ.bound_nonneg
  norm_le x := by simpa only [Circle.norm_smul] using ψ.norm_le x

private theorem norm_symbolCLM_sub_le (a b : BoundedSymbol E) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ ξ, ‖a ξ - b ξ‖ ≤ C) : ‖symbolCLM a - symbolCLM b‖ ≤ C := by
  let d : BoundedSymbol E := {
    toFun := fun ξ => a ξ - b ξ
    measurable := a.measurable.sub b.measurable
    bound := C
    bound_nonneg := hC
    norm_le := h }
  have hDiff : symbolCLM d = symbolCLM a - symbolCLM b := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [symbolL2_ae d u, symbolL2_ae a u, symbolL2_ae b u,
      Lp.coeFn_sub (symbolL2 a u) (symbolL2 b u)] with x hd ha hb hsub
    change symbolL2 d u x = (symbolL2 a u - symbolL2 b u) x
    rw [hd, hsub, Pi.sub_apply, ha, hb]
    exact sub_mul (a x) (b x) (u x)
  rw [← hDiff]
  exact ContinuousLinearMap.opNorm_le_bound _ hC (symbolL2_norm_le d)

private theorem norm_fourierMultiplier_sub_le (a b : BoundedSymbol E) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ ξ, ‖a ξ - b ξ‖ ≤ C) : ‖fourierMultiplier a - fourierMultiplier b‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  let F : ComplexL2 E ≃ₗᵢ[ℂ] ComplexL2 E := fourierL2Equiv
  rw [sub_apply, fourierMultiplier_apply, fourierMultiplier_apply]
  change ‖F.symm (symbolL2 a (F u)) - F.symm (symbolL2 b (F u))‖ ≤ C * ‖u‖
  rw [← F.symm.map_sub, F.symm.norm_map]
  change ‖(symbolCLM a - symbolCLM b) (F u)‖ ≤ C * ‖u‖
  have hu := (symbolCLM a - symbolCLM b).le_opNorm (F u)
  rw [F.norm_map] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (norm_symbolCLM_sub_le a b C hC h) (norm_nonneg _))

private theorem continuous_operatorFamily_of_uniform (p : E → BoundedSymbol E)
    (T : BoundedSymbol E → (ComplexL2 E →L[ℂ] ComplexL2 E))
    (hT : ∀ a b C, 0 ≤ C → (∀ ξ, ‖a ξ - b ξ‖ ≤ C) → ‖T a - T b‖ ≤ C)
    (hp : ∀ (k : E) (ε : ℝ), 0 < ε → ∀ᶠ l in 𝓝 k, ∀ ξ, ‖p l ξ - p k ξ‖ ≤ ε) :
    Continuous (fun k => T (p k)) := by
  apply continuous_iff_continuousAt.mpr
  intro k
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hp k (ε / 2) (half_pos hε)] with l hl
  rw [dist_eq_norm]
  exact (hT (p l) (p k) (ε / 2) (half_pos hε).le hl).trans_lt (half_lt_self hε)

private theorem continuous_symbolCLM_oscillatoryCutoff (ψ : BoundedSymbol E)
    (hψ : HasCompactSupport (ψ : E → ℂ)) :
    Continuous (fun k => symbolCLM (oscillatoryCutoff ψ k)) := by
  apply continuous_operatorFamily_of_uniform (fun k => oscillatoryCutoff ψ k) symbolCLM
    norm_symbolCLM_sub_le
  intro k ε hε
  let K := tsupport (ψ : E → ℂ)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hψ
  let F (q : E) (x : K) : ℂ := Real.fourierChar (inner ℝ q (x : E))
  have hF : Continuous (uncurry F) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_fst.inner (continuous_subtype_val.comp continuous_snd)))
  let d := ε / (ψ.bound + 1)
  have hd : 0 < d := div_pos hε (by linarith [ψ.bound_nonneg])
  have hUni := (Metric.tendstoUniformly_iff.mp (hF.tendstoUniformly F k)) d hd
  filter_upwards [hUni] with l hl x
  by_cases hx : ψ x = 0
  · simp [oscillatoryCutoff, hx, hε.le]
  · have hxK : x ∈ K := subset_tsupport (ψ : E → ℂ) hx
    have hPhase : ‖F l ⟨x, hxK⟩ - F k ⟨x, hxK⟩‖ < d := by
      simpa only [dist_eq_norm, norm_sub_rev (F k ⟨x, hxK⟩) (F l ⟨x, hxK⟩)] using hl ⟨x, hxK⟩
    have hEq : oscillatoryCutoff ψ l x - oscillatoryCutoff ψ k x =
        (F l ⟨x, hxK⟩ - F k ⟨x, hxK⟩) * ψ x := by
      simp only [oscillatoryCutoff, Circle.smul_def, smul_eq_mul, F, sub_mul]
    rw [hEq, norm_mul]
    calc
      _ ≤ d * ψ.bound := mul_le_mul hPhase.le (ψ.norm_le x) (norm_nonneg _) hd.le
      _ ≤ d * (ψ.bound + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le
      _ = ε := div_mul_cancel₀ _ (by linarith [ψ.bound_nonneg])

private theorem baseFourierCoefficient_on_compact (p : E → E → ℂ) (S : Set E) (hS : IsCompact S)
    (hs : ∀ ξ, tsupport (fun x => p x ξ) ⊆ S) (k ξ : E) :
    baseFourierCoefficient p k ξ = ∫ x in S, baseFourierPhase (-k) x * p x ξ := by
  rw [baseFourierCoefficient, Real.fourier_eq', ← integral_indicator hS.measurableSet]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    have he : -2 * Real.pi * inner ℝ x k = 2 * Real.pi * inner ℝ (-k) x := by
      rw [inner_neg_left, real_inner_comm x k]
      ring
    simp only [baseFourierPhase, smul_eq_mul, he]
  · have hz : p x ξ = 0 := image_eq_zero_of_notMem_tsupport (f := fun z => p z ξ)
      (fun h => hx (hs ξ h))
    simp only [indicator_of_notMem hx, hz, smul_zero]

private theorem baseFourierCoefficient_eventually_uniform (p : E → E → ℂ) (S : Set E)
    (hS : IsCompact S) (hs : ∀ ξ, tsupport (fun x => p x ξ) ⊆ S)
    (hp : Continuous (uncurry p)) (C : ℝ) (hC : 0 ≤ C) (hB : ∀ x ξ, ‖p x ξ‖ ≤ C)
    (k : E) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ l in 𝓝 k, ∀ ξ, ‖baseFourierCoefficient p l ξ - baseFourierCoefficient p k ξ‖ ≤ ε := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let F (k : E) (x : S) := baseFourierPhase (-k) x.val
  have hF : Continuous (uncurry F) :=
    baseFourierPhase_continuous_apply continuous_fst.neg (continuous_subtype_val.comp continuous_snd)
  let B := C * volume.real S
  have hB₀ : 0 ≤ B := mul_nonneg hC measureReal_nonneg
  let δ := ε / (B + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hU := (Metric.tendstoUniformly_iff.mp (hF.tendstoUniformly F k)) δ hδ
  filter_upwards [hU] with l hl ξ
  have hI (a : E) : IntegrableOn (fun x => baseFourierPhase (-a) x * p x ξ) S :=
    ((baseFourierPhase_continuous_apply continuous_const continuous_id).mul
      (hp.comp (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_compact hS
  rw [baseFourierCoefficient_on_compact p S hS hs l ξ,
    baseFourierCoefficient_on_compact p S hS hs k ξ, ← integral_sub (hI l) (hI k)]
  have hBound : ∀ᵐ x ∂(volume : Measure E).restrict S,
      ‖baseFourierPhase (-l) x * p x ξ - baseFourierPhase (-k) x * p x ξ‖ ≤ δ * C := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    have hxF : ‖F l ⟨x, hx⟩ - F k ⟨x, hx⟩‖ < δ := by
      simpa only [dist_eq_norm, norm_sub_rev (F k ⟨x, hx⟩) (F l ⟨x, hx⟩)] using hl ⟨x, hx⟩
    rw [← sub_mul, norm_mul]
    exact mul_le_mul hxF.le (hB x ξ) (norm_nonneg _) hδ.le
  have hNorm := norm_integral_le_of_norm_le (integrableOn_const hS.measure_ne_top) hBound
  calc
    _ ≤ volume.real S * (δ * C) := by
      simpa only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul] using hNorm
    _ = δ * B := by unfold B; ring
    _ ≤ δ * (B + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
    _ = ε := div_mul_cancel₀ _ (by positivity)

/-- Integrating the separated base Fourier modes realizes the actual left
symbol on L². The output cutoff ensures continuity in operator norm. -/
theorem exists_bounded_compactBaseZero_leftAction (p : E → E → ℂ) (S : Set E)
    (hS : IsCompact S) (hs : ∀ ξ, tsupport (fun x => p x ξ) ⊆ S)
    (hp : ContDiff ℝ ∞ (uncurry p))
    (hOrder : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : E, ‖iteratedFDeriv ℝ n (fun y => p y ξ) x‖ ≤ C) :
    ∃ T : ComplexL2 E →L[ℂ] ComplexL2 E, ∀ f v : SchwartzMap E ℂ,
      inner ℂ (f.toLp 2 volume) (T (v.toLp 2 volume)) = classicalLeftPairing p f v := by
  obtain ⟨_, _, _, _, α, hαSmooth, hαC, _, _, hα⟩ :=
    AnalysisFormalization.Geometry.FlatRigidity.exists_smooth_cutoff_on_compact_chart hS isOpen_univ (subset_univ S)
  have hSmooth (ξ : E) : ContDiff ℝ ∞ (fun x => p x ξ) := hp.comp (contDiff_id.prodMk contDiff_const)
  have hBase := compactBaseOrderOne_frequencyWeight ⟨S, hS, hs⟩ hSmooth hOrder
  obtain ⟨C, _, hI, hB⟩ := baseFourierCoefficient_dominated hBase
  let g (k : E) : ℝ := C * ((1 + ‖k‖ ^ 2) ^ 3)⁻¹
  let m := baseFourierCoefficientSymbol p hp.continuous.measurable g hB
  let a : D := ⟨α, hαSmooth, hαC⟩
  let ψ := smoothCutoffSymbol a
  let Q (k : E) := (symbolCLM (oscillatoryCutoff ψ k)).comp (fourierMultiplier (m k))
  have hFM : Continuous (fun k => fourierMultiplier (m k)) := by
    refine continuous_operatorFamily_of_uniform m fourierMultiplier norm_fourierMultiplier_sub_le ?_
    intro k ε hε
    obtain ⟨D, hD, hBounds⟩ := hOrder 0
    have hUniform (x ξ : E) : ‖p x ξ‖ ≤ D := by
      simpa only [norm_iteratedFDeriv_zero] using hBounds x ξ
    exact baseFourierCoefficient_eventually_uniform p S hS hs hp.continuous D hD hUniform k ε hε
  have hQM : Continuous Q :=
    (continuous_symbolCLM_oscillatoryCutoff ψ (hαC.comp_left Complex.ofReal_zero)).clm_comp hFM
  have hQI : Integrable Q := by
    refine (hI.const_mul ψ.bound).mono' hQM.aestronglyMeasurable (Eventually.of_forall fun k => ?_)
    have hLeft : ‖symbolCLM (oscillatoryCutoff ψ k)‖ ≤ ψ.bound :=
      ContinuousLinearMap.opNorm_le_bound _ ψ.bound_nonneg (symbolL2_norm_le (oscillatoryCutoff ψ k))
    have hRight : ‖fourierMultiplier (m k)‖ ≤ g k :=
      ContinuousLinearMap.opNorm_le_bound _ (m k).bound_nonneg (fourierMultiplier_norm_le (m k))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hLeft hRight (norm_nonneg _) ψ.bound_nonneg)
  refine ⟨∫ k, Q k, ?_⟩
  intro f v
  have hMode (k : E) : inner ℂ (f.toLp 2 volume) (Q k (v.toLp 2 volume)) =
      inner ℂ ((coeffMul a f).toLp 2 volume)
        (separableOperator (baseFourierPhaseSymbol k) (m k) (v.toLp 2 volume)) := by
    simp only [Q, ContinuousLinearMap.comp_apply, coeffMul_toLp, inner_symbolCLM_left]
    congr 1
    simp only [separableOperator, ContinuousLinearMap.comp_apply, ← symbolCLM_product]
    apply symbolL2_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [oscillatoryCutoff, productSymbol_apply, baseFourierPhaseSymbol, baseFourierPhase,
        Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, ψ, conjugateSymbol_apply,
        smoothCutoffSymbol, physicalCoefficient, Complex.conj_ofReal]
      ring
  let Λ := (innerSL ℂ (f.toLp 2 volume)).comp
    (ContinuousLinearMap.apply ℂ (ComplexL2 E) (v.toLp 2 volume))
  have hSwap := (Λ.integral_comp_comm hQI).symm
  have hPair := firstOrderAction_pairing_eq_integral_separable_baseFourier p m
    (measurable_baseFourierCoefficient hp.continuous.measurable) g hI (fun _ => le_rfl)
    (baseFourierCoefficient_inverse hBase) v (coeffMul a f)
  calc
    _ = ∫ k, inner ℂ (f.toLp 2 volume) (Q k (v.toLp 2 volume)) := hSwap
    _ = ∫ x, conj (coeffMul a f x) * firstOrderAction p v x :=
      (integral_congr_ae (Eventually.of_forall hMode)).trans hPair.2.symm
    _ = classicalLeftPairing p f v := by
      unfold classicalLeftPairing
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ S
      · change conj ((α x : ℂ) * f x) * _ = _
        rw [hα x hx, Complex.ofReal_one, one_mul]
      · have hZero (ξ : E) : p x ξ = 0 := image_eq_zero_of_notMem_tsupport (f := fun z => p z ξ)
          (fun h => hx (hs ξ h))
        have hAction : firstOrderAction p v x = 0 := by
          simp only [firstOrderAction, Real.fourierInv_eq', hZero, zero_mul, smul_zero, integral_zero]
        simp only [hAction, mul_zero]

private theorem infraredAngularPrincipal_baseDerivative_le (a : E → E → ℂ) (n : ℕ) (x ξ : E)
    (ha : ContDiff ℝ ∞ (fun y => a y ξ)) :
    ‖iteratedFDeriv ℝ n (fun y => infraredAngularPrincipal a y ξ) x‖ ≤
      ‖iteratedFDeriv ℝ n (fun y => a y ξ) x‖ := by
  let θ : ℂ := 1 - (radialCore ξ : ℂ)
  have hθ : ‖θ‖ ≤ 1 := by
    change ‖(1 : ℂ) - (radialCore ξ : ℂ)‖ ≤ 1
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (radialCore_le_one ξ))]
    exact sub_le_self _ (radialCore_nonneg ξ)
  have hN : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hA : ContDiffAt ℝ n (fun y => a y ξ) x := ha.contDiffAt.of_le hN
  have he : (fun y => infraredAngularPrincipal a y ξ) = θ • (fun y => a y ξ) := rfl
  rw [he, iteratedFDeriv_const_smul_apply hA, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hθ

private theorem classicalFullSymbol_uniform_baseDerivative {b a : E → E → ℂ} {S : Set E} (hS : IsCompact S)
    (ha : ∀ ξ, tsupport (fun x => a x ξ) ⊆ S) (hbDiff : ContDiff ℝ ∞ (uncurry b))
    (haDiff : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ ({0}ᶜ : Set E)))
    (haZero : ContDiff ℝ ∞ (fun x => a x 0)) (hDegree : ∀ x, DegreeZero (a x))
    (hDecay : OrderMinusOneBounds (classicalFullRemainder b a)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : E, ‖iteratedFDeriv ℝ n (fun y => b y ξ) x‖ ≤ C := by
  let p := infraredAngularPrincipal a
  let q := classicalFullRemainder b a
  have hp : ContDiff ℝ ∞ (uncurry p) := contDiff_uncurry_infraredAngularPrincipal haDiff
  have hq : ContDiff ℝ ∞ (uncurry q) := hbDiff.sub hp
  obtain ⟨C, hC, hBA⟩ := exists_uniform_baseDerivative_of_homogeneousAngular a S hS ha haDiff haZero hDegree n
  obtain ⟨D, hD, hBQ⟩ := hDecay n
  refine ⟨C + D, add_nonneg hC hD, fun x ξ => ?_⟩
  let P (x : E) := p x ξ
  let Q (x : E) := q x ξ
  have hf (W : E × E → ℂ) (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (fun y : E => W (y, ξ)) :=
    hW.comp (contDiff_id.prodMk contDiff_const)
  have hN : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hpa : ContDiffAt ℝ n P x := ((hf _ hp).contDiffAt (x := x)).of_le hN
  have hqa : ContDiffAt ℝ n Q x := ((hf _ hq).contDiffAt (x := x)).of_le hN
  have hAξ : ContDiff ℝ ∞ (fun y => a y ξ) := contDiff_baseAngularSection a haDiff haZero ξ
  have hP : ‖iteratedFDeriv ℝ n P x‖ ≤ C :=
    (infraredAngularPrincipal_baseDerivative_le a n x ξ hAξ).trans (hBA x ξ)
  have hQ : ‖iteratedFDeriv ℝ n Q x‖ ≤ D :=
    (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg ξ))).trans (hBQ x ξ)
  have hEq : (fun y => b y ξ) = P + Q := by
    funext y
    change b y ξ = p y ξ + (b y ξ - p y ξ)
    ring
  rw [hEq, iteratedFDeriv_add_apply hpa hqa]
  exact (norm_add_le _ _).trans (add_le_add hP hQ)

/-- The compact-base classical symbol itself supplies a bounded operator
and the local representation on each compact right window. -/
theorem exists_classicalFullSymbolOperator (b a : E → E → ℂ) (S : Set E) (hS : IsCompact S)
    (hb : ∀ ξ, tsupport (fun x => b x ξ) ⊆ S)
    (ha : ∀ ξ, tsupport (fun x => a x ξ) ⊆ S)
    (hbDiff : ContDiff ℝ ∞ (uncurry b))
    (haDiff : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ ({0}ᶜ : Set E)))
    (haZero : ContDiff ℝ ∞ (fun x => a x 0)) (hDegree : ∀ x, DegreeZero (a x))
    (R : ℝ) (hLarge : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : E, R ≤ ‖ξ‖ →
      (1 + ‖ξ‖) * ‖iteratedFDeriv ℝ n (fun y => b y ξ - a y ξ) x‖ ≤ C) :
    ∃ T : ComplexL2 E →L[ℂ] ComplexL2 E,
      (∀ f v : SchwartzMap E ℂ, inner ℂ (f.toLp 2 volume) (T (v.toLp 2 volume)) =
        classicalLeftPairing b f v) ∧
      ∀ L : Set E, IsCompact L → HasLocalClassicalRepresentation T a L := by
  have hDecay := orderMinusOneBounds_classicalFullRemainder hS hb ha hbDiff haDiff R hLarge
  have hOrder := classicalFullSymbol_uniform_baseDerivative hS ha hbDiff haDiff haZero hDegree hDecay
  obtain ⟨T, hAct⟩ := exists_bounded_compactBaseZero_leftAction b S hS hb hbDiff hOrder
  refine ⟨T, hAct, fun L hL => ?_⟩
  exact hasLocalClassicalRepresentation_of_fullSymbolPairing T b a S L hS hL
    hb ha hbDiff haDiff haZero hDegree R hLarge (fun f v _ => hAct f v)

/-- A known compact smoothing contribution can be retained in the same operator. -/
theorem hasLocalClassicalRepresentation_add_compact
    (T S : ComplexL2 E →L[ℂ] ComplexL2 E) (a : E → E → ℂ) (L : Set E)
    (hT : HasLocalClassicalRepresentation T a L) (hS : IsCompactOperator S) :
    HasLocalClassicalRepresentation (T + S) a L := by
  obtain ⟨R, hR, hRep⟩ := hT
  refine ⟨R + S, hR.add hS, fun f v hv => ?_⟩
  simp only [_root_.add_apply, inner_add_right, hRep f v hv, add_assoc]

/-- Every smooth compact-base degree-zero principal symbol has a bounded
realization with a fixed infrared cutoff. -/
theorem exists_infraredAngularPrincipalOperator (a : E → E → ℂ) (S : Set E) (hS : IsCompact S)
    (ha : ∀ ξ, tsupport (fun x => a x ξ) ⊆ S)
    (haDiff : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ ({0}ᶜ : Set E)))
    (haZero : ContDiff ℝ ∞ (fun x => a x 0)) (hDegree : ∀ x, DegreeZero (a x)) :
    ∃ T : ComplexL2 E →L[ℂ] ComplexL2 E,
      (∀ f v : SchwartzMap E ℂ, inner ℂ (f.toLp 2 volume) (T (v.toLp 2 volume)) =
        classicalLeftPairing (infraredAngularPrincipal a) f v) ∧
      ∀ L : Set E, IsCompact L → HasLocalClassicalRepresentation T a L := by
  have hSupp (ξ : E) : tsupport (fun x => infraredAngularPrincipal a x ξ) ⊆ S :=
    tsupport_mul_subset_right.trans (ha ξ)
  refine exists_classicalFullSymbolOperator _ a S hS hSupp ha
    (contDiff_uncurry_infraredAngularPrincipal haDiff) haDiff haZero hDegree 2 ?_
  intro n
  refine ⟨0, le_rfl, fun x ξ hξ => ?_⟩
  have hEq : (fun y => infraredAngularPrincipal a y ξ - a y ξ) = fun _ => (0 : ℂ) := by
    funext y
    simp [infraredAngularPrincipal, radialCore_eq_zero ξ hξ]
  simp [hEq]

end AnalysisFormalization.Microlocal.Overlap
