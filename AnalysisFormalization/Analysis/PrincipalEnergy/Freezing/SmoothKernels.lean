module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Energy.OriginalLipschitzEnergy
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.AmplitudeBounds

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
namespace AnalysisFormalization.QuantitativeFreezing.AmplitudeReduction
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open AnalysisFormalization.QuantitativeFreezing.ChartModel AnalysisFormalization.QuantitativeFreezing.Localization
open AnalysisFormalization.QuantitativeFreezing.TestSymbols
open scoped ContDiff ENNReal NNReal Topology FourierTransform ComplexConjugate BigOperators

variable {Ω : Set E} {a : E → E → ℝ} {B : ChartOp}

/-- In a neighborhood of each compact set one has a two-point formula
up to an arbitrary jointly smooth kernel. Neither the kernel nor the
amplitude has to vanish near the boundary of this neighborhood. -/
def SmoothFormula (Ω : Set E) (a : E → E → ℝ) (B : ChartOp) : Prop :=
  ∀ D : Set E, IsCompact D → D ⊆ Ω →
    ∃ (U : Set E) (H : ℝ) (F : E → E → E → ℂ) (K : E → E → ℂ),
      IsOpen U ∧ D ⊆ U ∧ U ⊆ Ω ∧ 1 ≤ H ∧
      ContDiffOn ℝ ∞ (fun z : E × E × E => F z.1 z.2.1 z.2.2) (U ×ˢ U ×ˢ univ) ∧
      ChartOrderOne U F ∧ ChartTail U H (fun x ξ => F x x ξ - (a x ξ : ℂ)) ∧
      ContDiffOn ℝ ∞ (uncurry K) (U ×ˢ U) ∧
      ∀ u : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) → tsupport (u : E → ℂ) ⊆ U →
        ∀ x ∈ U, B u x = chartIntegral F u x + compactKernelAction K u x

theorem absorbKernel (h : SmoothFormula Ω a B) : LocalAmplitude Ω a B := by
  intro D cp sub
  obtain ⟨U,H,F,K,o,du,uΩ,high,sm,ord,tail,reg,act⟩ := h D cp sub
  obtain ⟨ρ,_,cρ,su,V,v,dv,vu,one⟩ := AnalysisFormalization.P01.exists_projectedChartCutoff cp o du
  have localize : V ⊆ tsupport ρ := by
    intro x hx
    apply subset_tsupport
    change ρ x ≠ 0
    rw [show ρ x = 1 from one hx]
    exact one_ne_zero
  refine ⟨V,max H tau,fun x y ξ => F x y ξ + lowBand K x y ξ,v,dv,vu.trans uΩ,
    high.trans (le_max_left _ _),?_,includeBand o cρ.isCompact su localize F sm ord K reg,
    bandTail vu F K tail,?_⟩
  · exact (sm.add (lowBandSmooth K reg)).mono
      (Set.prod_mono vu (Set.prod_mono vu (Set.Subset.refl _)))
  · intro u cu hsu x hx
    exact (act u cu (hsu.trans vu) x (vu hx)).trans
      (bandSum o F sm ord K reg u cu (hsu.trans vu) x (vu hx)).symm

theorem smoothToProbe
    (sa : ContDiffOn ℝ ∞ (uncurry a) (Ω ×ˢ {ξ : E | ξ ≠ 0}))
    (h : SmoothFormula Ω a B) : ProbeOrderOne Ω a B :=
  amplitudeToProbe sa (absorbKernel h)

end AnalysisFormalization.QuantitativeFreezing.AmplitudeReduction

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
namespace AnalysisFormalization.QuantitativeFreezing.AmplitudeReduction
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open AnalysisFormalization.QuantitativeFreezing.ChartModel AnalysisFormalization.QuantitativeFreezing.Localization
open AnalysisFormalization.QuantitativeFreezing.TestSymbols
open scoped ContDiff NNReal Topology FourierTransform ComplexConjugate BigOperators

variable {Ω : Set E} {a : E → E → ℝ} {B : ChartOp} {c : E}
  {P : DiagonalPatch} {p q : SchwartzMap E ℂ} {G : E → E → ℂ}

private theorem pairSmooth (p q : SchwartzMap E ℂ) :
    ContDiff ℝ ∞ (fun z : E × E => p z.1 * q z.2) :=
  ((p.smooth _).comp contDiff_fst).mul ((q.smooth _).comp contDiff_snd)

private theorem vanishLeft {x : E × E} (h : x.1 ∉ tsupport (p : E → ℂ)) :
    (fun z : E × E => p z.1) =ᶠ[𝓝 x] fun _ => 0 :=
  (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto continuous_fst.continuousAt

/-- Extension by zero only uses the projections of the two supports. -/
theorem closeSmooth (patch : ValidPatch Ω a B c P)
    (smooth : ContDiffOn ℝ ∞ (uncurry P.kernel) (P.U ×ˢ P.U)) (pair : WindowPair P.U p q) :
    ContDiff ℝ ∞ (uncurry (closePart P p q)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hx : z.1 ∈ tsupport (p : E → ℂ)
  · by_cases hy : z.2 ∈ tsupport (q : E → ℂ)
    · have h : ContDiffAt ℝ ∞ (uncurry P.kernel) z :=
        smooth.contDiffAt ((patch.op.prod patch.op).mem_nhds ⟨pair.hp hx,pair.hq hy⟩)
      exact (pairSmooth p q).contDiffAt.mul h
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      have e : (fun t : E × E => q t.2) =ᶠ[𝓝 z] fun _ => 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hy).comp_tendsto continuous_snd.continuousAt
      filter_upwards [e] with t ht
      change q t.2 = 0 at ht
      simp [uncurry,closePart,ht]
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [vanishLeft hx] with t ht
    simp [uncurry,closePart,ht]

/-- Although the off-diagonal kernel need not have a value determined on the
diagonal, its windowed expression vanishes on a neighborhood of each such point. -/
theorem awaySmooth (hΩ : IsOpen Ω) (off : ContDiffOn ℝ ∞ (uncurry G) (offDiagonal Ω)) (pair : WindowPair P.U p q) :
    ContDiffOn ℝ ∞ (uncurry (awayPart G p q)) (Ω ×ˢ Ω) := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  by_cases heq : z.1 = z.2
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    by_cases hx : z.1 ∈ tsupport (p : E → ℂ)
    · have hy : z.2 ∈ tsupport (p : E → ℂ) := heq ▸ hx
      have e : (fun t : E × E => q t.2) =ᶠ[𝓝 z] fun _ => 1 :=
        (pair.one _ hy).comp_tendsto continuous_snd.continuousAt
      filter_upwards [e] with t ht
      simp [uncurry,awayPart,ht]
    · filter_upwards [vanishLeft hx] with t ht
      simp [uncurry,awayPart,ht]
  · have sm : ContDiffAt ℝ ∞ (uncurry G) z :=
      off.contDiffAt ((separatedOpen hΩ).mem_nhds ⟨hz.1,hz.2,heq⟩)
    have f : ContDiff ℝ ∞ (fun t : E × E => p t.1 * (1-q t.2)) :=
      ((p.smooth _).comp contDiff_fst).mul (contDiff_const.sub ((q.smooth _).comp contDiff_snd))
    exact f.contDiffAt.mul sm

theorem remnantSmooth (hΩ : IsOpen Ω) (patch : ValidPatch Ω a B c P)
    (smooth : ContDiffOn ℝ ∞ (uncurry P.kernel) (P.U ×ˢ P.U))
    (off : ContDiffOn ℝ ∞ (uncurry G) (offDiagonal Ω)) (pair : WindowPair P.U p q) :
    ContDiffOn ℝ ∞ (uncurry (remnant P G p q)) (Ω ×ˢ Ω) :=
  (closeSmooth patch smooth pair).contDiffOn.add (awaySmooth (P:=P) hΩ off pair)

end AnalysisFormalization.QuantitativeFreezing.AmplitudeReduction

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
namespace AnalysisFormalization.QuantitativeFreezing.AmplitudeReduction
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open AnalysisFormalization.QuantitativeFreezing.ChartModel AnalysisFormalization.QuantitativeFreezing.Localization
open AnalysisFormalization.QuantitativeFreezing.TestSymbols
open scoped ContDiff NNReal Topology FourierTransform ComplexConjugate BigOperators

open AnalysisFormalization.Analysis.CarlesonEmbedding

/-- Equality of the radian Fourier normalization and the iterated
chart formula on arbitrary Schwartz functions. -/
theorem radianAsAmplitude (p : E → E → ℂ) (u : SchwartzMap E ℂ) (x : E) :
    radianFirstOrderAction p u x = chartIntegral (fun x _ ξ => p x ξ) u x := by
  have hLeft : radianLeftQuantization p u x = firstOrderAction (cycleFrequencySymbol p) u x := by
    simp only [radianLeftQuantization,firstOrderAction,Real.fourierInv_eq',cycleFrequencySymbol,
      AnalysisFormalization.Microlocal.Overlap.baseFourierPhase,smul_eq_mul,mul_assoc]
  rw [radianFirstOrderAction_eq,← hLeft]
  symm
  unfold chartIntegral radianLeftQuantization
  apply integral_congr_ae
  filter_upwards with ξ
  have hi : (∫ y : E, patchFourierPhase (-ξ) y * p x (tau • ξ) * u y) =
      p x (tau • ξ) * 𝓕 (u : E → ℂ) ξ := by
    rw [radian_fourier_phase_neg_integral,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    ac_rfl
  exact (congrArg (patchFourierPhase ξ x * ·) hi).trans (mul_assoc _ _ _).symm

end AnalysisFormalization.QuantitativeFreezing.AmplitudeReduction

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
namespace AnalysisFormalization.QuantitativeFreezing.AmplitudeReduction
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open AnalysisFormalization.QuantitativeFreezing.ChartModel AnalysisFormalization.QuantitativeFreezing.Localization
open AnalysisFormalization.QuantitativeFreezing.TestSymbols
open scoped ContDiff ENNReal NNReal Topology FourierTransform ComplexConjugate BigOperators

variable {Ω : Set E} {a : E → E → ℝ} {B : ChartOp}

/-- Only a neighborhood of each diagonal point is given. The values on
separated supports are controlled by one smooth off-diagonal kernel. -/
def PatchFormula (Ω : Set E) (a : E → E → ℝ) (B : ChartOp) : Prop :=
  (∀ c ∈ Ω, ∃ P : DiagonalPatch, ValidPatch Ω a B c P ∧
    ContDiffOn ℝ ∞ (uncurry P.kernel) (P.U ×ˢ P.U)) ∧
  ∃ G : E → E → ℂ, SeparatedKernel Ω B G ∧ ContDiffOn ℝ ∞ (uncurry G) (offDiagonal Ω)

/-- First enlarge the compact set to a compact neighborhood. Glue on
that neighborhood, preserving the joint smoothness of both residuals.
The final restriction to its open interior gives honest ambient jets. -/
theorem combinePatches (hΩ : IsOpen Ω)
    (sa : ContDiffOn ℝ ∞ (uncurry a) (Ω ×ˢ {ξ : E | ξ ≠ 0}))
    (op : PatchFormula Ω a B) : SmoothFormula Ω a B := by
  classical
  intro K₀ ck ko
  obtain ⟨θ,_,cθ,inside,V,ov,kv,vo,ones⟩ :=
    AnalysisFormalization.P01.exists_projectedChartCutoff ck hΩ ko
  let D := tsupport θ
  have comp : IsCompact D := cθ.isCompact
  have vd : V ⊆ D := by
    intro x hx
    apply subset_tsupport
    change θ x ≠ 0
    rw [show θ x = 1 from ones hx]
    exact one_ne_zero
  obtain ⟨localData,G,off,gs⟩ := op
  choose! P hP hSmooth using (fun x (hx : x ∈ D) => localData x (inside hx))
  obtain ⟨s,p,q,sub,pairs,one⟩ := finiteWindows D comp (fun i => (P i).U)
    (fun i hi => (hP i hi).op) (fun i hi => (hP i hi).center)
  have patch (i) (hi : i ∈ s) := hP i (sub hi)
  have pair (i) (hi : i ∈ s) : WindowPair (P i).U (p i) (q i) := by
    obtain ⟨a,b,c,d,e⟩ := pairs i hi
    exact ⟨a,b,c,d,e⟩
  let H := 1 + ∑ i ∈ s, (P i).threshold
  have pos (i) (hi : i ∈ s) := zero_le_one.trans (patch i hi).high
  have hH : 1 ≤ H := le_add_of_nonneg_right (Finset.sum_nonneg pos)
  have le (i) (hi : i ∈ s) : (P i).threshold ≤ H :=
    (Finset.single_le_sum pos hi).trans (le_add_of_nonneg_left zero_le_one)
  let F (i : E) := wave (P i) (p i) (q i)
  let K (i : E) := remnant (P i) G (p i) (q i)
  have w (i) (hi : i ∈ s) :
      ContDiff ℝ ∞ (fun z : E × E × E => F i z.1 z.2.1 z.2.2) ∧
      AmplitudePartialEstimates (F i) ∧ ChartOrderOne univ (F i) :=
    windowOrder _ (patch i hi).op (p i) (q i) (pair i hi).cp (pair i hi).cq (pair i hi).hp
      (pair i hi).hq (P i).amp (patch i hi).smooth (patch i hi).order
  have reg (i) (hi : i ∈ s) : ContDiffOn ℝ ∞ (uncurry (K i)) (Ω ×ˢ Ω) :=
    remnantSmooth hΩ (patch i hi) (hSmooth i (sub hi)) gs (pair i hi)
  have amp (i) (hi : i ∈ s) := (w i hi).1
  have err (i) (hi : i ∈ s) := errorData (patch i hi) (pair i hi) sa H (le i hi)
  refine ⟨V,H,fun x y ξ => ∑ i ∈ s, F i x y ξ, fun x y => ∑ i ∈ s, K i x y,
    ov,kv,vo,hH,?_,aggregateOrder s F amp (fun i hi => (w i hi).2.2),?_,?_,?_⟩
  · exact (ContDiff.sum (s:=s) (f:=fun i (z : E × E × E) => F i z.1 z.2.1 z.2.2) amp).contDiffOn
  · exact aggregateTail s H (fun i => principalError (P i) a (p i))
      (fun i hi => (err i hi).1) (fun i hi => (err i hi).2) _
      (fun x hx => sumError s P p q pair a x (one x (vd hx)))
  · exact (ContDiffOn.sum (s:=s) (f:=fun i => uncurry (K i)) reg).mono (Set.prod_mono vo vo)
  · intro u _ hu x hx
    exact assembleAction s F K B p amp (fun i hi => (w i hi).2.1) (fun i hi => (reg i hi).of_le (by simp)) comp inside u (hu.trans vd) x (vd hx)
      (one x (vd hx)).self_of_nhds (fun i hi =>
        pieceAction hΩ comp inside (patch i hi) off (pair i hi) u (hu.trans vd) x (vd hx))

end AnalysisFormalization.QuantitativeFreezing.AmplitudeReduction

end
