module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.LocalTestRecovery
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformRates

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
namespace AnalysisFormalization.QuantitativeFreezing.TestSymbols
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open AnalysisFormalization.QuantitativeFreezing.ChartModel AnalysisFormalization.QuantitativeFreezing.Localization
open scoped ContDiff ENNReal NNReal Topology FourierTransform ComplexConjugate BigOperators

variable {Ω U : Set E} {B : ChartOp}

/-- The amplitude uses the *same* window on both sides and the total
symbol measured with a larger probe. -/
def window (χ : SchwartzMap E ℂ) (p : E → E → ℂ) (x y ξ : E) : ℂ :=
  χ x * χ y * p x ξ

theorem windowIntegrand (χ : SchwartzMap E ℂ) (p : E → E → ℂ)
    (u : SchwartzMap E ℂ) (x ξ : E) :
    chartIntegrand (window χ p) u x ξ =
    χ x * chartIntegrand (fun x _ η => p x η) (energyProduct χ u) x ξ := by
  unfold chartIntegrand window
  rw [mul_left_comm (χ x) (patchFourierPhase ξ x), ← integral_const_mul (χ x)]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [energyProduct_apply]
  ac_rfl

theorem windowPhysical (op : IsOpen Ω) (h : SymmetricTest Ω B)
    (o : IsOpen U) (sub : U ⊆ Ω) (r : ProbeCut Ω) (one : ∀ x ∈ U, r.ρ x = 1)
    (sm : ContDiffOn ℝ ∞ (uncurry (total B r)) (U ×ˢ univ)) (bd : LeftOrder U (total B r))
    (χ : SchwartzMap E ℂ) (cp : HasCompactSupport (χ : E → ℂ))
    (supp : tsupport (χ : E → ℂ) ⊆ U)
    (u : SchwartzMap E ℂ) (x : E) :
    Integrable (chartIntegrand (window χ (total B r)) u x) volume ∧
      chartIntegral (window χ (total B r)) u x = sandwichedScalarTest χ B u x := by
  let v := energyProduct χ u
  let A := fun x (_ : E) ξ => total B r x ξ
  have cv : HasCompactSupport (v : E → ℂ) := cp.mul_right
  have sv : tsupport (v : E → ℂ) ⊆ U := tsupport_mul_subset_left.trans supp
  have e : chartIntegrand (window χ (total B r)) u x =
      fun ξ => χ x * chartIntegrand A v x ξ := funext (windowIntegrand χ (total B r) u x)
  unfold chartIntegral sandwichedScalarTest
  rw [e,integral_const_mul]
  by_cases hx : x ∈ U
  · obtain ⟨g,w,cg,iw,hw,eq⟩ := chartIntegrand_localModel U o A (liftSmooth _ sm)
      (leftJets o _ sm bd) v cv sv {x} isCompact_singleton (singleton_subset_iff.mpr hx)
    have ig : Integrable (chartIntegrand A v x) volume := by
      rw [(eq x (mem_singleton x)).self_of_nhds]
      have cont : Continuous (g x) := cg.comp (continuous_const.prodMk continuous_id)
      exact iw.mono' cont.aestronglyMeasurable (Eventually.of_forall (hw x))
    exact ⟨ig.const_mul _,congrArg (χ x * ·) (recover op h o sub r one sm bd v cv sv hx).symm⟩
  · have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun y => hx (supp y))
    simp only [hz,zero_mul,and_true]
    exact integrable_zero _ _ _

theorem windowAmplitude (o : IsOpen U)
    (p : E → E → ℂ) (sm : ContDiffOn ℝ ∞ (uncurry p) (U ×ˢ univ)) (bd : LeftOrder U p)
    (χ : SchwartzMap E ℂ) (cp : HasCompactSupport (χ : E → ℂ))
    (supp : tsupport (χ : E → ℂ) ⊆ U) :
    FreezingAmplitudeInput (window χ p) ∧
      ∃ R : ℝ, CompactRadianTwoPointOrderOne (window χ p) R R := by
  obtain ⟨smF,est,_⟩ := windowOrder U o χ χ cp cp supp supp (fun x _ ξ => p x ξ)
    (liftSmooth p sm) (leftJets o p sm bd)
  obtain ⟨R,bound⟩ := cp.isCompact.isBounded.subset_closedBall (0 : E)
  have out : ∀ x y ξ, x ∉ closedBall (0:E) R → window χ p x y ξ = 0 := by
    intro x y ξ hx
    simp [window,image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (χ : E → ℂ)
      from fun he => hx (bound he))]
  have inp : ∀ x y ξ, y ∉ closedBall (0:E) R → window χ p x y ξ = 0 := by
    intro x y ξ hy
    simp [window,image_eq_zero_of_notMem_tsupport (show y ∉ tsupport (χ : E → ℂ)
      from fun he => hy (bound he))]
  refine ⟨⟨smF,⟨_,(isCompact_closedBall (0:E) R).prod (isCompact_closedBall (0:E) R),?_⟩,est⟩,
    R,smF,out,inp,orderOneInputDeriv_of_scaledAmplitudeBudget smF ?_⟩
  · intro x y ξ hn
    rcases not_and_or.mp hn with hx|hy
    · exact out x y ξ hx
    · exact inp x y ξ hy
  · intro k
    obtain ⟨M,b⟩ := est.finite k
    exact ⟨_,scaled_amplitude_budget_of_partials (window χ p) smF k M b⟩

theorem windowRemainder (o : IsOpen U) (H : ℝ) (hH : 1 ≤ H) (a : E → E → ℝ)
    (sa : ContDiffOn ℝ ∞ (uncurry a) (U ×ˢ {ξ : E | ξ ≠ 0}))
    (p : E → E → ℂ) (sm : ContDiffOn ℝ ∞ (uncurry p) (U ×ˢ univ))
    (tail : ChartTail U H (fun x ξ => p x ξ - (a x ξ : ℂ)))
    (η : E → ℝ) (χ : SchwartzMap E ℂ) (eq : ∀ x, χ x = (η x : ℂ))
    (cp : HasCompactSupport (χ : E → ℂ)) (supp : tsupport (χ : E → ℂ) ⊆ U) :
    RadianOrderZeroSymbolTail H (fun x ξ => window χ p x x ξ - (cutPrincipal η a x ξ : ℂ)) := by
  let s (x ξ : E) := p x ξ - (a x ξ : ℂ)
  have inc : U ×ˢ {ξ | H < ‖ξ‖} ⊆ U ×ˢ {ξ : E | ξ ≠ 0} := by
    intro z hz
    have pos : 0 < ‖z.2‖ := (zero_lt_one.trans_le hH).trans hz.2
    exact ⟨hz.1,norm_pos_iff.mp pos⟩
  have smooth : ContDiffOn ℝ ∞ (uncurry s) (U ×ˢ {ξ | H < ‖ξ‖}) :=
    (sm.mono (Set.prod_mono (Set.Subset.refl _) (subset_univ _))).sub
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (sa.mono inc))
  have same : (fun x ξ => window χ p x x ξ - (cutPrincipal η a x ξ : ℂ)) =
      (fun x ξ => energyProduct χ χ x * s x ξ) := by
    funext x ξ
    simp only [window,s,energyProduct_apply,eq,cutPrincipal,Complex.ofReal_mul,pow_two,mul_sub]
  rw [same]
  intro n m
  obtain ⟨C,b⟩ := windowTail U o (energyProduct χ χ) cp.mul_right
    (tsupport_mul_subset_left.trans supp) H s smooth tail n m
  exact ⟨C,C.coe_nonneg,fun x => b x (mem_univ x)⟩

end AnalysisFormalization.QuantitativeFreezing.TestSymbols

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
namespace AnalysisFormalization.QuantitativeFreezing.TestSymbols
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open AnalysisFormalization.QuantitativeFreezing.ChartModel AnalysisFormalization.QuantitativeFreezing.Localization
open scoped ContDiff ENNReal NNReal Topology FourierTransform ComplexConjugate BigOperators

variable {Ω : Set E} {B : ChartOp} {a : E → E → ℝ}

/-- The identity is valid for every bounded cutoff sequence approaching
one. Absolute integrability is required only after the input integration. -/
theorem physicalLimit (F : E → E → E → ℂ) (u : SchwartzMap E ℂ)
    (x : E) (hi : Integrable (chartIntegrand F u x) volume)
    (κ : ℕ → SchwartzMap E ℂ) (good : GoodCutoffs κ) :
    Tendsto (fun n => radianTwoPointCutoffAction F (κ n) u x) atTop
      (𝓝 (chartIntegral F u x)) := by
  have eq (n : ℕ) : radianTwoPointCutoffAction F (κ n) u x =
      ∫ ξ, κ n ξ * chartIntegrand F u x ξ := by
    unfold radianTwoPointCutoffAction
    apply integral_congr_ae
    filter_upwards with ξ
    dsimp only [chartIntegrand]
    ac_rfl
  simp_rw [eq]
  refine tendsto_integral_of_dominated_convergence (fun ξ => ‖chartIntegrand F u x ξ‖)
    (fun n => (κ n).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable) hi.norm
    (fun n => Eventually.of_forall fun ξ => ?_) (Eventually.of_forall fun ξ => ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (good.1 n ξ)
  · simpa only [one_mul] using (good.2 ξ).mul_const (chartIntegrand F u x ξ)

/-- The localized two-point amplitude is itself the whole operator.
The extra compact kernel is zero. Its vanishing makes no assertion
about the distribution kernel of the original operator off the diagonal. -/
theorem probeRepresentation (op : IsOpen Ω) (h : SymmetricTest Ω B)
    (s : ProbeOrderOne Ω a B)
    (sa : ContDiffOn ℝ ∞ (uncurry a) (Ω ×ˢ {ξ : E | ξ ≠ 0}))
    (η : E → ℝ) (χ : SchwartzMap E ℂ) (eq : ∀ x, χ x = (η x : ℂ))
    (cp : HasCompactSupport (χ : E → ℂ)) (sub : tsupport (χ : E → ℂ) ⊆ Ω) :
    ∃ (r : ProbeCut Ω) (H : ℝ), 1 ≤ H ∧
    (∀ x ∈ tsupport (χ : E → ℂ), r.ρ x = 1) ∧
    let F := window χ (total B r)
    let e := fun x ξ => F x x ξ - (cutPrincipal η a x ξ : ℂ)
    FreezingAmplitudeInput F ∧
    (∀ N, ∃ M : ℝ≥0, AmplitudePartialBudget F N M) ∧
    HighFrequencyTailCoordinateEstimates H e ∧
    (∀ N, ∃ M : ℝ≥0, FiniteHighFrequencyTailCoordinateBudget H e N M) ∧
    (∀ u, chartIntegral F u = sandwichedScalarTest χ B u) ∧
    ∀ κ : ℕ → SchwartzMap E ℂ, GoodCutoffs κ → ∀ u v : SchwartzMap E ℂ,
      Tendsto (fun n => weylLebesguePairing (radianTwoPointCutoffAction F (κ n) u) v)
        atTop (𝓝 (weylLebesguePairing (sandwichedScalarTest χ B u) v)) := by
  obtain ⟨U,r,H,o,inside,inc,one,high,sm,bd,tail⟩ := s _ cp.isCompact sub
  obtain ⟨amp,R,compact⟩ := windowAmplitude o (total B r) sm bd χ cp inside
  have rt := windowRemainder o H high a (sa.mono (Set.prod_mono inc (Set.Subset.refl _)))
    (total B r) sm tail η χ eq cp inside
  have act := windowPhysical op h o inc r one sm bd χ cp inside
  refine ⟨r,H,high,fun x hx => one x (inside hx),?_⟩
  intro F e
  refine ⟨amp,amp.estimates.finite,(tail_coordinates_of_directional_bounds rt 0).1,
    fun N => (tail_coordinates_of_directional_bounds rt N).2,fun u => funext fun x => (act u x).2,?_⟩
  intro κ good u v
  have same : radianLeftQuantization (compactRadianReducedAmplitudeSymbol F R R compact) u =
      sandwichedScalarTest χ B u := by
    funext x
    rw [← (act u x).2]
    exact tendsto_nhds_unique
      (compact_radian_two_point_amplitude_cutoff_tendsto_left F R R compact κ good.1 good.2 u x)
      (physicalLimit F u x (act u x).1 κ good)
  rw [← same]
  exact (compact_radian_two_point_pairing_tendsto F R R compact κ good.1 good.2 u).2 v

end AnalysisFormalization.QuantitativeFreezing.TestSymbols

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
namespace AnalysisFormalization.QuantitativeFreezing.TestSymbols
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open AnalysisFormalization.QuantitativeFreezing.ChartModel AnalysisFormalization.QuantitativeFreezing.Localization
open scoped ContDiff ENNReal NNReal Topology FourierTransform ComplexConjugate BigOperators

variable {Ω : Set E} {B : ChartOp} {a : E → E → ℝ}

def RealAction (T : SchwartzMap E ℂ → SchwartzMap E ℂ) : Prop :=
  ∀ u : SchwartzMap E ℂ, (∀ x, conj (u x) = u x) →
    ∀ x, conj ((-Complex.I) * T u x) = (-Complex.I) * T u x

/-- A single extension works simultaneously for all inputs supported
in K. The behavior of B outside the chart is immaterial. -/
theorem representative (op : IsOpen Ω) (h : SymmetricTest Ω B)
    (s : ProbeOrderOne Ω a B) (re : PreservesReal Ω B)
    (K : Set E) (cp : IsCompact K) (sub : K ⊆ Ω) :
    ∃ T : SchwartzMap E ℂ → SchwartzMap E ℂ, RealAction T ∧
      (∀ u : SchwartzMap E ℂ, HasCompactSupport (T u : E → ℂ) ∧ tsupport (T u : E → ℂ) ⊆ Ω) ∧
      ∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ K → ∀ x ∈ K, T u x = B u x := by
  obtain ⟨p⟩ := hasPlateau op cp sub (show (0 : ℝ) < 1 from zero_lt_one)
  have one (x) (hx : x ∈ K) : p.χ x = 1 := by
    rw [p.eq,p.one x hx p.limit le_rfl x (mem_ball_self (mul_pos zero_lt_one p.pos)),Complex.ofReal_one]
  have reg (u : SchwartzMap E ℂ) : ContDiff ℝ ∞ (cutOperator p.χ B u) ∧
      ((∀ x, conj (u x) = u x) → ∀ x, conj ((-Complex.I) * cutOperator p.χ B u x) =
        (-Complex.I) * cutOperator p.χ B u x) := by
    let w := energyProduct p.χ u
    have wc : HasCompactSupport (w : E → ℂ) := p.compact.mul_right
    have ws : tsupport (w : E → ℂ) ⊆ Ω := tsupport_mul_subset_left.trans p.inside
    obtain ⟨sm,real⟩ := realSmooth op h s re w wc ws
    constructor
    · rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ Ω
      · exact p.χ.smooth'.contDiffAt.mul (sm.contDiffAt (op.mem_nhds hx))
      · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
          (show x ∉ tsupport (p.χ : E → ℂ) from fun j => hx (p.inside j))] with y hy
        change p.χ y = 0 at hy
        simp only [cutOperator,hy,zero_mul]
    · intro ru x
      have rw' (x : E) : conj (p.χ x) = p.χ x := by rw [p.eq,Complex.conj_ofReal]
      have rg (y : E) : conj (w y) = w y := by simp only [w,energyProduct_apply,map_mul,rw',ru]
      change conj ((-Complex.I) * (p.χ x * B w x)) = (-Complex.I) * (p.χ x * B w x)
      by_cases hx : x ∈ Ω
      · rw [mul_left_comm (-Complex.I),map_mul,rw',real rg x hx]
      · simp [p.eq,p.vanish hx]
  have hc (u : SchwartzMap E ℂ) : HasCompactSupport (cutOperator p.χ B u) := p.compact.mul_right
  let T (u : SchwartzMap E ℂ) := (hc u).toSchwartzMap (reg u).1
  refine ⟨T,fun u => (reg u).2,fun u => ⟨hc u,?_⟩,?_⟩
  · exact tsupport_mul_subset_left.trans p.inside
  intro u su x hx
  have same : energyProduct p.χ u = u := by
    ext y
    by_cases hy : y ∈ K
    · rw [energyProduct_apply,one y hy,one_mul]
    · have zy : u y = 0 := image_eq_zero_of_notMem_tsupport (fun z => hy (su z))
      rw [energyProduct_apply,zy,mul_zero]
  change p.χ x * B (energyProduct p.χ u) x = B u x
  rw [same,one x hx,one_mul]

theorem sandwichEq (χ : SchwartzMap E ℂ) (T : SchwartzMap E ℂ → SchwartzMap E ℂ)
    (same : ∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ tsupport (χ : E → ℂ) →
      ∀ x ∈ tsupport (χ : E → ℂ), T u x = B u x) (u : SchwartzMap E ℂ) :
    sandwichedScalarTest χ (fun w => (T w : E → ℂ)) u = sandwichedScalarTest χ B u := by
  funext x
  unfold sandwichedScalarTest
  by_cases hx : x ∈ tsupport (χ : E → ℂ)
  · exact congrArg (χ x * ·) (same (energyProduct χ u) tsupport_mul_subset_left x hx)
  · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_mul]

end AnalysisFormalization.QuantitativeFreezing.TestSymbols

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
namespace AnalysisFormalization.QuantitativeFreezing.TestSymbols
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open AnalysisFormalization.QuantitativeFreezing.ChartModel AnalysisFormalization.QuantitativeFreezing.Localization
open scoped ContDiff ENNReal NNReal Topology FourierTransform ComplexConjugate BigOperators

variable {Ω : Set E} {B : ChartOp} {a : E → E → ℝ}

/-- Produce the exact weak representation, including the Schwartz-valued
operator, the residual kernel and all finite amplitude and tail budgets. -/
theorem freezingInputs (op : IsOpen Ω) (h : SymmetricTest Ω B)
    (s : ProbeOrderOne Ω a B) (re : PreservesReal Ω B)
    (sa : ContDiffOn ℝ ∞ (uncurry a) (Ω ×ˢ {ξ : E | ξ ≠ 0}))
    (η : E → ℝ) (χ : SchwartzMap E ℂ) (eq : ∀ x, χ x = (η x : ℂ))
    (cp : HasCompactSupport (χ : E → ℂ)) (sub : tsupport (χ : E → ℂ) ⊆ Ω) :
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
  obtain ⟨r,H,high,_,amp,bd,tail,tbd,_,pair⟩ := probeRepresentation op h s sa η χ eq cp sub
  obtain ⟨Q,rQ,_,same⟩ := representative op h s re _ cp.isCompact sub
  refine ⟨H,window χ (total B r),fun _ _ => 0,Q,windowedWeylDyadicCutoff,
    high,amp,bd,tail,tbd,rfl,⟨contDiff_const,?_⟩,?_,rQ,same,goodDyadic.1,goodDyadic.2,?_⟩
  · change HasCompactSupport (0 : E × E → ℂ)
    simp [HasCompactSupport,tsupport]
  · intro x y
    change ‖(0 : ℂ)‖ ≤ 0 ∧ ‖fderiv ℝ (fun _ : E × E => (0 : ℂ)) (x,y)‖ ≤ 0
    simp
  intro u v
  have hz : compactKernelAction (fun _ _ => 0) u = 0 := by
    funext x
    simp [compactKernelAction]
  rw [hz,sub_zero,sandwichEq χ Q same u]
  exact pair _ goodDyadic u v

end AnalysisFormalization.QuantitativeFreezing.TestSymbols

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace AnalysisFormalization.QuantitativeFreezing.TestSymbols
open AnalysisFormalization.QuantitativeFreezing.ChartModel AnalysisFormalization.QuantitativeFreezing.Localization
open AnalysisFormalization.QuantitativeFreezing.InfraredBounds
open AnalysisFormalization.A02.FrequencySplit.CMBilinearDual (schwartzBump schwartzBump_apply)
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview
open AnalysisFormalization.A03 AnalysisFormalization.V03 AnalysisFormalization.V03.Palatini
open AnalysisFormalization.V03.Palatini.InfraredCubicEstimates
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology BigOperators AnalysisFormalization.A03

/-- Direct application of the accepted freezing theorem with a fixed
infrared cutoff. One leading constant works across all raw operators
having the given principal symbol. -/
theorem probeFixed {J : Type} [Fintype J]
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
      ∀ B : ChartOp, SymmetricTest Ω B → ProbeOrderOne Ω a B → PreservesReal Ω B →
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
            (∀ i x, x ∈ ball c (R * ℓ) → v.val i x = (-Complex.I) * B (z.val i) x) ∧
            (∀ i x, x ∈ ball c (R * ℓ) → w.val i x = radianSkewAction (fixedInfraredSymbol cut 0 (a c)) (z.val i) x)
          (∃ v w, agrees v w) ∧
          ∀ v w, agrees v w →
            |T.action z z v - (T₀ c).action z z w| ≤
              A * ℓ * euclideanFieldGradientL3 z.val ^ 3 +
              D * A03.euclideanFieldValueL3 z.val * euclideanFieldGradientL3 z.val ^ 2 := by
  obtain ⟨p⟩ := hasPlateau op cp inc hR
  let U := interior {x | p.η x = 1}
  have one (x) (hx : x ∈ U) : p.χ x = 1 := by
    rw [p.eq,show p.η x = 1 from interior_subset hx,Complex.ofReal_one]
  obtain ⟨Rb,inside⟩ := p.compact.isCompact.isBounded.subset_closedBall (0 : E)
  obtain ⟨N,atMain⟩ := exists_quantitative_freezing (J:=J) R hR p.χ p.compact U
    isOpen_interior one Rb cut hCut hEven hLow hHigh
  refine ⟨min p.limit 1,lt_min p.pos zero_lt_one,min_le_right _ _,?_⟩
  intro a smooth odd hom
  let b := cutPrincipal p.η a
  have bs : ContDiffOn ℝ ∞ (fun q : E × E => (b q.1 q.2 : ℂ)) radianPuncturedSymbolDomain :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (p.punctured op a smooth)
  have support (x ξ : E) (hx : x ∉ closedBall (0:E) Rb) : b x ξ = 0 := by
    have z : p.χ x = 0 := image_eq_zero_of_notMem_tsupport (fun j => hx (inside j))
    have zr : p.η x = 0 := by simpa only [p.eq,Complex.ofReal_eq_zero] using z
    simp [b,cutPrincipal,zr]
  obtain ⟨Ma,hMa,main⟩ := exists_smooth_principal_symbol_jet_budget b Rb
    (principal_real_smooth b bs) support
  obtain ⟨A,hA,atScale⟩ := atMain L M Ma hL hMa
  refine ⟨A,hA,?_⟩
  intro ℓ pos le B h order re C₀ C₁
  obtain ⟨H,F,K,Q,κ,high,amp,bd,tail,tbd,_,kernel,kbd,real,loc,bound,lim,pair⟩ :=
    freezingInputs op h order re smooth p.η p.χ p.eq p.compact p.inside
  obtain ⟨Ma',ab⟩ := bd N
  obtain ⟨Mt,tb⟩ := tbd N
  obtain ⟨Mp,nn,pb⟩ := exists_raw_principal_low_frequency_jet_budget Rb H cut hLow b bs
  let Ml := (lowerCubicCoefficientSeminorm C₀ C₁).toNNReal
  have lb : lowerCubicCoefficientSeminorm C₀ C₁ ≤ (Ml : ℝ≥0∞) := by
    unfold Ml
    rw [ENNReal.coe_toNNReal (lowerCubicCoefficientSeminorm_lt_top C₀ C₁).ne]
  obtain ⟨D,hD,est⟩ := atScale _ ℓ (min_le_right _ _) pos le H Ma' Mt ⟨Mp,nn⟩ 0 Ml
  refine ⟨D,hD,?_⟩
  intro C s compact symm grad val T T₀ diag fdiag c hc z supp agrees
  have region : ball c (R * ℓ) ⊆ U :=
    interior_maximal (fun x hx => p.one c hc ℓ (le.trans (min_le_left _ _)) x hx) isOpen_ball
  have sub : ball c (R * ℓ) ⊆ tsupport (p.χ : E → ℂ) := by
    intro x hx
    apply subset_tsupport
    change p.χ x ≠ 0
    rw [one _ (region hx)]
    exact one_ne_zero
  obtain ⟨Q₀,hQ₀,base⟩ := est C s compact symm grad val b bs support (p.odd a odd)
    (p.hom a hom) main F amp ab high tail tb pb K kernel kbd κ bound lim Q pair real C₀ C₁ lb
    T T₀ diag fdiag
  specialize base c z region supp
  have r₀ : RealAction (Q₀ c) := by
    intro u hu x
    rw [congrFun (hQ₀ c u) x]
    exact radianSkewAction_fixedInfrared_preserves_real cut hEven (b c) (p.odd a odd c) u hu x
  let v₀ := realSkewCubicTest Q real z
  let w₀ := realSkewCubicTest (Q₀ c) r₀ z
  have bc : b c = a c := by
    funext ξ
    have ec : p.η c = 1 := interior_subset (region (mem_ball_self (mul_pos hR pos)))
    simp [b,cutPrincipal,ec]
  have frozen (i : J) (x : E) (_hx : x ∈ ball c (R*ℓ)) :
      w₀.val i x = radianSkewAction (fixedInfraredSymbol cut 0 (a c)) (z.val i) x := by
    change (-Complex.I) * Q₀ c (z.val i) x = _
    rw [congrFun (hQ₀ c (z.val i)) x,bc]
    rfl
  have actual (i : J) (x : E) (hx : x ∈ ball c (R*ℓ)) :
      v₀.val i x = (-Complex.I) * B (z.val i) x := by
    change (-Complex.I) * Q (z.val i) x = _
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

end AnalysisFormalization.QuantitativeFreezing.TestSymbols

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
namespace AnalysisFormalization.QuantitativeFreezing.TestSymbols
open AnalysisFormalization.QuantitativeFreezing.PrincipalBounds
open Filter Function MeasureTheory Metric Set AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview
open AnalysisFormalization.A03 AnalysisFormalization.V03 AnalysisFormalization.V03.Palatini
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology BigOperators AnalysisFormalization.A03
open AnalysisFormalization.QuantitativeFreezing.InfraredBounds AnalysisFormalization.QuantitativeFreezing.ChartModel
open AnalysisFormalization.A02.FrequencySplit.CMBilinearDual (schwartzBump schwartzBump_apply)
open AnalysisFormalization.V03.Palatini.InfraredCubicEstimates

open AnalysisFormalization.QuantitativeFreezing.Localization
/-- The chart and leading factor precede the principal symbol and the raw
operator. No oscillatory representation, off-diagonal kernel, continuity
in a test-function topology or output differentiability is assumed. -/
theorem probeFreezing {J : Type} [Fintype J] (R : ℝ) (hR : 0 < R) :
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
      ∀ B : SchwartzMap E ℂ → E → ℂ, SymmetricTest Ω B →
      ProbeOrderOne Ω a B → PreservesReal Ω B →
      ∀ (C₀ : J × J × J → SchwartzMap E ℂ) (C₁ : Index × J × J × J → SchwartzMap E ℂ),
      ∃ D : ℝ, 0 ≤ D ∧
      ∀ (T : SymmetricTrilinearAction (RealEnergyField J)) (T₀ : E → SymmetricTrilinearAction (RealEnergyField J))
        (_hDiag : ∀ v, T.action v v v = realPrincipalCubicPolynomial C v.val + lowerCubicPolynomial C₀ C₁ v.val)
        (_hFrozenDiag : ∀ c v, (T₀ c).action v v v =
          realPrincipalCubicPolynomial (fun a d i j k _ => C a d i j k c) v.val),
        ∀ c ∈ S, ∀ z : RealEnergyField J,
          tsupport (fieldValueArray z.val) ⊆ ball c (R * ℓ) →
          let agrees (v w : RealEnergyField J) :=
            (∀ i x, x ∈ ball c (R * ℓ) → v.val i x = (-Complex.I) * B (z.val i) x) ∧
            (∀ i x, x ∈ ball c (R * ℓ) → w.val i x = radianSkewAction (a c) (z.val i) x)
          (∃ v w, agrees v w) ∧
          ∀ v w, agrees v w →
            |T.action z z v - (T₀ c).action z z w| ≤
              (k * (coeffSize C * Ms + gradSize C * Mf)) * ℓ * euclideanFieldGradientL3 z.val ^ 3 +
              D * A03.euclideanFieldValueL3 z.val * euclideanFieldGradientL3 z.val ^ 2 := by
  intro Ω op S comp sub
  obtain ⟨k,δ,W,hk,hd,small,cW,wΩ,inside,main⟩ := compactProduct (J:=J) R hR Ω op S comp sub
  refine ⟨k,δ,W,hk,hd,small,cW,wΩ,inside,?_⟩
  intro a sm odd hom Ms Mf
  obtain ⟨hs,hf,freeze⟩ := main a sm odd hom
  refine ⟨hs,hf,?_⟩
  intro C sc cc sy ℓ pos le B h s re
  exact freeze C sc cc sy ℓ pos le B (compactModel op h s) (realSmooth op h s re)

end AnalysisFormalization.QuantitativeFreezing.TestSymbols

end
