module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.PatchLocalization

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
namespace AnalysisFormalization.QuantitativeFreezing.Localization

open Function Filter MeasureTheory Set Metric
open AnalysisFormalization.A02.FrequencySplit (E)
open AnalysisFormalization.A03 (compactKernelAction)
open scoped Topology

/-- Restrict integration to the compact support and use uniform convergence
there as the parameter approaches a point within the given set. -/
theorem kernelAction_continuousOn (V U : Set E) (K : E → E → ℂ)
    (reg : ContinuousOn (uncurry K) (V ×ˢ U)) (u : SchwartzMap E ℂ)
    (cu : HasCompactSupport (u : E → ℂ)) (hu : tsupport (u : E → ℂ) ⊆ U) :
    ContinuousOn (compactKernelAction K u) V := by
  let T := tsupport (u : E → ℂ)
  let f (x y : E) := K x y * u y
  have hT : IsCompact T := cu
  have hf : ContinuousOn (uncurry f) (V ×ˢ T) :=
    (reg.mono (Set.prod_mono_right hu)).mul (u.continuous.comp continuous_snd).continuousOn
  have inside (x : E) (hx : x ∈ V) : IntegrableOn (f x) T volume := by
    have c : ContinuousOn (f x) T := hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨hx, hy⟩)
    exact c.integrableOn_compact hT
  have action (x : E) : compactKernelAction K u x = ∫ y in T, f x y := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have h : u y = 0 := image_eq_zero_of_notMem_tsupport hy
    exact (congrArg (K x y * ·) h).trans (mul_zero _)
  intro x hx
  refine Metric.continuousWithinAt_iff'.mpr fun ε hε => ?_
  obtain ⟨d, hd, small⟩ := exists_pos_mul_lt hε (volume.real T)
  obtain ⟨W, hW, diff⟩ : ∃ W ∈ 𝓝[V] x, ∀ z ∈ W, ∀ y ∈ T, dist (f z y) (f x y) < d :=
    hT.mem_uniformity_of_prod hf hx (dist_mem_uniformity hd)
  filter_upwards [hW, self_mem_nhdsWithin] with z hz hzV
  rw [dist_eq_norm, action z, action x, ← integral_sub (inside z hzV) (inside x hx)]
  rw [mul_comm] at small
  exact lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const hT.measure_lt_top
    (fun y hy => by simpa only [dist_eq_norm] using (diff z hz y hy).le)) small

/-- A kernel continuous off the diagonal gives a continuous action
outside the support of the input. -/
theorem kernelOff_continuousOn (Ω : Set E) (K : E → E → ℂ)
    (reg : ContinuousOn (uncurry K) (offDiagonal Ω)) (u : SchwartzMap E ℂ)
    (cu : HasCompactSupport (u : E → ℂ)) (hu : tsupport (u : E → ℂ) ⊆ Ω) :
    ContinuousOn (compactKernelAction K u) (Ω \ tsupport (u : E → ℂ)) := by
  refine kernelAction_continuousOn _ (tsupport (u : E → ℂ)) K (reg.mono ?_) u cu (Subset.refl _)
  intro z hz
  exact ⟨hz.1.1, hu hz.2, fun eq => hz.1.2 (eq.symm ▸ hz.2)⟩

end AnalysisFormalization.QuantitativeFreezing.Localization

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
namespace AnalysisFormalization.QuantitativeFreezing.Localization
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.QuantitativeFreezing.ChartModel
open AnalysisFormalization.P01 (exists_projectedChartCutoff)
open scoped ContDiff NNReal Topology FourierTransform

private theorem profile_joint (A : E → E → E → ℂ) (Rx Ry : ℝ)
    (h : CompactRadianTwoPointOrderOne A Rx Ry) :
    Continuous (fun z : E × E =>
      radianSchwartzAmplitudeProfile (compactRadianTwoPointSlice A Rx Ry h)
        z.1 z.2 (tau • z.2)) := by
  let Φ (z : E × E) : E × RadianParameter := (z.2,z.1,tau • z.2)
  have cΦ : Continuous Φ := continuous_snd.prodMk
    (continuous_fst.prodMk (continuous_snd.const_smul tau))
  have cont := (compact_radian_parameter_profile_joint_smooth A Rx Ry h).continuous.comp cΦ
  simpa only [Function.comp_def,Φ,compactRadianParameterProfile] using cont

/-- One common integrable majorant and one continuous extension for the physical
frequency integrand near any prescribed compact set of output points. The
Schwartz input itself serves as the second window. -/
theorem chartIntegrand_localModel (U : Set E) (op : IsOpen U) (F : E → E → E → ℂ)
    (sm : ContDiffOn ℝ ∞ (fun z : E × E × E => F z.1 z.2.1 z.2.2) (U ×ˢ U ×ˢ univ))
    (est : ChartOrderOne U F) (u : SchwartzMap E ℂ)
    (cu : HasCompactSupport (u : E → ℂ)) (hu : tsupport (u : E → ℂ) ⊆ U)
    (K : Set E) (cK : IsCompact K) (hK : K ⊆ U) :
    ∃ (g : E → E → ℂ) (w : E → ℝ), Continuous (uncurry g) ∧ Integrable w volume ∧
      (∀ x ξ, ‖g x ξ‖ ≤ w ξ) ∧ ∀ x ∈ K, chartIntegrand F u =ᶠ[𝓝 x] g := by
  obtain ⟨η,dη,cη,sη,V,oV,hV,_,one⟩ := exists_projectedChartCutoff cK op hK
  have cp : HasCompactSupport (fun x : E => (η x : ℂ)) := cη.comp_left Complex.ofReal_zero
  let p := cp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp dη)
  have hp : tsupport (p : E → ℂ) ⊆ U := by
    refine Subset.trans (show tsupport (p : E → ℂ) ⊆ tsupport η from ?_) sη
    apply closure_mono
    intro y hy hz
    exact hy ((congrArg Complex.ofReal hz).trans Complex.ofReal_zero)
  let A (x y ξ : E) := p x * u y * F x y ξ
  obtain ⟨hsm,hest,_⟩ := windowOrder U op p u cp cu hp hu F sm est
  obtain ⟨Rx,hx⟩ := cp.isCompact.isBounded.subset_closedBall (0 : E)
  obtain ⟨Ry,hy⟩ := cu.isCompact.isBounded.subset_closedBall (0 : E)
  have h : CompactRadianTwoPointOrderOne A Rx Ry := by
    refine ⟨hsm,?_,?_,orderOneInputDeriv_of_scaledAmplitudeBudget hsm ?_⟩
    · intro x y ξ nx
      have zero : p x = 0 := image_eq_zero_of_notMem_tsupport (fun he => nx (hx he))
      simp [A,zero]
    · intro x y ξ ny
      have zero : u y = 0 := image_eq_zero_of_notMem_tsupport (fun he => ny (hy he))
      simp [A,zero]
    · intro k
      obtain ⟨M,bound⟩ := hest.finite k
      exact ⟨_, scaled_amplitude_budget_of_partials A hsm k M bound⟩
  let S := compactRadianTwoPointSlice A Rx Ry h
  let T := radianSchwartzAmplitudeProfile S
  obtain ⟨w,hw⟩ := exists_radian_amplitude_fourier_bounds S
    (compact_radian_two_point_slice_order_one A Rx Ry h)
    (compact_radian_two_point_profile_measurable A Rx Ry h)
  let g (x ξ : E) := patchFourierPhase ξ x * T x ξ (tau • ξ)
  refine ⟨g,fun ξ => w ξ * (1+tau*‖ξ‖),?_,hw.momentOne,?_,?_⟩
  · have swap : Continuous (fun z : E × E => (z.2,z.1)) := continuous_snd.prodMk continuous_fst
    have phase : Continuous (fun z : E × E => patchFourierPhase z.2 z.1) := by
      simpa only [Function.comp_def] using patch_fourier_phase_continuous.comp swap
    change Continuous (fun z : E × E => patchFourierPhase z.2 z.1 * T z.1 z.2 (tau • z.2))
    exact phase.mul (profile_joint A Rx Ry h)
  · intro x ξ
    rw [show g x ξ = patchFourierPhase ξ x * T x ξ (tau • ξ) from rfl,
      norm_mul,patch_fourier_phase_norm,one_mul]
    have b := hw.valueBound x ξ (tau • ξ)
    rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ tau from mul_nonneg (by norm_num) Real.pi_pos.le)] at b
    exact b
  · intro x hKx
    filter_upwards [oV.mem_nhds (hV hKx)] with z hz
    have pz : p z = 1 := (congrArg Complex.ofReal (one hz)).trans Complex.ofReal_one
    funext ξ
    unfold chartIntegrand g T radianSchwartzAmplitudeProfile
    rw [radian_fourier_phase_neg_integral]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    change _ = patchFourierPhase (-ξ) y * (p z * u y * F z y (tau • ξ))
    rw [pz,one_mul]
    ac_rfl

/-- Continuity in the output variable for the uncut physical action on
compact chart inputs follows directly by dominated convergence. -/
theorem chartIntegral_continuousOn (U : Set E) (op : IsOpen U) (F : E → E → E → ℂ)
    (sm : ContDiffOn ℝ ∞ (fun z : E × E × E => F z.1 z.2.1 z.2.2) (U ×ˢ U ×ˢ univ))
    (est : ChartOrderOne U F) (u : SchwartzMap E ℂ)
    (cu : HasCompactSupport (u : E → ℂ)) (hu : tsupport (u : E → ℂ) ⊆ U) :
    ContinuousOn (chartIntegral F u) U := by
  intro x hx
  obtain ⟨g,w,cg,wi,bd,same⟩ := chartIntegrand_localModel U op F sm est u cu hu
    {x} isCompact_singleton (singleton_subset_iff.mpr hx)
  have gm (z : E) : AEStronglyMeasurable (g z) volume :=
    (show Continuous (g z) from cg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have gc (ξ : E) : Continuous (fun z => g z ξ) :=
    cg.comp (continuous_id.prodMk continuous_const)
  have c : Continuous (fun z => ∫ ξ, g z ξ) :=
    continuous_of_dominated gm (fun z => Eventually.of_forall (bd z)) wi (Eventually.of_forall gc)
  apply ContinuousAt.continuousWithinAt
  apply c.continuousAt.congr_of_eventuallyEq
  filter_upwards [same x (mem_singleton x)] with z hz
  unfold chartIntegral
  rw [hz]

end AnalysisFormalization.QuantitativeFreezing.Localization

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
namespace AnalysisFormalization.QuantitativeFreezing.Localization
open AnalysisFormalization.QuantitativeFreezing.ChartModel
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open scoped ContDiff NNReal ENNReal Topology ComplexConjugate

variable {Ω : Set E} {a : E → E → ℝ} {B : ChartOp} {c : E}
  {P : DiagonalPatch} {p q : SchwartzMap E ℂ} {G : E → E → ℂ}

private theorem pairSmooth (p q : SchwartzMap E ℂ) :
    ContDiff ℝ 1 (fun z : E × E => p z.1 * q z.2) :=
  ((p.smooth _).comp contDiff_fst).mul ((q.smooth _).comp contDiff_snd)

private theorem vanishLeft {x : E × E} (h : x.1 ∉ tsupport (p : E → ℂ)) :
    (fun z : E × E => p z.1) =ᶠ[𝓝 x] fun _ => 0 :=
  (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto continuous_fst.continuousAt

/-- Extension by zero only uses the projections of the two supports. -/
theorem closeRegular (patch : ValidPatch Ω a B c P) (pair : WindowPair P.U p q) :
    ContDiff ℝ 1 (uncurry (closePart P p q)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hx : z.1 ∈ tsupport (p : E → ℂ)
  · by_cases hy : z.2 ∈ tsupport (q : E → ℂ)
    · have h : ContDiffAt ℝ 1 (uncurry P.kernel) z :=
        patch.regular.contDiffAt ((patch.op.prod patch.op).mem_nhds ⟨pair.hp hx,pair.hq hy⟩)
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
theorem awayRegular (hΩ : IsOpen Ω) (off : SeparatedKernel Ω B G) (pair : WindowPair P.U p q) :
    ContDiffOn ℝ 1 (uncurry (awayPart G p q)) (Ω ×ˢ Ω) := by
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
  · have sm : ContDiffAt ℝ 1 (uncurry G) z :=
      off.regular.contDiffAt ((separatedOpen hΩ).mem_nhds ⟨hz.1,hz.2,heq⟩)
    have f : ContDiff ℝ 1 (fun t : E × E => p t.1 * (1-q t.2)) :=
      ((p.smooth _).comp contDiff_fst).mul (contDiff_const.sub ((q.smooth _).comp contDiff_snd))
    exact f.contDiffAt.mul sm

end AnalysisFormalization.QuantitativeFreezing.Localization

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
namespace AnalysisFormalization.QuantitativeFreezing.Localization
open AnalysisFormalization.QuantitativeFreezing.ChartModel
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open scoped ContDiff NNReal ENNReal Topology ComplexConjugate

variable {Ω D : Set E} {a : E → E → ℝ} {B : ChartOp} {c : E}
  {P : DiagonalPatch} {p q : SchwartzMap E ℂ} {G : E → E → ℂ}

theorem compactInputIntegrable (comp : IsCompact D) (u : SchwartzMap E ℂ)
    (hu : tsupport (u : E → ℂ) ⊆ D) {f : E → ℂ} (fc : ContinuousOn f D) :
    Integrable (fun y => f y * u y) volume := by
  have eq : (fun y => f y * u y) = D.indicator (fun y => f y * u y) := by
    funext y
    by_cases hy : y ∈ D
    · rw [indicator_of_mem hy]
    · have zero : u y = 0 := image_eq_zero_of_notMem_tsupport (fun z => hy (hu z))
      rw [indicator_of_notMem hy,zero,mul_zero]
  rw [eq]
  exact (integrable_indicator_iff comp.measurableSet).mpr
    ((fc.mul u.continuous.continuousOn).integrableOn_compact comp)

theorem kernelIntegrable (comp : IsCompact D) (inside : D ⊆ Ω)
    (u : SchwartzMap E ℂ) (hu : tsupport (u : E → ℂ) ⊆ D)
    {K : E → E → ℂ} (reg : ContDiffOn ℝ 1 (uncurry K) (Ω ×ˢ Ω))
    {x : E} (hx : x ∈ Ω) : Integrable (fun y => K x y * u y) volume :=
  compactInputIntegrable comp u hu (reg.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx,inside hy⟩))

private theorem wave_eq (P : DiagonalPatch) (p q u : SchwartzMap E ℂ) (x : E) :
    chartIntegral (wave P p q) u x = p x * chartIntegral P.amp (energyProduct q u) x := by
  unfold chartIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold chartIntegrand
  rw [mul_left_comm (p x) (patchFourierPhase ξ x), ← integral_const_mul (p x)]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [wave,energyProduct_apply]
  ring

private theorem close_eq (P : DiagonalPatch) (p q u : SchwartzMap E ℂ) (x : E) :
    compactKernelAction (closePart P p q) u x =
      p x * compactKernelAction P.kernel (energyProduct q u) x := by
  unfold compactKernelAction
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [closePart,energyProduct_apply]
  ring

private theorem away_eq (G : E → E → ℂ) (p q u : SchwartzMap E ℂ) (x : E) :
    compactKernelAction (awayPart G p q) u x =
      p x * compactKernelAction G (u - energyProduct q u) x := by
  unfold compactKernelAction
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  change p x * (1-q y) * G x y * u y = p x * (G x y * (u y - q y * u y))
  ring

theorem pieceAction (hΩ : IsOpen Ω) (comp : IsCompact D) (inside : D ⊆ Ω)
    (patch : ValidPatch Ω a B c P) (off : SeparatedKernel Ω B G) (pair : WindowPair P.U p q)
    (u : SchwartzMap E ℂ) (hu : tsupport (u : E → ℂ) ⊆ D) (x : E) (hx : x ∈ D) :
    p x * B u x =
      chartIntegral (wave P p q) u x + compactKernelAction (remnant P G p q) u x := by
  have splitKernel : compactKernelAction (remnant P G p q) u x =
      compactKernelAction (closePart P p q) u x + compactKernelAction (awayPart G p q) u x := by
    simp only [compactKernelAction,remnant,add_mul]
    exact integral_add (kernelIntegrable comp inside u hu
      (closeRegular patch pair).contDiffOn (inside hx))
      (kernelIntegrable comp inside u hu (awayRegular (P:=P) hΩ off pair) (inside hx))
  rw [splitKernel,wave_eq,close_eq,away_eq]
  by_cases hp : x ∈ tsupport (p : E → ℂ)
  · let v := energyProduct q u
    let w := u - v
    have vin : tsupport (v : E → ℂ) ⊆ P.U := tsupport_mul_subset_left.trans pair.hq
    have vc : HasCompactSupport (v : E → ℂ) := pair.cq.mul_right
    have sub : tsupport (w : E → ℂ) ⊆ D := by
      apply (closure_mono ?_).trans hu
      intro y hy
      change u y - q y * u y ≠ 0 at hy
      change u y ≠ 0
      intro h
      simp [h] at hy
    have wc : HasCompactSupport (w : E → ℂ) := comp.of_isClosed_subset (isClosed_tsupport _) sub
    have zero : x ∉ tsupport (w : E → ℂ) := by
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [pair.one x hp] with y hy
      change u y - q y * u y = 0
      simp [hy]
    have eq : B u x = B v x + B w x := by
      have step := off.add v w vc wc (vin.trans patch.inside) (sub.trans inside) x (inside hx)
      rwa [show v+w = u from add_sub_cancel _ _] at step
    rw [eq,patch.action v vc vin x (pair.hp hp),off.action w wc (sub.trans inside) x (inside hx) zero]
    dsimp only [w,v]
    simp only [mul_add,add_assoc]
  · have he : p x = 0 := image_eq_zero_of_notMem_tsupport hp
    simp [he]

end AnalysisFormalization.QuantitativeFreezing.Localization

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
namespace AnalysisFormalization.QuantitativeFreezing.Localization
open AnalysisFormalization.QuantitativeFreezing.ChartModel
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open scoped ContDiff NNReal ENNReal Topology ComplexConjugate

/-- Distributional equality on compact real test functions. The outputs
may be complex. Only the indicated open set is tested. -/
def WeakOn (U : Set E) (f g : E → ℂ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∫ x : E, φ x • f x) = ∫ x : E, φ x • g x

theorem pairingIntegrable {U : Set E} {f : E → ℂ} (fc : ContinuousOn f U)
    {φ : E → ℝ} (sm : ContDiff ℝ ∞ φ) (cp : HasCompactSupport φ) (sub : tsupport φ ⊆ U) :
    Integrable (fun x => φ x • f x) volume := by
  have eq : (fun x => φ x • f x) = (tsupport φ).indicator (fun x => φ x • f x) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport hx, zero_smul]
  rw [eq]
  exact (integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr
    ((sm.continuous.continuousOn.smul (fc.mono sub)).integrableOn_compact cp)

theorem weakOn_iff {U : Set E} (op : IsOpen U) {f g : E → ℂ}
    (fc : ContinuousOn f U) (gc : ContinuousOn g U) : WeakOn U f g ↔ EqOn f g U := by
  constructor
  · intro weak
    have ae : ∀ᵐ x ∂(volume : Measure E), x ∈ U → (f-g) x = 0 := by
      apply op.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((fc.sub gc).locallyIntegrableOn op.measurableSet)
      intro φ sm cp sub
      simp only [Pi.sub_apply,smul_sub]
      rw [integral_sub (pairingIntegrable fc sm cp sub) (pairingIntegrable gc sm cp sub),
        weak φ sm cp sub,sub_self]
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) _ op fc gc
    rw [Filter.EventuallyEq,ae_restrict_iff' op.measurableSet]
    filter_upwards [ae] with x hx
    exact fun h => sub_eq_zero.mp (hx h)
  · intro eq φ _ _ sub
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · rw [eq (sub hx)]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,zero_smul]

end AnalysisFormalization.QuantitativeFreezing.Localization

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
namespace AnalysisFormalization.QuantitativeFreezing.Localization
open AnalysisFormalization.QuantitativeFreezing.ChartModel
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open scoped ContDiff NNReal ENNReal Topology ComplexConjugate

variable {I : Type} {Ω D : Set E}

/-- No exchange of order of integration. The finite sum is first distributed
in the physical variable, and only afterwards in frequency. -/
theorem aggregateIntegral (s : Finset I) (F : I → E → E → E → ℂ)
    (sm : ∀ i ∈ s, ContDiff ℝ ∞ (fun z : E × E × E => F i z.1 z.2.1 z.2.2))
    (est : ∀ i ∈ s, AmplitudePartialEstimates (F i))
    (comp : IsCompact D) (u : SchwartzMap E ℂ) (hu : tsupport (u : E → ℂ) ⊆ D) (x : E) :
    let A := fun x y ξ => ∑ i ∈ s, F i x y ξ
    Integrable (chartIntegrand A u x) volume ∧
    chartIntegral A u x = ∑ i ∈ s, chartIntegral (F i) u x := by
  intro A
  have uc : HasCompactSupport (u : E → ℂ) := comp.of_isClosed_subset (isClosed_tsupport _) hu
  have outer (i) (hi : i ∈ s) := chartAbsolute _ (sm i hi) (est i hi) u uc x
  have eq : chartIntegrand A u x = fun ξ => ∑ i ∈ s, chartIntegrand (F i) u x ξ := by
    funext ξ
    let f (i : I) (y : E) := patchFourierPhase (-ξ) y * F i x y (tau • ξ) * u y
    have inner (i) (hi : i ∈ s) : Integrable (f i) volume := by
      have reg : Continuous (fun y : E => F i x y (tau • ξ)) :=
        (sm i hi).continuous.comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      exact compactInputIntegrable comp u hu
        ((radian_amplitude_phase_base_continuous (-ξ)).mul reg).continuousOn
    unfold chartIntegrand
    simp only [A,Finset.mul_sum,Finset.sum_mul]
    rw [integral_finsetSum s inner,Finset.mul_sum]
  rw [show chartIntegral A u x = ∫ ξ, chartIntegrand A u x ξ from rfl,eq]
  exact ⟨integrable_finsetSum s outer, integral_finsetSum s outer⟩

theorem aggregateKernel (s : Finset I) (K : I → E → E → ℂ)
    (reg : ∀ i ∈ s, ContDiffOn ℝ 1 (uncurry (K i)) (Ω ×ˢ Ω))
    (comp : IsCompact D) (inside : D ⊆ Ω)
    (u : SchwartzMap E ℂ) (hu : tsupport (u : E → ℂ) ⊆ D) (x : E) (hx : x ∈ D) :
    compactKernelAction (fun x y => ∑ i ∈ s, K i x y) u x =
      ∑ i ∈ s, compactKernelAction (K i) u x := by
  simp only [compactKernelAction,Finset.sum_mul]
  exact integral_finsetSum s fun i hi => kernelIntegrable comp inside u hu (reg i hi) (inside hx)

theorem assembleAction (s : Finset I) (F : I → E → E → E → ℂ) (K : I → E → E → ℂ)
    (B : ChartOp) (p : I → SchwartzMap E ℂ)
    (sm : ∀ i ∈ s, ContDiff ℝ ∞ (fun z : E × E × E => F i z.1 z.2.1 z.2.2))
    (est : ∀ i ∈ s, AmplitudePartialEstimates (F i))
    (reg : ∀ i ∈ s, ContDiffOn ℝ 1 (uncurry (K i)) (Ω ×ˢ Ω))
    (comp : IsCompact D) (inside : D ⊆ Ω)
    (u : SchwartzMap E ℂ) (hu : tsupport (u : E → ℂ) ⊆ D) (x : E) (hx : x ∈ D)
    (one : ∑ i ∈ s, p i x = 1)
    (acts : ∀ i ∈ s, p i x * B u x = chartIntegral (F i) u x + compactKernelAction (K i) u x) :
    B u x = chartIntegral (fun x y ξ => ∑ i ∈ s, F i x y ξ) u x +
      compactKernelAction (fun x y => ∑ i ∈ s, K i x y) u x := by
  rw [(aggregateIntegral s F sm est comp u hu x).2,aggregateKernel s K reg comp inside u hu x hx,
    ← Finset.sum_add_distrib,← Finset.sum_congr rfl acts,← Finset.sum_mul,one,one_mul]

end AnalysisFormalization.QuantitativeFreezing.Localization

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
namespace AnalysisFormalization.QuantitativeFreezing.Localization
open AnalysisFormalization.QuantitativeFreezing.ChartModel
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open scoped ContDiff NNReal ENNReal Topology ComplexConjugate

/-- A bounded frequency regularization, with cycle frequencies as in the
accepted radian amplitude operator. -/
def GoodCutoffs (κ : ℕ → SchwartzMap E ℂ) : Prop :=
  (∀ n ξ, ‖κ n ξ‖ ≤ 1) ∧ ∀ ξ, Tendsto (fun n => κ n ξ) atTop (𝓝 1)

theorem goodDyadic : GoodCutoffs windowedWeylDyadicCutoff := by
  constructor
  · intro n ξ
    rw [windowedWeylDyadicCutoff_apply,Complex.norm_real]
    rw [dyadicWeylCutoff,Real.norm_of_nonneg (Microlocal.AngularDyadicKernel.radialCore_nonneg _)]
    exact Microlocal.AngularDyadicKernel.radialCore_le_one _
  · intro ξ
    apply tendsto_const_nhds.congr'
    filter_upwards [dyadic_weyl_cutoff_eventually_one ξ] with n hn
    rw [windowedWeylDyadicCutoff_apply,hn,Complex.ofReal_one]

end AnalysisFormalization.QuantitativeFreezing.Localization

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
namespace AnalysisFormalization.QuantitativeFreezing.Localization
open AnalysisFormalization.QuantitativeFreezing.ChartModel
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open scoped ContDiff NNReal ENNReal Topology ComplexConjugate

variable {Ω : Set E} {a : E → E → ℝ} {B : ChartOp} {c : E}
  {P : DiagonalPatch} {p q : SchwartzMap E ℂ}

theorem errorData (patch : ValidPatch Ω a B c P) (pair : WindowPair P.U p q)
    (sa : ContDiffOn ℝ ∞ (uncurry a) (Ω ×ˢ {ξ : E | ξ ≠ 0}))
    (H : ℝ) (le : P.threshold ≤ H) :
    ContDiffOn ℝ ∞ (uncurry (principalError P a p)) (univ ×ˢ {ξ | H < ‖ξ‖}) ∧
    ChartTail univ H (principalError P a p) := by
  let s (x ξ : E) := P.amp x x ξ - (a x ξ : ℂ)
  have sm : ContDiffOn ℝ ∞ (uncurry s) (P.U ×ˢ {ξ | H < ‖ξ‖}) := by
    have diag : ContDiffOn ℝ ∞ (fun z : E × E => P.amp z.1 z.1 z.2)
        (P.U ×ˢ {ξ | H < ‖ξ‖}) :=
      patch.smooth.comp (contDiffOn_fst.prodMk (contDiffOn_fst.prodMk contDiffOn_snd))
        (fun _ hz => ⟨hz.1,hz.1,mem_univ _⟩)
    have sub : P.U ×ˢ {ξ | H < ‖ξ‖} ⊆ Ω ×ˢ {ξ : E | ξ ≠ 0} := by
      intro z hz
      have pos : 0 < ‖z.2‖ := (zero_lt_one.trans_le (patch.high.trans le)).trans hz.2
      exact ⟨patch.inside hz.1,norm_pos_iff.mp pos⟩
    exact diag.sub (Complex.ofRealCLM.contDiff.comp_contDiffOn (sa.mono sub))
  have tail : ChartTail P.U H s := by
    intro n m
    obtain ⟨C,bd⟩ := patch.tail n m
    exact ⟨C,fun x hx ξ high => bd x hx ξ (le.trans_lt high)⟩
  exact ⟨windowTailSmooth P.U patch.op p pair.cp pair.hp H s sm,
    windowTail P.U patch.op p pair.cp pair.hp H s sm tail⟩

theorem sumError {I : Type} (s : Finset I) (P : I → DiagonalPatch)
    (p q : I → SchwartzMap E ℂ) (pair : ∀ i ∈ s, WindowPair (P i).U (p i) (q i))
    (a : E → E → ℝ) (x : E) (one : (fun y => ∑ i ∈ s, p i y) =ᶠ[𝓝 x] fun _ => 1) :
    (fun y ξ => (∑ i ∈ s, wave (P i) (p i) (q i) y y ξ) - (a y ξ : ℂ)) =ᶠ[𝓝 x]
      (fun y ξ => ∑ i ∈ s, principalError (P i) a (p i) y ξ) := by
  filter_upwards [one] with y hy
  funext ξ
  change ∑ i ∈ s, p i y = 1 at hy
  rw [Finset.sum_congr rfl (fun i hi => diagonalIdentity (pair i hi) a y ξ),
    Finset.sum_sub_distrib, ← Finset.sum_mul, hy, one_mul]

end AnalysisFormalization.QuantitativeFreezing.Localization

end
