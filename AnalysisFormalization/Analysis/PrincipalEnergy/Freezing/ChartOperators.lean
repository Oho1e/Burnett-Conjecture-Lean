module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.CutoffSquaredPrincipalSymbol
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.DirectionalFreezingJetBounds
public import AnalysisFormalization.Analysis.TransportWard.Weyl.WindowedWeylLeftAction

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4500
namespace AnalysisFormalization.QuantitativeFreezing.ChartModel
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.A02.FrequencySplit.CMBilinearDual (schwartzBump schwartzBump_apply)
open AnalysisFormalization.Analysis.FirstOrderDyadic
open scoped ContDiff ENNReal NNReal Topology FourierTransform

/-- Physical chart formula before either spatial or frequency localization.
The inner integral is in the input variable. The outer frequency uses cycles. -/
def chartIntegrand (A : E → E → E → ℂ) (u : SchwartzMap E ℂ) (x ξ : E) : ℂ :=
  patchFourierPhase ξ x * ∫ y : E, patchFourierPhase (-ξ) y * A x y (tau • ξ) * u y

def chartIntegral (A : E → E → E → ℂ) (u : SchwartzMap E ℂ) (x : E) : ℂ :=
  ∫ ξ, chartIntegrand A u x ξ

def windowPrincipal (ψ : ContDiffBump (0 : E)) (a : E → E → ℝ) (x ξ : E) : ℝ :=
  ψ x ^ 2 * a x ξ

/-- Chart data for the raw operator on test functions. The amplitude and
kernel need no base support. The action is only specified on the chart
ball and only on inputs supported there. -/
structure ChartAmplitudeData (ψ : ContDiffBump (0 : E)) (H : ℝ)
    (A : E → E → E → ℂ) (a : E → E → ℝ) (K : E → E → ℂ)
    (B : SchwartzMap E ℂ → SchwartzMap E ℂ) : Prop where
  smooth : ContDiff ℝ ∞ (fun p : E × E × E => A p.1 p.2.1 p.2.2)
  estimates : AmplitudePartialEstimates A
  principalSmooth : ContDiffOn ℝ ∞ (uncurry a) radianPuncturedSymbolDomain
  tail : HighFrequencyTailCoordinateEstimates H (fun x ξ => A x x ξ - (a x ξ : ℂ))
  kernel : ContDiff ℝ 1 (uncurry K)
  action : ∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ closedBall (0 : E) ψ.rOut →
    ∀ x ∈ closedBall (0 : E) ψ.rOut, B u x = chartIntegral A u x + compactKernelAction K u x

private theorem fieldAmplitude (A : E → E → E → ℂ) (R : ℝ)
    (h : CompactRadianTwoPointOrderOne A R R) (u : SchwartzMap E ℂ) :
    CompactRadianTwoPointOrderOne (fun x y ξ => A x y ξ * u y) R R := by
  refine ⟨h.jointSmooth.mul (u.smooth'.comp (contDiff_fst.comp contDiff_snd)), ?_, ?_, ?_⟩
  · intro x y ξ hx
    rw [h.outputSupport x y ξ hx, zero_mul]
  · intro x y ξ hy
    rw [h.inputSupport x y ξ hy, zero_mul]
  · intro j
    choose C hp hc using h.orderOneInputDeriv
    let S (i : ℕ) := SchwartzMap.seminorm ℝ 0 (j-i) u
    let L (i : ℕ) := (j.choose i : ℝ) * C i * S i
    have lpos (i : ℕ) : 0 ≤ L i :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp i)) (apply_nonneg _ _)
    refine ⟨∑ i ∈ Finset.range (j+1), L i, Finset.sum_nonneg fun i _ => lpos i, ?_⟩
    intro x y ξ
    have ay : ContDiff ℝ ∞ (fun z => A x z ξ) :=
      h.jointSmooth.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
    apply (norm_iteratedFDeriv_mul_le ay u.smooth' y (n := j) (by exact_mod_cast le_top)).trans
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hU : ‖iteratedFDeriv ℝ (j-i) (u : E → ℂ) y‖ ≤ S i :=
      u.norm_iteratedFDeriv_le_seminorm ℝ (j-i) y
    exact (mul_le_mul
      (mul_le_mul_of_nonneg_left (hc i x y ξ) (Nat.cast_nonneg (j.choose i))) hU
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hp i) (by positivity)))).trans_eq
      (by unfold L; ring)

private theorem absoluteDiagonal (F : E → E → E → ℂ) (w : E → ℝ)
    (hw : RadianAmplitudeFourierBounds F w) (x : E) :
    Integrable (fun ξ => patchFourierPhase ξ x * F x ξ (tau • ξ)) volume := by
  have arg : Continuous (fun ξ : E => (ξ,tau • ξ)) := continuous_id.prodMk (continuous_id.const_smul tau)
  have measurable : Measurable (fun ξ : E => F x ξ (tau • ξ)) :=
    (hw.profileMeasurable x).comp arg.measurable
  refine hw.momentOne.mono' (((radian_amplitude_phase_frequency_continuous x).measurable.mul
    measurable).aestronglyMeasurable) ?_
  filter_upwards with ξ
  rw [norm_mul, patch_fourier_phase_norm, one_mul]
  have b := hw.valueBound x ξ (tau • ξ)
  rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ tau from mul_nonneg (by norm_num) Real.pi_pos.le)] at b
  exact b

private theorem absoluteCompact (A : E → E → E → ℂ) (R : ℝ)
    (h : CompactRadianTwoPointOrderOne A R R) (u : SchwartzMap E ℂ) (x : E) :
    Integrable (chartIntegrand A u x) volume := by
  let C (x y ξ : E) := A x y ξ * u y
  have ch : CompactRadianTwoPointOrderOne C R R := fieldAmplitude A R h u
  let V := compactRadianTwoPointSlice C R R ch
  obtain ⟨w,hw⟩ := exists_radian_amplitude_fourier_bounds V
    (compact_radian_two_point_slice_order_one C R R ch) (compact_radian_two_point_profile_measurable C R R ch)
  let F := radianSchwartzAmplitudeProfile V
  have same : chartIntegrand A u x = fun ξ => patchFourierPhase ξ x * F x ξ (tau • ξ) := by
    funext ξ
    unfold chartIntegrand F radianSchwartzAmplitudeProfile
    rw [radian_fourier_phase_neg_integral]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    change _ = patchFourierPhase (-ξ) y * (A x y (tau • ξ) * u y)
    rw [mul_assoc]
  rw [same]
  exact absoluteDiagonal F w hw x

private theorem cutoffToPhysical (A : E → E → E → ℂ) (R : ℝ)
    (h : CompactRadianTwoPointOrderOne A R R)
    (κ : ℕ → SchwartzMap E ℂ) (kb : ∀ n ξ, ‖κ n ξ‖ ≤ 1)
    (kl : ∀ ξ, Tendsto (fun n => κ n ξ) atTop (𝓝 1))
    (u : SchwartzMap E ℂ) (x : E) :
    Tendsto (fun n => radianTwoPointCutoffAction A (κ n) u x) atTop
      (𝓝 (chartIntegral A u x)) := by
  let F := chartIntegrand A u x
  have hi : Integrable F volume := absoluteCompact A R h u x
  have same (n : ℕ) : radianTwoPointCutoffAction A (κ n) u x = ∫ ξ, κ n ξ * F ξ := by
    unfold radianTwoPointCutoffAction
    apply integral_congr_ae
    filter_upwards with ξ
    dsimp only [F, chartIntegrand]
    ac_rfl
  simp_rw [same]
  refine tendsto_integral_of_dominated_convergence (fun ξ => ‖F ξ‖)
    (fun n => (κ n).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable) hi.norm
    (fun n => Eventually.of_forall fun ξ => ?_) (Eventually.of_forall fun ξ => ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (kb n ξ)
  · simpa only [one_mul] using (kl ξ).mul_const (F ξ)

/-- On compact test functions the unwindowed integral is absolutely
convergent after integrating first in the input variable. -/
theorem chartAbsolute (A : E → E → E → ℂ)
    (sm : ContDiff ℝ ∞ (fun p : E × E × E => A p.1 p.2.1 p.2.2))
    (est : AmplitudePartialEstimates A) (u : SchwartzMap E ℂ)
    (hu : HasCompactSupport (u : E → ℂ)) (x : E) :
    Integrable (chartIntegrand A u x) volume := by
  let ψ := freezingWindow u hu ‖x‖
  have fix : ψ x = 1 := by
    exact (freezingWindow_plateau u hu ‖x‖ (Or.inr (by
      simp only [mem_closedBall,dist_zero_right,le_refl]))).self_of_nhds
  have same : chartIntegrand A u x = chartIntegrand (freezingWindowAmplitude ψ A) u x := by
    funext ξ
    unfold chartIntegrand
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    have absorb : (ψ y : ℂ) * u y = u y := freezingWindow_mul_outer u hu ‖x‖ y
    simp only [freezingWindowAmplitude,fix,Complex.ofReal_one,one_mul]
    calc
      _ = patchFourierPhase (-ξ) y * A x y (tau • ξ) * ((ψ y : ℂ) * u y) := by rw [absorb]
      _ = _ := by ac_rfl
  rw [same]
  exact absoluteCompact _ _ (window_amplitude_qualitative ψ A sm est).1 u x

private theorem canonicalCutoffs :
    (∀ n ξ, ‖windowedWeylDyadicCutoff n ξ‖ ≤ 1) ∧
    (∀ ξ, Tendsto (fun n => windowedWeylDyadicCutoff n ξ) atTop (𝓝 1)) := by
  constructor
  · intro n ξ
    rw [windowedWeylDyadicCutoff_apply,Complex.norm_real]
    rw [dyadicWeylCutoff,Real.norm_of_nonneg (Microlocal.AngularDyadicKernel.radialCore_nonneg _)]
    exact Microlocal.AngularDyadicKernel.radialCore_le_one _
  · intro ξ
    apply tendsto_const_nhds.congr'
    filter_upwards [dyadic_weyl_cutoff_eventually_one ξ] with n hn
    rw [windowedWeylDyadicCutoff_apply,hn,Complex.ofReal_one]

private theorem localPhysicalEq (ψ : ContDiffBump (0 : E)) (H : ℝ)
    (A : E → E → E → ℂ) (a : E → E → ℝ) (K : E → E → ℂ)
    (B : SchwartzMap E ℂ → SchwartzMap E ℂ) (h : ChartAmplitudeData ψ H A a K B)
    (u : SchwartzMap E ℂ) :
    sandwichedScalarTest (schwartzBump ψ) (fun w => (B w : E → ℂ)) u =
      chartIntegral (freezingWindowAmplitude ψ A) u + compactKernelAction (freezingWindowKernel ψ K) u := by
  let w := energyProduct (schwartzBump ψ) u
  have support : tsupport (w : E → ℂ) ⊆ closedBall (0 : E) ψ.rOut := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    by_contra outside
    have zy := ψ.zero_of_le_dist (le_of_lt (lt_of_not_ge outside))
    apply hy
    simp [w,energyProduct_apply,schwartzBump_apply,zy]
  have physical (x : E) :
      chartIntegral (freezingWindowAmplitude ψ A) u x = (ψ x : ℂ) * chartIntegral A w x := by
    have eq (ξ : E) : chartIntegrand (freezingWindowAmplitude ψ A) u x ξ =
        (ψ x : ℂ) * chartIntegrand A w x ξ := by
      unfold chartIntegrand
      rw [mul_left_comm (ψ x : ℂ),← integral_const_mul (ψ x : ℂ)]
      congr 1
      apply integral_congr_ae
      filter_upwards with y
      simp only [w,freezingWindowAmplitude,energyProduct_apply,schwartzBump_apply]
      ring
    unfold chartIntegral
    simp_rw [eq,integral_const_mul]
  rw [compactKernelAction_freezingWindowKernel]
  funext x
  change (ψ x : ℂ) * B w x = chartIntegral (freezingWindowAmplitude ψ A) u x +
    (ψ x : ℂ) * compactKernelAction K w x
  rw [physical,← mul_add]
  by_cases hx : x ∈ closedBall (0 : E) ψ.rOut
  · rw [h.action w support x hx]
  · simp [ψ.zero_of_le_dist (le_of_lt (lt_of_not_ge hx))]

private theorem reducedSmooth (A : E → E → E → ℂ) (R : ℝ)
    (h : CompactRadianTwoPointOrderOne A R R)
    (directional : RadianOrdinaryDirectionalAmplitudeBounds A) :
    ContDiff ℝ ∞ (uncurry (compactRadianReducedAmplitudeSymbol A R R h)) := by
  let J := compactRadianParameterProfile A R R h
  have rapid : RadianRapidJointProfiles J := compact_radian_parameter_profile_rapid_joint A R R
    (compact_radian_scaled_order_one_of_directional A R R h directional)
  have sm := (radian_shifted_profile_remainder_scaled_jet_bounds J rapid
    (exists_radian_phased_joint_profile_shift_scaled_bound J rapid)).1
  have d := compact_radian_amplitude_diagonal_smooth A R R h
  have eq : uncurry (compactRadianReducedAmplitudeSymbol A R R h) =
      (fun p : E × E => radianShiftedProfileRemainder J p.1 p.2 + A p.1 p.1 p.2) := by
    funext p
    apply sub_eq_iff_eq_add.mp
    exact compact_radian_two_point_shifted_profile_identity A R R h p.1 p.2
  rw [eq]
  exact sm.add d

private theorem windowTail (ψ : ContDiffBump (0 : E)) (H : ℝ) (hH : 1 ≤ H)
    (A : E → E → E → ℂ) (a : E → E → ℝ)
    (sm : ContDiff ℝ ∞ (fun p : E × E × E => A p.1 p.2.1 p.2.2))
    (ha : ContDiffOn ℝ ∞ (uncurry a) radianPuncturedSymbolDomain)
    (tail : HighFrequencyTailCoordinateEstimates H (fun x ξ => A x x ξ - (a x ξ : ℂ))) :
    RadianOrderZeroSymbolTail H (fun x ξ =>
      freezingWindowAmplitude ψ A x x ξ - (windowPrincipal ψ a x ξ : ℂ)) := by
  let f (x ξ : E) := A x x ξ - (a x ξ : ℂ)
  have hs : ContDiff ℝ ∞ (fun p : E × E => A p.1 p.1 p.2) :=
    sm.comp (contDiff_fst.prodMk (contDiff_fst.prodMk contDiff_snd))
  have fs (x ξ : E) (hi : H < ‖ξ‖) : ContDiffAt ℝ ∞ (uncurry f) (x,ξ) := by
    have ne : ξ ≠ 0 := norm_pos_iff.mp ((zero_lt_one.trans_le hH).trans hi)
    have op : IsOpen radianPuncturedSymbolDomain := isOpen_univ.prod isClosed_singleton.isOpen_compl
    exact hs.contDiffAt.sub ((Complex.ofRealCLM.contDiff.comp_contDiffOn ha).contDiffAt
      (op.mem_nhds ⟨mem_univ _,ne⟩))
  have eq : (fun x ξ => freezingWindowAmplitude ψ A x x ξ - (windowPrincipal ψ a x ξ : ℂ)) =
      (fun x ξ => (ψ x : ℂ) ^ 2 * f x ξ) := by
    funext x ξ
    simp only [freezingWindowAmplitude,windowPrincipal,Complex.ofReal_mul,Complex.ofReal_pow,f]
    ring
  rw [eq]
  intro n m
  choose C b using fun j => tail.toHighFrequencyTailEstimates j n
  let M := (Finset.range (m+1)).sup C
  have lower (j) (hj : j ≤ m) : HighFrequencyTailMixedBound H f j n M := by
    intro x ξ high
    apply (b j x ξ high).trans
    exact div_le_div_of_nonneg_right (by exact_mod_cast
      (Finset.le_sup (f := C) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))) (by positivity)
  have q := window_tail_mixed_bound ψ fs m m n le_rfl M lower
  refine ⟨(windowTailFactor ψ m * M : ℝ≥0),NNReal.coe_nonneg _,fun x ξ high => ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (q x ξ high)

private theorem orderZeroSum (r s : E → E → ℂ)
    (hr : RadianOrderZeroSymbolSeminorms r) (hs : RadianOrderZeroSymbolSeminorms s) :
    RadianOrderZeroSymbolSeminorms (fun x ξ => r x ξ + s x ξ) := by
  have jet (n : ℕ) (x ξ : E) : iteratedFDeriv ℝ n (fun q => r x q + s x q) ξ =
      iteratedFDeriv ℝ n (r x) ξ + iteratedFDeriv ℝ n (s x) ξ := by
    change iteratedFDeriv ℝ n (r x + s x) ξ = _
    exact iteratedFDeriv_add_apply
      (((contDiffOn_univ.mp (hr.jets.frequencySmooth x)).of_le
        (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).contDiffAt)
      (((contDiffOn_univ.mp (hs.jets.frequencySmooth x)).of_le
        (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).contDiffAt)
  refine ⟨⟨fun x => (hr.jets.frequencySmooth x).add (hs.jets.frequencySmooth x), ?_, ?_⟩, ?_⟩
  · intro n ξ hξ
    simp_rw [jet]
    exact (hr.jets.baseJetSmooth n ξ hξ).add (hs.jets.baseJetSmooth n ξ hξ)
  · intro n
    simp_rw [jet]
    exact (hr.jets.jointJetContinuous n).add (hs.jets.jointJetContinuous n)
  intro n m
  obtain ⟨C,c,hc⟩ := hr.estimate n m
  obtain ⟨D,d,hd⟩ := hs.estimate n m
  refine ⟨C+D,add_nonneg c d,fun x ξ => ?_⟩
  simp_rw [jet]
  let U (y : E) := iteratedFDeriv ℝ n (r y) ξ
  let V (y : E) := iteratedFDeriv ℝ n (s y) ξ
  have hu : ContDiff ℝ ∞ U := hr.jets.baseJetSmooth n ξ (mem_univ _)
  have hv : ContDiff ℝ ∞ V := hs.jets.baseJetSmooth n ξ (mem_univ _)
  change (1+‖ξ‖)^n * ‖iteratedFDeriv ℝ m (U+V) x‖ ≤ _
  rw [iteratedFDeriv_add_apply
    (hu.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).contDiffAt
    (hv.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).contDiffAt]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
    (by rw [mul_add]; exact add_le_add (hc x ξ) (hd x ξ))

private theorem correctedTail (H R : ℝ) (hH : 1 ≤ H)
    (b d : E → E → ℂ) (p : E → E → ℝ)
    (ds : ContDiff ℝ ∞ (uncurry d))
    (ps : ContDiffOn ℝ ∞ (fun q : E × E => (p q.1 q.2 : ℂ)) radianPuncturedSymbolDomain)
    (dsupp : ∀ x ξ, x ∉ closedBall (0:E) R → d x ξ = 0)
    (psupp : ∀ x ξ, x ∉ closedBall (0:E) R → p x ξ = 0)
    (rd : RadianOrderZeroSymbolSeminorms (fun x ξ => b x ξ - d x ξ))
    (dp : RadianOrderZeroSymbolTail H (fun x ξ => d x ξ - (p x ξ : ℂ))) :
    RadianOrderZeroSymbolTail H (fun x ξ => b x ξ - (p x ξ : ℂ)) := by
  let cut := radialFreezingInfraredCutoff
  obtain ⟨_,_,low,high⟩ := radialFreezingInfraredCutoff_spec
  have plateau : ∀ᶠ ξ in 𝓝 (0:E), fixedRadianProfile cut ξ = 1 := by
    filter_upwards [ball_mem_nhds (0:E) (by norm_num : (0:ℝ) < 1/2)] with ξ h
    exact low ξ (le_of_lt (by simpa only [mem_ball,dist_zero_right] using h))
  have out (ξ : E) (h : H < ‖ξ‖) := high ξ (hH.trans_lt h)
  have dp' := classical_full_left_symbol_remainder_order_zero d p R H ds ps dsupp psupp dp cut plateau out
  let t (x ξ : E) := b x ξ - (fixedInfraredSymbol cut 0 (p x) ξ : ℂ)
  have all : RadianOrderZeroSymbolSeminorms t := by
    simpa only [sub_add_sub_cancel,t] using orderZeroSum _ _ rd dp'
  intro n m
  obtain ⟨C,c,hc⟩ := all.estimate n m
  refine ⟨C,c,fun x ξ hξ => ?_⟩
  have same (y : E) : (fun η => b y η - (p y η : ℂ)) =ᶠ[𝓝 ξ] t y := by
    have op : IsOpen {q : E | H < ‖q‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [op.mem_nhds hξ] with η hη
    have eq : fixedRadianProfile cut η = 0 := out η hη
    have zero : fixedRadianProfile (0 : SchwartzMap E ℂ) η = 0 := by simp [fixedRadianProfile]
    simp only [t,fixedInfraredSymbol,eq,zero,sub_zero,one_mul,add_zero]
  have jets : (fun y => iteratedFDeriv ℝ n (fun η => b y η - (p y η : ℂ)) ξ) =
      fun y => iteratedFDeriv ℝ n (t y) ξ :=
    funext fun y => ((same y).iteratedFDeriv ℝ n).self_of_nhds
  rw [jets]
  exact hc x ξ

private theorem reducePhysical (A : E → E → E → ℂ) (R : ℝ)
    (h : CompactRadianTwoPointOrderOne A R R) (u : SchwartzMap E ℂ) :
    chartIntegral A u = radianLeftQuantization (compactRadianReducedAmplitudeSymbol A R R h) u := by
  funext x
  obtain ⟨kb,kl⟩ := canonicalCutoffs
  exact tendsto_nhds_unique (cutoffToPhysical A R h _ kb kl u x)
    (compact_radian_two_point_amplitude_cutoff_tendsto_left A R R h _ kb kl u x)

/-- A genuine left action after applying the same bump on both sides.
The principal coefficient is the square of the bump times the raw symbol. -/
theorem chartToLeft (ψ : ContDiffBump (0 : E)) (H : ℝ) (hH : 1 ≤ H)
    (A : E → E → E → ℂ) (a : E → E → ℝ) (K : E → E → ℂ)
    (B : SchwartzMap E ℂ → SchwartzMap E ℂ) (h : ChartAmplitudeData ψ H A a K B) :
    ∃ b : E → E → ℂ, ClassicalRadianLeftData b (windowPrincipal ψ a) ψ.rOut H ∧
      ∀ u, sandwichedScalarTest (schwartzBump ψ) (fun w => (B w : E → ℂ)) u =
        classicalLocalLeftAction b (freezingWindowKernel ψ K) u := by
  let F := freezingWindowAmplitude ψ A
  let d (x ξ : E) := F x x ξ
  let p := windowPrincipal ψ a
  obtain ⟨full,directions⟩ := window_amplitude_qualitative ψ A h.smooth h.estimates
  let b := compactRadianReducedAmplitudeSymbol F ψ.rOut ψ.rOut full
  have bs : ContDiff ℝ ∞ (uncurry b) := reducedSmooth F ψ.rOut full directions
  have ps : ContDiffOn ℝ ∞ (fun q : E × E => (p q.1 q.2 : ℂ)) radianPuncturedSymbolDomain :=
    cutoffSquaredPrincipal_puncturedSmooth (ψ.hasCompactSupport.toSchwartzMap ψ.contDiff) h.principalSmooth
  have psupp (x ξ : E) (hx : x ∉ closedBall (0:E) ψ.rOut) : p x ξ = 0 := by
    simp [p,windowPrincipal,ψ.zero_of_le_dist (le_of_lt (lt_of_not_ge hx))]
  have rd : RadianOrderZeroSymbolSeminorms (fun x ξ => b x ξ - d x ξ) :=
    compact_radian_two_point_left_diagonal_remainder_order_zero F ψ.rOut ψ.rOut
      (compact_radian_scaled_order_one_of_directional F ψ.rOut ψ.rOut full directions)
  have dp := windowTail ψ H hH A a h.smooth h.principalSmooth h.tail
  refine ⟨b,⟨bs,ps,compact_radian_two_point_amplitude_reduced_support F _ _ full,psupp,?_⟩,?_⟩
  · exact correctedTail H ψ.rOut hH b d p (compact_radian_amplitude_diagonal_smooth F _ _ full)
      ps (fun x ξ hx => full.outputSupport x x ξ hx) psupp rd dp
  · intro u
    rw [localPhysicalEq ψ H A a K B h u,reducePhysical _ _ full]
    rfl

end AnalysisFormalization.QuantitativeFreezing.ChartModel

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
namespace AnalysisFormalization.QuantitativeFreezing.ChartModel
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03
open AnalysisFormalization.A02.FrequencySplit.CMBilinearDual (schwartzBump schwartzBump_apply)
open scoped ContDiff Topology ComplexConjugate

/-- A chart operator only needs to take compact inputs to smooth local
outputs. The second, conditional conclusion transfers preservation of
reality by the skew test without a decay requirement on the raw output. -/
theorem extendChartOperator (ψ ρ : ContDiffBump (0:E))
    (middle : ψ.rOut ≤ ρ.rIn) (U : Set E) (op : IsOpen U)
    (inside : closedBall (0:E) ρ.rOut ⊆ U)
    (B : SchwartzMap E ℂ → E → ℂ)
    (sm : ∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ closedBall (0:E) ρ.rOut →
      ContDiffOn ℝ ∞ (B u) U) :
    ∃ B' : SchwartzMap E ℂ → SchwartzMap E ℂ,
      (∀ u x, B' u x = sandwichedScalarTest (schwartzBump ρ) B u x) ∧
      (∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ closedBall (0:E) ψ.rOut →
        ∀ x ∈ closedBall (0:E) ψ.rOut, B' u x = B u x) ∧
      ((∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ closedBall (0:E) ρ.rOut →
        (∀ x, conj (u x) = u x) → ∀ x ∈ U, conj ((-Complex.I) * B u x) = (-Complex.I) * B u x) →
        ∀ u : SchwartzMap E ℂ, (∀ x, conj (u x) = u x) →
        ∀ x, conj ((-Complex.I) * B' u x) = (-Complex.I) * B' u x) := by
  let w := schwartzBump ρ
  let g (u : SchwartzMap E ℂ) := energyProduct w u
  let F (u : SchwartzMap E ℂ) (x : E) := w x * B (g u) x
  have zero (x : E) (hx : x ∉ closedBall (0:E) ρ.rOut) : w x = 0 := by
    simp [w,schwartzBump_apply,ρ.zero_of_le_dist (le_of_lt (lt_of_not_ge hx))]
  have supp (u : SchwartzMap E ℂ) : tsupport (g u : E → ℂ) ⊆ closedBall (0:E) ρ.rOut := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    by_contra outside
    apply hy
    rw [show g u = energyProduct w u from rfl,energyProduct_apply,zero y outside,zero_mul]
  have fs (u : SchwartzMap E ℂ) : ContDiff ℝ ∞ (F u) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ closedBall (0:E) ρ.rOut
    · exact w.smooth'.contDiffAt.mul ((sm _ (supp u)).contDiffAt (op.mem_nhds (inside hx)))
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      exact (congrArg (fun z => z * B (g u) y) (zero y hy)).trans (zero_mul _)
  have compact (u : SchwartzMap E ℂ) : HasCompactSupport (F u) :=
    (show HasCompactSupport (w : E → ℂ) from
      ρ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  let B' (u : SchwartzMap E ℂ) := (compact u).toSchwartzMap (fs u)
  refine ⟨B',fun _ _ => rfl,?_,?_⟩
  · intro u hu x hx
    have one (y) (hy : y ∈ closedBall (0:E) ψ.rOut) : w y = 1 := by
      rw [show w = schwartzBump ρ from rfl,schwartzBump_apply,
        ρ.one_of_mem_closedBall (closedBall_subset_closedBall middle hy),Complex.ofReal_one]
    have input : g u = u := by
      ext y
      change energyProduct w u y = u y
      rw [energyProduct_apply]
      by_cases hy : y ∈ closedBall (0:E) ψ.rOut
      · rw [one y hy,one_mul]
      · have zu : u y = 0 := image_eq_zero_of_notMem_tsupport (fun z => hy (hu z))
        rw [zu,mul_zero]
    change w x * B (g u) x = B u x
    rw [one x hx,input,one_mul]
  · intro preserves u real x
    have rw' (y : E) : conj (w y) = w y := Complex.conj_ofReal (ρ y)
    have rg (y : E) : conj (g u y) = g u y := by
      simp only [g,energyProduct_apply,map_mul,rw',real]
    change conj ((-Complex.I) * (w x * B (g u) x)) = (-Complex.I) * (w x * B (g u) x)
    by_cases hx : x ∈ closedBall (0:E) ρ.rOut
    · rw [mul_left_comm (-Complex.I),map_mul,rw',preserves _ (supp u) rg x (inside hx)]
    · simp [zero x hx]

end AnalysisFormalization.QuantitativeFreezing.ChartModel

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
namespace AnalysisFormalization.QuantitativeFreezing.ChartModel
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03
open AnalysisFormalization.A02.FrequencySplit.CMBilinearDual (schwartzBump schwartzBump_apply)
open scoped ContDiff NNReal Topology BigOperators

/-- A coordinate derivative of the original amplitude on the chart costs
one inverse order for each frequency slot. No bound is imposed outside D. -/
def ChartOrderOne (D : Set E) (A : E → E → E → ℂ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ≥0, ∀ x ∈ D, ∀ y ∈ D, ∀ ξ : E, ∀ e : Fin k → AmplitudeAxis,
    (∏ i : Fin k, if (e i).1 = 2 then (1 + ‖ξ‖) else 1) *
      ‖iteratedFDeriv ℝ k (fun p : E × E × E => A p.1 p.2.1 p.2.2) (x,y,ξ)
        (fun i => amplitudeAxisVector (e i))‖ ≤ C * (1+‖ξ‖)

/-- The qualitative expansion of the raw amplitude diagonal on D.
The principal coefficient is only used on the open high frequency set. -/
def ChartTail (D : Set E) (H : ℝ) (s : E → E → ℂ) : Prop :=
  ∀ n m : ℕ, ∃ C : ℝ≥0, ∀ x ∈ D, ∀ ξ : E, H < ‖ξ‖ →
    (1+‖ξ‖)^n * ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (s y) ξ) x‖ ≤ C

private theorem chartOrderBound (D : Set E) (A : E → E → E → ℂ)
    (h : ChartOrderOne D A) (k : ℕ) :
    ∃ M : ℝ≥0, ∀ x ∈ D, ∀ y ∈ D, ∀ ξ : E,
      ‖iteratedFDeriv ℝ k (scaledAmplitude A x y ξ) 0‖ ≤ M * (1+‖ξ‖) := by
  obtain ⟨C,hc⟩ := h k
  refine ⟨12^k*C, fun x hx y hy ξ => ?_⟩
  push_cast
  rw [mul_assoc]
  apply amplitude_opNorm_le_of_axis_bounds
  intro e
  let w (i : Fin k) := if (e i).1 = 2 then (1+‖ξ‖) else 1
  let v (i : Fin k) := amplitudeAxisVector (e i)
  have factor (s : AmplitudeAxis) :
      amplitudeFrequencyScale (1+‖ξ‖) (amplitudeAxisVector s) =
        (if s.1 = 2 then (1+‖ξ‖) else 1) • amplitudeAxisVector s := by
    rcases s with ⟨b,j⟩
    fin_cases b <;> simp [amplitudeAxisVector]
  have e' : (fun i => amplitudeFrequencyScale (1+‖ξ‖) (v i)) = fun i => w i • v i :=
    funext fun i => factor (e i)
  let J := iteratedFDeriv ℝ k (fun p : E × E × E => A p.1 p.2.1 p.2.2) (x,y,ξ)
  rw [scaledAmplitude_iteratedFDeriv]
  change ‖J (fun i => amplitudeFrequencyScale (1+‖ξ‖) (v i))‖ ≤ _
  have pos (i) : 0 ≤ w i := by dsimp [w]; split <;> positivity
  rw [e',J.map_smul_univ w v,norm_smul,Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => pos i)]
  exact hc x hx y hy ξ e

private theorem cropEstimates (ρ : ContDiffBump (0 : E)) (A : E → E → E → ℂ)
    (sm : ContDiff ℝ ∞ (fun p : E × E × E => A p.1 p.2.1 p.2.2))
    (est : ChartOrderOne (closedBall 0 ρ.rOut) A) :
    AmplitudePartialEstimates (freezingWindowAmplitude ρ A) := by
  let w : SchwartzMap E ℝ := ρ.hasCompactSupport.toSchwartzMap ρ.contDiff
  let C := freezingWindowAmplitude ρ A
  choose M b using chartOrderBound _ A est
  intro α β ν
  let N := α.length + β.length + ν.length
  let L := (Finset.range (N+1)).sup M
  let F : ℝ≥0 := ⟨windowJetFactor w N ^ 2 * L,by positivity⟩
  suffices budget : AmplitudePartialBudget C N F from ⟨F,budget α β ν le_rfl⟩
  apply amplitude_partial_budget_of_scaled_jets C (freezingWindowAmplitude_smooth ρ A sm)
  intro k h x y ξ
  change ‖iteratedFDeriv ℝ k (scaledAmplitude C x y ξ) 0‖ ≤ _
  by_cases pair : x ∈ closedBall (0:E) ρ.rOut ∧ y ∈ closedBall (0:E) ρ.rOut
  · have jet (j : ℕ) (hj : j ≤ k) :
        ‖iteratedFDeriv ℝ j (scaledAmplitude A x y ξ) 0‖ ≤ (L : ℝ) * (1+‖ξ‖) := by
      apply (b j x pair.1 y pair.2 ξ).trans
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast
        (Finset.le_sup (f := M) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hj.trans h))))) (by positivity)
    apply (scaledAmplitude_window_jet_le w sm k x y ξ jet).trans
    change _ ≤ windowJetFactor w N ^ 2 * (L : ℝ) * (1+‖ξ‖)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (windowJetFactor_nonneg w k) (windowJetFactor_mono w h) 2) (by positivity)
  · let P (p : E × E × E) := (x + p.1, y + p.2.1)
    have cont : Continuous P := (continuous_const.add continuous_fst).prodMk
      (continuous_const.add (continuous_fst.comp continuous_snd))
    have outside : P 0 ∉ (closedBall (0:E) ρ.rOut ×ˢ closedBall (0:E) ρ.rOut) := by
      simpa [P] using pair
    have ev : scaledAmplitude C x y ξ =ᶠ[𝓝 0] (fun _ => (0 : ℂ)) := by
      filter_upwards [(cont.tendsto 0).eventually
        ((isClosed_closedBall.prod isClosed_closedBall).isOpen_compl.mem_nhds outside)] with p hp
      change ¬ (x+p.1 ∈ closedBall (0:E) ρ.rOut ∧ y+p.2.1 ∈ closedBall (0:E) ρ.rOut) at hp
      rcases not_and_or.mp hp with hx|hy
      · exact freezingWindowAmplitude_outputSupport ρ A _ _ _ hx
      · exact freezingWindowAmplitude_inputSupport ρ A _ _ _ hy
    rw [(ev.iteratedFDeriv ℝ k).self_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
    positivity

/-- Smooth base retraction into the chart, equal to the identity near
the smaller ball. Only raw local estimates will be used there. -/
def retract (σ : ContDiffBump (0 : E)) (x : E) := σ x • x

private theorem retractSmooth (σ : ContDiffBump (0 : E)) : ContDiff ℝ ∞ (retract σ) :=
  σ.contDiff.smul contDiff_id

private theorem retractRange (σ : ContDiffBump (0 : E)) (x : E) :
    retract σ x ∈ closedBall (0:E) σ.rOut := by
  by_cases hx : x ∈ closedBall (0:E) σ.rOut
  · simp only [mem_closedBall,dist_zero_right,retract,norm_smul, Real.norm_of_nonneg σ.nonneg] at *
    exact (mul_le_of_le_one_left (norm_nonneg x) σ.le_one).trans hx
  · have z := σ.zero_of_le_dist (le_of_lt (lt_of_not_ge hx))
    simp only [retract,z,zero_smul]
    exact mem_closedBall_self σ.rOut_pos.le

private theorem retractHere (ρ σ : ContDiffBump (0 : E)) (small : ρ.rOut < σ.rIn)
    (x : E) (hx : x ∈ closedBall (0:E) ρ.rOut) : retract σ =ᶠ[𝓝 x] id := by
  filter_upwards [σ.eventuallyEq_one_of_mem_ball (closedBall_subset_ball small hx)] with y hy
  change σ y = 1 at hy
  simp [retract,hy]

private theorem chartOrderRestrict (ρ σ : ContDiffBump (0 : E)) (small : ρ.rOut < σ.rIn)
    (A : E → E → E → ℂ) (est : ChartOrderOne (closedBall 0 ρ.rOut) A) :
    ChartOrderOne (closedBall 0 ρ.rOut) (fun x y ξ => A (retract σ x) (retract σ y) ξ) := by
  intro k
  obtain ⟨C,c⟩ := est k
  refine ⟨C,fun x hx y hy ξ e => ?_⟩
  have ev : (fun p : E × E × E => A (retract σ p.1) (retract σ p.2.1) p.2.2) =ᶠ[𝓝 (x,y,ξ)]
      (fun p : E × E × E => A p.1 p.2.1 p.2.2) := by
    have tx : Tendsto (fun p : E × E × E => p.1) (𝓝 (x,y,ξ)) (𝓝 x) := continuous_fst.tendsto _
    have ty : Tendsto (fun p : E × E × E => p.2.1) (𝓝 (x,y,ξ)) (𝓝 y) :=
      (continuous_fst.comp continuous_snd).tendsto _
    filter_upwards [tx.eventually (retractHere ρ σ small x hx),
      ty.eventually (retractHere ρ σ small y hy)] with p px py
    rw [px,py]
    rfl
  rw [(ev.iteratedFDeriv ℝ k).self_of_nhds]
  exact c x hx y hy ξ e

private theorem sliceAt {s : E → E → ℂ} {p : E × E}
    (hs : ContDiffAt ℝ ∞ (uncurry s) p) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun q : E × E => iteratedFDeriv ℝ n (s q.1) q.2) p := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E ℂ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp p hs
  | succ n ih =>
    let J (q : E × E) (ξ : E) := iteratedFDeriv ℝ n (s q.1) ξ
    have hJ : ContDiffAt ℝ ∞ (uncurry J) (p, p.2) :=
      ih.comp (p,p.2) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    have hd : ContDiffAt ℝ ∞ (fun q : E × E => fderiv ℝ (J q) q.2) p :=
      hJ.fderiv contDiffAt_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) ℂ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp p hd

private theorem cropTail (ρ : ContDiffBump (0 : E)) (H : ℝ) (s : E → E → ℂ)
    (sm : ∀ x ξ, H < ‖ξ‖ → ContDiffAt ℝ ∞ (uncurry s) (x,ξ))
    (tail : ChartTail (closedBall 0 ρ.rOut) H s) :
    RadianOrderZeroSymbolTail H (fun x ξ => (ρ x : ℂ)^2 * s x ξ) := by
  let w : SchwartzMap E ℝ := (ρ.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2)
    (by norm_num)).toSchwartzMap (ρ.contDiff.pow 2)
  intro n m
  choose D d using tail n
  let L (i : ℕ) := (m.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i w * D (m-i)
  have pos (i) : 0 ≤ L i :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) (D _).coe_nonneg
  have nonneg := Finset.sum_nonneg (s := Finset.range (m+1)) (fun i _ => pos i)
  refine ⟨∑ i ∈ Finset.range (m+1), L i,nonneg,fun x ξ high => ?_⟩
  let J (y : E) := iteratedFDeriv ℝ n (s y) ξ
  have smooth : ContDiff ℝ ∞ J := contDiff_iff_contDiffAt.mpr fun y =>
    (sliceAt (sm y ξ high) n).comp y (contDiffAt_id.prodMk contDiffAt_const)
  have pull : (fun y => iteratedFDeriv ℝ n (fun η => (ρ y : ℂ)^2 * s y η) ξ) =
      fun y => w y • J y := by
    funext y
    have hs : ContDiffAt ℝ n (s y) ξ :=
      ((sm y ξ high).comp ξ (contDiffAt_const.prodMk contDiffAt_id)).of_le (by exact_mod_cast le_top)
    rw [← Complex.ofReal_pow]
    exact iteratedFDeriv_const_smul_apply' (a := (ρ y)^2) hs
  rw [pull]
  by_cases hx : x ∈ closedBall (0:E) ρ.rOut
  · apply (mul_le_mul_of_nonneg_left
      (norm_iteratedFDeriv_smul_le w.smooth' smooth x (n := m) (by exact_mod_cast le_top))
      (by positivity : 0 ≤ (1+‖ξ‖)^n)).trans
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have wj := w.norm_iteratedFDeriv_le_seminorm ℝ i x
    have jj : (1+‖ξ‖)^n * ‖iteratedFDeriv ℝ (m-i) J x‖ ≤ D (m-i) := d (m-i) x hx ξ high
    rw [mul_left_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left wj (Nat.cast_nonneg _)) jj
      (by positivity) (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
  · have z : (fun y => w y • J y) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      change (ρ y)^2 • J y = 0
      simp [ρ.zero_of_le_dist (le_of_lt (lt_of_not_ge hy))]
    rw [(z.iteratedFDeriv ℝ m).self_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    exact nonneg

private theorem tailRestrict (ρ σ : ContDiffBump (0 : E)) (small : ρ.rOut < σ.rIn)
    (H : ℝ) (s : E → E → ℂ) (tail : ChartTail (closedBall 0 ρ.rOut) H s) :
    ChartTail (closedBall 0 ρ.rOut) H (fun x ξ => s (retract σ x) ξ) := by
  intro n m
  obtain ⟨D,d⟩ := tail n m
  refine ⟨D,fun x hx ξ high => ?_⟩
  have ev : (fun y => iteratedFDeriv ℝ n (s (retract σ y)) ξ) =ᶠ[𝓝 x]
      (fun y => iteratedFDeriv ℝ n (s y) ξ) := by
    filter_upwards [retractHere ρ σ small x hx] with y hy
    rw [hy]
    rfl
  rw [(ev.iteratedFDeriv ℝ m).self_of_nhds]
  exact d x hx ξ high

/-- The symbol class can be tested entirely on a chart, using two
intermediate balls. Only the innermost ball enters the action formula. -/
structure LocalChartData (ψ ρ σ : ContDiffBump (0 : E)) (H : ℝ)
    (A : E → E → E → ℂ) (a : E → E → ℝ) (K : E → E → ℂ)
    (B : SchwartzMap E ℂ → SchwartzMap E ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (fun p : E × E × E => A p.1 p.2.1 p.2.2)
    (closedBall (0:E) σ.rOut ×ˢ closedBall (0:E) σ.rOut ×ˢ univ)
  estimates : ChartOrderOne (closedBall 0 ρ.rOut) A
  principalSmooth : ContDiffOn ℝ ∞ (uncurry a) (closedBall (0:E) σ.rOut ×ˢ {ξ : E | ξ ≠ 0})
  tail : ChartTail (closedBall 0 ρ.rOut) H (fun x ξ => A x x ξ - (a x ξ : ℂ))
  kernel : ContDiffOn ℝ 1 (uncurry K) (closedBall (0:E) σ.rOut ×ˢ closedBall (0:E) σ.rOut)
  action : ∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ closedBall (0 : E) ψ.rOut →
    ∀ x ∈ closedBall (0 : E) ψ.rOut, B u x = chartIntegral A u x + compactKernelAction K u x

private theorem chartCoincide (R : ℝ) (A F : E → E → E → ℂ)
    (h : ∀ x ∈ closedBall (0:E) R, ∀ y ∈ closedBall (0:E) R, ∀ ξ, F x y ξ = A x y ξ)
    (u : SchwartzMap E ℂ) (hu : tsupport (u : E → ℂ) ⊆ closedBall (0:E) R)
    (x : E) (hx : x ∈ closedBall (0:E) R) :
    chartIntegrand F u x = chartIntegrand A u x := by
  funext ξ
  unfold chartIntegrand
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ closedBall (0:E) R
  · rw [h x hx y hy]
  · have zy : u y = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hy (hu ht))
    rw [zy,mul_zero,mul_zero]

private theorem tailSmooth (G : E → E → E → ℂ) (q : E → E → ℝ)
    (gs : ContDiff ℝ ∞ (fun z : E × E × E => G z.1 z.2.1 z.2.2))
    (qs : ContDiffOn ℝ ∞ (uncurry q) radianPuncturedSymbolDomain)
    (x ξ : E) (high : 0 < ‖ξ‖) :
    ContDiffAt ℝ ∞ (uncurry (fun z η => G z z η - (q z η : ℂ))) (x,ξ) := by
    have d : ContDiff ℝ ∞ (fun z : E × E => G z.1 z.1 z.2) :=
      gs.comp (contDiff_fst.prodMk (contDiff_fst.prodMk contDiff_snd))
    have neq : ξ ≠ 0 := norm_pos_iff.mp high
    have op : IsOpen radianPuncturedSymbolDomain := isOpen_univ.prod isClosed_singleton.isOpen_compl
    exact d.contDiffAt.sub ((Complex.ofRealCLM.contDiff.comp_contDiffOn qs).contDiffAt
      (op.mem_nhds ⟨mem_univ _,neq⟩))

private theorem regularInside (σ : ContDiffBump (0:E)) (A : E → E → E → ℂ)
    (a : E → E → ℝ) (K : E → E → ℂ)
    (sm : ContDiffOn ℝ ∞ (fun p : E × E × E => A p.1 p.2.1 p.2.2)
      (closedBall (0:E) σ.rOut ×ˢ closedBall (0:E) σ.rOut ×ˢ univ))
    (pr : ContDiffOn ℝ ∞ (uncurry a) (closedBall (0:E) σ.rOut ×ˢ {ξ : E | ξ ≠ 0}))
    (ks : ContDiffOn ℝ 1 (uncurry K) (closedBall (0:E) σ.rOut ×ˢ closedBall (0:E) σ.rOut)) :
    ContDiff ℝ ∞ (fun z : E × E × E => A (retract σ z.1) (retract σ z.2.1) z.2.2) ∧
    ContDiffOn ℝ ∞ (fun z : E × E => a (retract σ z.1) z.2) radianPuncturedSymbolDomain ∧
    ContDiff ℝ 1 (fun z : E × E => K (retract σ z.1) (retract σ z.2)) := by
  let G (x y ξ : E) := A (retract σ x) (retract σ y) ξ
  let q (x ξ : E) := a (retract σ x) ξ
  let L (x y : E) := K (retract σ x) (retract σ y)
  have c := retractSmooth σ
  have gs : ContDiff ℝ ∞ (fun z : E × E × E => G z.1 z.2.1 z.2.2) := by
    let t (z : E × E × E) := (retract σ z.1,retract σ z.2.1,z.2.2)
    have ct : ContDiff ℝ ∞ t := (c.comp contDiff_fst).prodMk
      ((c.comp (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd))
    exact contDiffOn_univ.mp (sm.comp ct.contDiffOn
      (fun z _ => ⟨retractRange σ _,retractRange σ _,mem_univ _⟩))
  have qs : ContDiffOn ℝ ∞ (uncurry q) radianPuncturedSymbolDomain :=
    pr.comp ((c.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun _ hz => ⟨retractRange σ _,hz.2⟩)
  have ls : ContDiff ℝ 1 (uncurry L) := by
    have c1 := c.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
    exact contDiffOn_univ.mp (ks.comp
      ((c1.comp contDiff_fst).prodMk (c1.comp contDiff_snd)).contDiffOn
      (fun z _ => ⟨retractRange σ _,retractRange σ _⟩))
  exact ⟨gs,qs,ls⟩

private theorem regularCrop (ρ : ContDiffBump (0:E)) (H : ℝ) (hH : 1 ≤ H)
    (G : E → E → E → ℂ) (q : E → E → ℝ)
    (gs : ContDiff ℝ ∞ (fun z : E × E × E => G z.1 z.2.1 z.2.2))
    (qs : ContDiffOn ℝ ∞ (uncurry q) radianPuncturedSymbolDomain)
    (jets : ChartOrderOne (closedBall 0 ρ.rOut) G)
    (tail : ChartTail (closedBall 0 ρ.rOut) H (fun x ξ => G x x ξ - (q x ξ : ℂ))) :
    let F := freezingWindowAmplitude ρ G
    let p := windowPrincipal ρ q
    ContDiff ℝ ∞ (fun z : E × E × E => F z.1 z.2.1 z.2.2) ∧
      AmplitudePartialEstimates F ∧ ContDiffOn ℝ ∞ (uncurry p) radianPuncturedSymbolDomain ∧
      RadianOrderZeroSymbolTail H (fun x ξ => F x x ξ - (p x ξ : ℂ)) := by
  intro F p
  have fs := freezingWindowAmplitude_smooth ρ G gs
  have fe := cropEstimates ρ G gs jets
  have ps : ContDiffOn ℝ ∞ (uncurry p) radianPuncturedSymbolDomain :=
    ((ρ.contDiff.comp contDiff_fst).pow 2).contDiffOn.mul qs
  let r (x ξ : E) := G x x ξ - (q x ξ : ℂ)
  have rs (x ξ : E) (high : H < ‖ξ‖) : ContDiffAt ℝ ∞ (uncurry r) (x,ξ) := by
    exact tailSmooth G q gs qs x ξ ((zero_lt_one.trans_le hH).trans high)
  have rt : ChartTail (closedBall 0 ρ.rOut) H r :=
    tail
  have st : RadianOrderZeroSymbolTail H (fun x ξ => F x x ξ - (p x ξ : ℂ)) := by
    have eq : (fun x ξ => F x x ξ - (p x ξ : ℂ)) = (fun x ξ => (ρ x : ℂ)^2 * r x ξ) := by
      funext x ξ
      simp only [F,p,freezingWindowAmplitude,windowPrincipal,Complex.ofReal_mul,Complex.ofReal_pow,r]
      ring
    rw [eq]
    exact cropTail ρ H r rs rt
  exact ⟨fs,fe,ps,st⟩

private theorem assembleChart (ψ : ContDiffBump (0:E)) (H : ℝ)
    (A : E → E → E → ℂ) (a : E → E → ℝ) (K : E → E → ℂ) (B : SchwartzMap E ℂ → SchwartzMap E ℂ)
    (F : E → E → E → ℂ) (p : E → E → ℝ) (L : E → E → ℂ)
    (fs : ContDiff ℝ ∞ (fun z : E × E × E => F z.1 z.2.1 z.2.2))
    (fe : AmplitudePartialEstimates F)
    (ps : ContDiffOn ℝ ∞ (uncurry p) radianPuncturedSymbolDomain)
    (st : RadianOrderZeroSymbolTail H (fun x ξ => F x x ξ - (p x ξ : ℂ)))
    (ls : ContDiff ℝ 1 (uncurry L))
    (coinc : ∀ x ∈ closedBall (0:E) ψ.rOut, ∀ y ∈ closedBall (0:E) ψ.rOut, ∀ ξ, F x y ξ = A x y ξ)
    (coK : ∀ x ∈ closedBall (0:E) ψ.rOut, ∀ y ∈ closedBall (0:E) ψ.rOut, L x y = K x y)
    (coP : ∀ x ∈ closedBall (0:E) ψ.rOut, ∀ ξ, p x ξ = a x ξ)
    (act : ∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ closedBall (0 : E) ψ.rOut →
      ∀ x ∈ closedBall (0 : E) ψ.rOut, B u x = chartIntegral A u x + compactKernelAction K u x) :
    ∃ (F : E → E → E → ℂ) (p : E → E → ℝ) (L : E → E → ℂ),
      ChartAmplitudeData ψ H F p L B ∧ windowPrincipal ψ p = windowPrincipal ψ a ∧
      freezingWindowKernel ψ L = freezingWindowKernel ψ K ∧
      freezingWindowAmplitude ψ F = freezingWindowAmplitude ψ A ∧
      ∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ closedBall (0:E) ψ.rOut →
        ∀ x ∈ closedBall (0:E) ψ.rOut, Integrable (chartIntegrand A u x) volume := by
  refine ⟨F,p,L,⟨fs,fe,ps,(tail_coordinates_of_directional_bounds st 0).1,ls,?_⟩,?_,?_,?_,?_⟩
  · intro u hu x hx
    rw [act u hu x hx]
    unfold chartIntegral
    rw [chartCoincide ψ.rOut A F coinc u hu x hx]
    congr 1
    unfold compactKernelAction
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ closedBall (0:E) ψ.rOut
    · rw [coK x hx y hy]
    · have zy : u y = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hy (hu ht))
      rw [zy,mul_zero,mul_zero]
  · funext x ξ
    by_cases hx : x ∈ closedBall (0:E) ψ.rOut
    · simp only [windowPrincipal,coP x hx ξ]
    · simp [windowPrincipal,ψ.zero_of_le_dist (le_of_lt (lt_of_not_ge hx))]
  · funext x y
    by_cases pair : x ∈ closedBall (0:E) ψ.rOut ∧ y ∈ closedBall (0:E) ψ.rOut
    · simp only [freezingWindowKernel,coK x pair.1 y pair.2]
    · rw [freezingWindowKernel_support ψ L x y (not_and_or.mp pair),
        freezingWindowKernel_support ψ K x y (not_and_or.mp pair)]
  · funext x y ξ
    by_cases pair : x ∈ closedBall (0:E) ψ.rOut ∧ y ∈ closedBall (0:E) ψ.rOut
    · simp only [freezingWindowAmplitude,coinc x pair.1 y pair.2 ξ]
    · rcases not_and_or.mp pair with hx|hy
      · rw [freezingWindowAmplitude_outputSupport ψ F x y ξ hx,freezingWindowAmplitude_outputSupport ψ A x y ξ hx]
      · rw [freezingWindowAmplitude_inputSupport ψ F x y ξ hy,freezingWindowAmplitude_inputSupport ψ A x y ξ hy]
  · intro u hu x hx
    have cu : HasCompactSupport (u : E → ℂ) :=
      (isCompact_closedBall (0:E) ψ.rOut).of_isClosed_subset isClosed_closure hu
    rw [← chartCoincide ψ.rOut A F coinc u hu x hx]
    exact chartAbsolute F fs fe u cu x

/-- Extension with the same raw coefficients on the ball as well as
the very same cut principal symbol and smoothing kernel. -/
theorem localChartExtend (ψ ρ σ : ContDiffBump (0:E))
    (middle : ψ.rOut ≤ ρ.rIn) (small : ρ.rOut < σ.rIn)
    (H : ℝ) (hH : 1 ≤ H) (A : E → E → E → ℂ) (a : E → E → ℝ)
    (K : E → E → ℂ) (B : SchwartzMap E ℂ → SchwartzMap E ℂ)
    (h : LocalChartData ψ ρ σ H A a K B) :
    ∃ (F : E → E → E → ℂ) (p : E → E → ℝ) (L : E → E → ℂ),
      ChartAmplitudeData ψ H F p L B ∧ windowPrincipal ψ p = windowPrincipal ψ a ∧
      freezingWindowKernel ψ L = freezingWindowKernel ψ K ∧
      freezingWindowAmplitude ψ F = freezingWindowAmplitude ψ A ∧
      ∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ closedBall (0:E) ψ.rOut →
        ∀ x ∈ closedBall (0:E) ψ.rOut, Integrable (chartIntegrand A u x) volume := by
  let G (x y ξ : E) := A (retract σ x) (retract σ y) ξ
  let q (x ξ : E) := a (retract σ x) ξ
  let L (x y : E) := K (retract σ x) (retract σ y)
  let F := freezingWindowAmplitude ρ G
  let p := windowPrincipal ρ q
  obtain ⟨gs,qs,ls⟩ := regularInside σ A a K h.smooth h.principalSmooth h.kernel
  obtain ⟨fs,fe,ps,st⟩ := regularCrop ρ H hH G q gs qs
    (chartOrderRestrict ρ σ small A h.estimates)
    (tailRestrict ρ σ small H (fun x ξ => A x x ξ - (a x ξ : ℂ)) h.tail)
  have loc (x : E) (hx : x ∈ closedBall (0:E) ψ.rOut) :
      ρ x = 1 ∧ retract σ x = x := by
    have mid := closedBall_subset_closedBall middle hx
    exact ⟨ρ.one_of_mem_closedBall mid,
      (retractHere ρ σ small x (closedBall_subset_closedBall ρ.rIn_lt_rOut.le mid)).self_of_nhds⟩
  have coinc : ∀ x ∈ closedBall (0:E) ψ.rOut, ∀ y ∈ closedBall (0:E) ψ.rOut, ∀ ξ,
      F x y ξ = A x y ξ := by
    intro x hx y hy ξ
    simp [F,freezingWindowAmplitude,G,(loc x hx).1,(loc x hx).2,(loc y hy).1,(loc y hy).2]
  have sameK : ∀ x ∈ closedBall (0:E) ψ.rOut, ∀ y ∈ closedBall (0:E) ψ.rOut, L x y = K x y := by
    intro x hx y hy
    simp only [L,(loc x hx).2,(loc y hy).2]
  have sameP : ∀ x ∈ closedBall (0:E) ψ.rOut, ∀ ξ, p x ξ = a x ξ := by
    intro x hx ξ
    simp [windowPrincipal,p,q,(loc x hx).1,(loc x hx).2]
  exact assembleChart ψ H A a K B F p L fs fe ps st ls coinc sameK sameP h.action

/-- Local hypotheses alone suffice for the complete left symbol and
the actual operator identity including the physical kernel. -/
theorem localChartToLeft (ψ ρ σ : ContDiffBump (0:E))
    (middle : ψ.rOut ≤ ρ.rIn) (small : ρ.rOut < σ.rIn)
    (H : ℝ) (hH : 1 ≤ H) (A : E → E → E → ℂ) (a : E → E → ℝ)
    (K : E → E → ℂ) (B : SchwartzMap E ℂ → SchwartzMap E ℂ)
    (h : LocalChartData ψ ρ σ H A a K B) :
    ∃ b : E → E → ℂ, ClassicalRadianLeftData b (windowPrincipal ψ a) ψ.rOut H ∧
      ContDiff ℝ 1 (uncurry (freezingWindowKernel ψ K)) ∧
      ∀ u, sandwichedScalarTest (schwartzBump ψ) (fun w => (B w : E → ℂ)) u =
        classicalLocalLeftAction b (freezingWindowKernel ψ K) u := by
  obtain ⟨F,p,L,data,pp,kk,_,_⟩ := localChartExtend ψ ρ σ middle small H hH A a K B h
  obtain ⟨b,full,action⟩ := chartToLeft ψ H hH F p L B data
  rw [pp] at full
  rw [← kk]
  exact ⟨b,full,freezingWindowKernel_contDiff ψ L data.kernel,action⟩

end AnalysisFormalization.QuantitativeFreezing.ChartModel

end
