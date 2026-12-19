module

public import AnalysisFormalization.Analysis.AllScaleTransfer.FixedAnnularCutoff
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.LocalTestRecovery
public import AnalysisFormalization.Analysis.TransportWard.Weyl.ScaledSymbolA01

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

private theorem mixedBound (a : E → E → ℂ)
    (h : ContDiff ℝ ∞ (uncurry a)) (m n : ℕ) (x ξ : E) :
    radianFrequencyWeight ξ ^ n * ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (a y) ξ) x‖ ≤
      ‖radianScaledParameterJet (uncurry a) (n+m) (x,ξ)‖ := by
  let s := radianFrequencyWeight ξ
  let A (y ζ : E) := a (x+y) (ξ+s • ζ)
  have hA : ContDiff ℝ ∞ (uncurry A) := by
    change ContDiff ℝ ∞ (uncurry a ∘ (fun p : RadianParameter => (x,ξ)+radianParameterScale s p))
    exact h.comp (contDiff_const.add (radianParameterScale s).contDiff)
  have freq (y : E) : iteratedFDeriv ℝ n (A y) 0 = s^n • iteratedFDeriv ℝ n (a (x+y)) ξ := by
    let L : E →L[ℝ] E := s • ContinuousLinearMap.id ℝ E
    have LC : A y = fun ζ => a (x+y) (ξ+L ζ) := rfl
    have smooth : ContDiff ℝ ∞ (a (x+y)) := h.comp (contDiff_const.prodMk contDiff_id)
    rw [LC,iteratedFDeriv_affine_actual _ smooth L ξ 0 n,map_zero,add_zero]
    ext v
    change iteratedFDeriv ℝ n (a (x+y)) ξ (fun j => s • v j) =
      s^n • iteratedFDeriv ℝ n (a (x+y)) ξ v
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (iteratedFDeriv ℝ n (a (x+y)) ξ).map_smul_univ (fun _ => s) v
  let Q (y : E) := iteratedFDeriv ℝ n (a y) ξ
  let L : (ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℂ) →L[ℝ]
      (ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℂ) :=
    ContinuousLinearMap.lsmul ℝ ℝ (s^n)
  have e : (fun y => iteratedFDeriv ℝ n (A y) 0) = L ∘ (fun y => Q (x+y)) := funext freq
  have hQ : ContDiff ℝ ∞ Q := (smooth_right_slice_iterated_fderiv a h n).comp
    (contDiff_id.prodMk contDiff_const)
  have hQ' : ContDiff ℝ ∞ (fun y => Q (x+y)) := hQ.comp (contDiff_const.add contDiff_id)
  have j := radian_mixed_jet_norm_le_joint A hA m n 0 0
  rw [e,L.iteratedFDeriv_comp_left hQ'.contDiffAt (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)),
    iteratedFDeriv_comp_add_left,add_zero] at j
  have e0 : L.compContinuousMultilinearMap (iteratedFDeriv ℝ m Q x) = s^n • iteratedFDeriv ℝ m Q x := by
    ext v
    rfl
  rw [e0,norm_smul,Real.norm_of_nonneg (pow_nonneg (radian_frequency_weight_pos ξ).le _)] at j
  exact j.trans_eq (congrArg norm (radian_parameter_jet_affine _ h (n+m) (x,ξ) s))

theorem fromScaled (p : E → E → ℂ) (o : ScaledJointOrderOne p) : LeftOrder univ p := by
  intro n m
  obtain ⟨C,hC,est⟩ := o.bound (n+m)
  exact ⟨⟨C,hC⟩,fun x _ ξ => (mixedBound p o.smooth m n x ξ).trans (est (x,ξ))⟩

/-- Restriction to the diagonal commutes with scaling the frequency.
The two occurrences of the base variable cost no extra operator norm. -/
theorem diagonalOrder (F : E → E → E → ℂ)
    (sm : ContDiff ℝ ∞ (fun z : E × E × E => F z.1 z.2.1 z.2.2))
    (bd : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ScaledAmplitudeBudget F n C) :
    ScaledJointOrderOne (fun x ξ => F x x ξ) := by
  let D := (ContinuousLinearMap.fst ℝ E E).prod (ContinuousLinearMap.id ℝ (E × E))
  have le : ‖D‖ ≤ 1 := by
    refine D.opNorm_le_bound zero_le_one fun p => ?_
    rw [one_mul,show D p = (p.1,p) from rfl,norm_prod_le_iff]
    exact ⟨norm_fst_le p, le_rfl⟩
  let a (x ξ : E) := F x x ξ
  have smooth : ContDiff ℝ ∞ (uncurry a) := sm.comp D.contDiff
  refine ⟨smooth,?_⟩
  intro n
  obtain ⟨C,nn,b⟩ := bd n
  refine ⟨C,nn,?_⟩
  rintro ⟨x,ξ⟩
  let s := radianFrequencyWeight ξ
  have reg : ContDiff ℝ ∞ (scaledAmplitude F x x ξ) := by
    change ContDiff ℝ ∞ ((fun z : E × E × E => F z.1 z.2.1 z.2.2) ∘
      (fun p => (x,x,ξ) + amplitudeFrequencyScale s p))
    exact sm.comp (contDiff_const.add (amplitudeFrequencyScale s).contDiff)
  have identity : iteratedFDeriv ℝ n (scaledAmplitude F x x ξ ∘ D) 0 =
      radianScaledParameterJet (uncurry a) n (x,ξ) :=
    radian_parameter_jet_affine _ smooth n (x,ξ) s
  change ‖radianScaledParameterJet (uncurry a) n (x,ξ)‖ ≤ C * s
  rw [← identity,D.iteratedFDeriv_comp_right reg 0 (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)),map_zero]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) le)).trans
    (b n le_rfl x x ξ)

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

open AnalysisFormalization.Analysis.CarlesonEmbedding.ReproducingWindows

/-- Embed a smooth kernel in a compact frequency band. The two phases
cancel those of the oscillatory integral, including its input sign. -/
def lowBand (K : E → E → ℂ) (x y ξ : E) : ℂ :=
  patchFourierPhase (-(tau⁻¹ • ξ)) x * normalizedHalfBump (tau⁻¹ • ξ) *
    patchFourierPhase (tau⁻¹ • ξ) y * K x y

theorem lowBandOutside (K : E → E → ℂ) (x y ξ : E) (h : tau < ‖ξ‖) :
    lowBand K x y ξ = 0 := by
  have pos : 0 < tau := mul_pos (by norm_num) Real.pi_pos
  have large : 1/2 < ‖tau⁻¹ • ξ‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,lt_inv_mul_iff₀ pos]
    linarith
  rw [lowBand,normalizedHalfBump_outside _ large,mul_zero,zero_mul,zero_mul]

theorem jointPhase : ContDiff ℝ ∞ (uncurry patchFourierPhase) := by
  have h : ContDiff ℝ ∞ (fun p : E × E => tau * inner ℝ p.1 p.2) :=
    contDiff_const.mul contDiff_inner
  have arg : ContDiff ℝ ∞ (fun p : E × E => ((tau * inner ℝ p.1 p.2 : ℝ) : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp h).mul contDiff_const
  have ex : ContDiff ℂ ∞ Complex.exp := Complex.contDiff_exp
  exact (ex.restrict_scalars ℝ).comp arg

theorem lowBandSmooth {U : Set E} (K : E → E → ℂ)
    (sm : ContDiffOn ℝ ∞ (uncurry K) (U ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun z : E × E × E => lowBand K z.1 z.2.1 z.2.2) (U ×ˢ U ×ˢ univ) := by
  let q (z : E × E × E) := tau⁻¹ • z.2.2
  have dq : ContDiff ℝ ∞ q := by
    let L : E →L[ℝ] E := tau⁻¹ • ContinuousLinearMap.id ℝ E
    exact L.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have x := jointPhase.comp (dq.neg.prodMk contDiff_fst)
  have y := jointPhase.comp (dq.prodMk (contDiff_fst.comp contDiff_snd))
  exact ((x.mul (normalizedHalfBump.smooth'.comp dq)).mul y).contDiffOn.mul
    (sm.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
      (fun _ hz => ⟨hz.1,hz.2.1⟩))

theorem lowBandIntegrand (K : E → E → ℂ) (u : SchwartzMap E ℂ) (x ξ : E) :
    chartIntegrand (lowBand K) u x ξ = normalizedHalfBump ξ * compactKernelAction K u x := by
  have nz : tau ≠ 0 := ne_of_gt (mul_pos (by norm_num) Real.pi_pos)
  unfold chartIntegrand compactKernelAction
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [lowBand,inv_smul_smul₀ nz]
  calc
    _ = (patchFourierPhase (-ξ) x * patchFourierPhase ξ x) *
        (patchFourierPhase (-ξ) y * patchFourierPhase ξ y) *
        (normalizedHalfBump ξ * (K x y * u y)) := by ac_rfl
    _ = _ := by rw [patch_fourier_phase_neg_mul,patch_fourier_phase_neg_mul,one_mul,one_mul]

theorem lowBandAction (K : E → E → ℂ) (u : SchwartzMap E ℂ) (x : E) :
    chartIntegral (lowBand K) u x = compactKernelAction K u x := by
  unfold chartIntegral
  simp_rw [lowBandIntegrand]
  rw [integral_mul_const,normalizedHalfBump_integral,one_mul]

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

variable {U V : Set E} {a : E → E → ℝ} {H : ℝ}

theorem bandTail (sub : V ⊆ U) (F : E → E → E → ℂ) (K : E → E → ℂ)
    (tail : ChartTail U H (fun x ξ => F x x ξ - (a x ξ : ℂ))) :
    ChartTail V (max H tau) (fun x ξ => F x x ξ + lowBand K x x ξ - (a x ξ : ℂ)) := by
  intro n m
  obtain ⟨C,bd⟩ := tail n m
  refine ⟨C,?_⟩
  intro x hx ξ high
  have eq (y : E) : iteratedFDeriv ℝ n
      (fun ζ => F y y ζ + lowBand K y y ζ - (a y ζ : ℂ)) ξ =
      iteratedFDeriv ℝ n (fun ζ => F y y ζ - (a y ζ : ℂ)) ξ := by
    have ev : (fun ζ => F y y ζ + lowBand K y y ζ - (a y ζ : ℂ)) =ᶠ[𝓝 ξ]
        fun ζ => F y y ζ - (a y ζ : ℂ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).eventually_mem
        ((le_max_right H tau).trans_lt high)] with ζ hz
      rw [lowBandOutside K y y ζ hz,add_zero]
    exact (ev.iteratedFDeriv ℝ n).self_of_nhds
  dsimp only
  simp_rw [eq]
  exact bd x (sub hx) ξ ((le_max_left H tau).trans_lt high)

theorem integrateChart (o : IsOpen U) (F : E → E → E → ℂ)
    (sm : ContDiffOn ℝ ∞ (fun z : E × E × E => F z.1 z.2.1 z.2.2) (U ×ˢ U ×ˢ univ))
    (ord : ChartOrderOne U F) (u : SchwartzMap E ℂ)
    (cu : HasCompactSupport (u : E → ℂ)) (su : tsupport (u : E → ℂ) ⊆ U)
    (x : E) (hx : x ∈ U) :
    Integrable (chartIntegrand F u x) volume := by
  obtain ⟨g,w,cg,iw,hw,eq⟩ := chartIntegrand_localModel U o F sm ord u cu su {x}
    isCompact_singleton (singleton_subset_iff.mpr hx)
  rw [(eq x (mem_singleton x)).self_of_nhds]
  have cont : Continuous (g x) := cg.comp (continuous_const.prodMk continuous_id)
  exact iw.mono' cont.aestronglyMeasurable (Eventually.of_forall (hw x))

theorem bandSum (o : IsOpen U) (F : E → E → E → ℂ)
    (sm : ContDiffOn ℝ ∞ (fun z : E × E × E => F z.1 z.2.1 z.2.2) (U ×ˢ U ×ˢ univ))
    (ord : ChartOrderOne U F) (K : E → E → ℂ)
    (reg : ContDiffOn ℝ ∞ (uncurry K) (U ×ˢ U))
    (u : SchwartzMap E ℂ) (cu : HasCompactSupport (u : E → ℂ))
    (su : tsupport (u : E → ℂ) ⊆ U) (x : E) (hx : x ∈ U) :
    chartIntegral (fun x y ξ => F x y ξ + lowBand K x y ξ) u x =
      chartIntegral F u x + compactKernelAction K u x := by
  have iF := integrateChart o F sm ord u cu su x hx
  have iK : Integrable (chartIntegrand (lowBand K) u x) volume := by
    rw [funext (lowBandIntegrand K u x)]
    exact AnalysisFormalization.Analysis.CarlesonEmbedding.ReproducingWindows.normalizedHalfBump.integrable.mul_const _
  rw [← lowBandAction K u x]
  unfold chartIntegral
  rw [← integral_add iF iK]
  apply integral_congr_ae
  filter_upwards with ξ
  have integ (A : E → E → E → ℂ) (s : ContDiffOn ℝ ∞
      (fun z : E × E × E => A z.1 z.2.1 z.2.2) (U ×ˢ U ×ˢ univ)) :
      Integrable (fun y => patchFourierPhase (-ξ) y * A x y (tau • ξ) * u y) volume := by
    apply compactInputIntegrable cu.isCompact u (Set.Subset.refl _)
    exact (phaseSmooth _).continuous.continuousOn.mul
      (s.continuousOn.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
        (fun _ h => ⟨hx,su h,mem_univ _⟩))
  simp only [chartIntegrand,mul_add,add_mul]
  rw [integral_add (integ F sm) (integ (lowBand K) (lowBandSmooth K reg)),mul_add]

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

variable {U V D : Set E}

theorem lowBandOrder (o : IsOpen U) (c : IsCompact D) (du : D ⊆ U)
    (K : E → E → ℂ) (sm : ContDiffOn ℝ ∞ (uncurry K) (U ×ˢ U)) :
    ChartOrderOne D (lowBand K) := by
  intro n
  let f (z : E × E × E) := lowBand K z.1 z.2.1 z.2.2
  let W := D ×ˢ D ×ˢ closedBall (0:E) tau
  have cp : IsCompact W := c.prod (c.prod (isCompact_closedBall _ _))
  obtain ⟨C,nc,est⟩ := AnalysisFormalization.A05.BoxFourier.exists_compact_contDiffOn_jet_bound
    cp (o.prod (o.prod isOpen_univ)) (Set.prod_mono du (Set.prod_mono du (subset_univ _)))
    (lowBandSmooth K sm) n
  have pos : 0 < tau := mul_pos (by norm_num) Real.pi_pos
  refine ⟨⟨(1+tau)^n*C,by positivity⟩,?_⟩
  intro x hx y hy ξ e
  let v (i : Fin n) := amplitudeAxisVector (e i)
  let w (i : Fin n) := if (e i).1 = 2 then (1+‖ξ‖) else 1
  let J := iteratedFDeriv ℝ n f (x,y,ξ)
  change (∏ i, w i) * ‖J v‖ ≤ (1+tau)^n*C*(1+‖ξ‖)
  by_cases hl : ‖ξ‖ ≤ tau
  · have vw (i : Fin n) : ‖v i‖ ≤ 1 := by
      unfold v amplitudeAxisVector
      split_ifs <;> simp [Prod.norm_def,EuclideanSpace.single,PiLp.norm_single]
    have hit : (x,y,ξ) ∈ W := ⟨hx,hy,by simpa only [mem_closedBall,dist_zero_right] using hl⟩
    have je : ‖J v‖ ≤ C := (J.le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg J)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => vw i))).trans (est n le_rfl _ hit))
    have wp (i : Fin n) : 0 ≤ w i := by dsimp [w]; split <;> positivity
    have wb : (∏ i, w i) ≤ (1+tau)^n := by
      have b (i : Fin n) : w i ≤ 1+tau := by dsimp [w]; split <;> linarith
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => wp i) (fun i _ => b i))
    exact (mul_le_mul wb je (norm_nonneg _) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (by simp))
  · have ev : f =ᶠ[𝓝 (x,y,ξ)] fun _ => 0 := by
      have s : IsOpen {z : E × E × E | tau < ‖z.2.2‖} :=
        isOpen_lt continuous_const (continuous_snd.comp continuous_snd).norm
      filter_upwards [s.eventually_mem (x := (x,y,ξ)) (lt_of_not_ge hl)] with z hz
      exact lowBandOutside K _ _ _ hz
    have z : J = 0 := by
      unfold J
      rw [(ev.iteratedFDeriv ℝ n).self_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply]
    rw [z,zero_apply,norm_zero,mul_zero]
    positivity

theorem includeBand (o : IsOpen U) (c : IsCompact D) (du : D ⊆ U) (vd : V ⊆ D)
    (F : E → E → E → ℂ)
    (sm : ContDiffOn ℝ ∞ (fun z : E × E × E => F z.1 z.2.1 z.2.2) (U ×ˢ U ×ˢ univ))
    (ord : ChartOrderOne U F)
    (K : E → E → ℂ) (reg : ContDiffOn ℝ ∞ (uncurry K) (U ×ˢ U)) :
    ChartOrderOne V (fun x y ξ => F x y ξ + lowBand K x y ξ) := by
  intro k
  obtain ⟨C,hC⟩ := ord k
  obtain ⟨M,hM⟩ := lowBandOrder o c du K reg k
  refine ⟨C+M,?_⟩
  intro x hx y hy ξ e
  have openSet := o.prod (o.prod (isOpen_univ (X:=E)))
  have mem := openSet.mem_nhds (show (x,y,ξ) ∈ U ×ˢ U ×ˢ univ from
    ⟨du (vd hx),du (vd hy),mem_univ _⟩)
  have hn : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
  dsimp only
  have eq := iteratedFDeriv_add_apply ((sm.contDiffAt mem).of_le hn)
    (((lowBandSmooth K reg).contDiffAt mem).of_le hn)
  rw [show (fun p : E × E × E => F p.1 p.2.1 p.2.2 + lowBand K p.1 p.2.1 p.2.2) =
    (fun p : E × E × E => F p.1 p.2.1 p.2.2) + (fun p => lowBand K p.1 p.2.1 p.2.2) from rfl,
    eq,add_apply,
    NNReal.coe_add,add_mul]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (Finset.prod_nonneg (fun i _ => by split <;> positivity))).trans
  rw [mul_add]
  exact add_le_add (hC x (du (vd hx)) y (du (vd hy)) ξ e) (hM x (vd hx) y (vd hy) ξ e)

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

theorem scaledSum (p q : E → E → ℂ) (hp : ScaledJointOrderOne p)
    (sq : ContDiff ℝ ∞ (uncurry q))
    (bq : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ z : RadianParameter,
        ‖radianScaledParameterJet (uncurry q) k z‖ ≤ M) :
    ScaledJointOrderOne (fun x ξ => p x ξ + q x ξ) := by
  refine ⟨hp.smooth.add sq,?_⟩
  intro n
  obtain ⟨C,nc,c⟩ := hp.bound n
  obtain ⟨M,nm,m⟩ := bq n
  refine ⟨C+M,add_nonneg nc nm,?_⟩
  intro z
  let T := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ)
    (fun _ : Fin n => radianParameterScale (radianFrequencyWeight z.2))
  have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)
  change ‖T (iteratedFDeriv ℝ n (uncurry p + uncurry q) z)‖ ≤ _
  rw [iteratedFDeriv_add_apply (hp.smooth.contDiffAt.of_le hn) (sq.contDiffAt.of_le hn),map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (c z) ((m z).trans
    (le_mul_of_one_le_right nm (by unfold radianFrequencyWeight; simp))))

/-- The reduced symbol is smooth on both variables, including zero frequency.
Its diagonal discrepancy has order zero on the entire frequency space. -/
theorem reducedOrders (F : E → E → E → ℂ) (R : ℝ)
    (h : CompactRadianTwoPointOrderOne F R R) (est : AmplitudePartialEstimates F) :
    let p := compactRadianReducedAmplitudeSymbol F R R h
    ContDiff ℝ ∞ (uncurry p) ∧ LeftOrder univ p ∧
      ContDiff ℝ ∞ (uncurry (fun x ξ => p x ξ - F x x ξ)) ∧
      RadianOrderZeroSymbolSeminorms (fun x ξ => p x ξ - F x x ξ) := by
  intro p
  have bd (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ScaledAmplitudeBudget F k C := by
    obtain ⟨M,b⟩ := est.finite k
    exact ⟨12 ^ k * (M:ℝ),by positivity,scaled_amplitude_budget_of_partials F h.jointSmooth k M b⟩
  have d := diagonalOrder F h.jointSmooth bd
  have dirs := radian_ordinary_directional_amplitude_bounds_of_scaled F h.jointSmooth
    (fun k => by obtain ⟨C,_,b⟩ := bd k; exact ⟨C,b⟩)
  have scaled := compact_radian_scaled_order_one_of_directional F R R h dirs
  let J := compactRadianParameterProfile F R R h
  have rapid := compact_radian_parameter_profile_rapid_joint F R R scaled
  obtain ⟨sm,jet⟩ := radian_shifted_profile_remainder_scaled_jet_bounds J rapid
    (exists_radian_phased_joint_profile_shift_scaled_bound J rapid)
  have eq : (fun x ξ => p x ξ - F x x ξ) = radianShiftedProfileRemainder J :=
    funext fun x => funext fun ξ => compact_radian_two_point_shifted_profile_identity F R R h x ξ
  have full : ScaledJointOrderOne p := by
    have e : p = fun x ξ => F x x ξ + radianShiftedProfileRemainder J x ξ := by
      rw [← eq]
      funext x ξ
      rw [add_comm,sub_add_cancel]
    rw [e]
    exact scaledSum _ _ d sm jet
  refine ⟨full.smooth,fromScaled p full,?_,?_⟩
  · rw [eq]
    exact sm
  · rw [eq]
    exact radian_order_zero_of_scaled_joint_jets _ sm jet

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

variable {Ω U : Set E} {B : ChartOp} {a : E → E → ℝ}

def cropped (χ : SchwartzMap E ℂ) (F : E → E → E → ℂ) (x y ξ : E) : ℂ :=
  χ x * χ y * F x y ξ

/-- Crop on both base variables before applying the global reduction.
The cutoff is not required to be supported in a coordinate ball. -/
theorem croppedData (o : IsOpen U) (F : E → E → E → ℂ)
    (sm : ContDiffOn ℝ ∞ (fun z : E × E × E => F z.1 z.2.1 z.2.2) (U ×ˢ U ×ˢ univ))
    (ord : ChartOrderOne U F)
    (χ : SchwartzMap E ℂ) (cp : HasCompactSupport (χ : E → ℂ)) (su : tsupport (χ : E → ℂ) ⊆ U) :
    ∃ R : ℝ, CompactRadianTwoPointOrderOne (cropped χ F) R R ∧
      AmplitudePartialEstimates (cropped χ F) := by
  obtain ⟨s,e,_⟩ := windowOrder U o χ χ cp cp su su F sm ord
  obtain ⟨R,bound⟩ := cp.isCompact.isBounded.subset_closedBall (0:E)
  have z (x : E) (h : x ∉ closedBall (0:E) R) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx => h (bound hx))
  refine ⟨R,⟨s,?_,?_,orderOneInputDeriv_of_scaledAmplitudeBudget s ?_⟩,e⟩
  · intro x y ξ hx
    simp [cropped,z x hx]
  · intro x y ξ hy
    simp [cropped,z y hy]
  · intro n
    obtain ⟨M,b⟩ := e.finite n
    exact ⟨_,scaled_amplitude_budget_of_partials (cropped χ F) s n M b⟩

/-- Translation in the integration variable identifies the actual response
of a localized plane wave. No assumption on the symmetry of B is needed. -/
theorem readSymbol (F : E → E → E → ℂ) (χ : SchwartzMap E ℂ) (r : ProbeCut Ω)
    (eq : ∀ y, χ y = (r.ρ y : ℂ)) (R : ℝ)
    (amp : CompactRadianTwoPointOrderOne (cropped χ F) R R)
    (x : E) (one : χ x = 1)
    (act : ∀ q : E, B (probe r q) x = chartIntegral F (probe r q) x) (ξ : E) :
    total B r x ξ = compactRadianReducedAmplitudeSymbol (cropped χ F) R R amp x ξ := by
  let q := tau⁻¹ • ξ
  have nz : tau ≠ 0 := ne_of_gt (mul_pos (by norm_num) Real.pi_pos)
  have fr (η : E) : tau • (η + q) = ξ + tau • η := by
    rw [smul_add,smul_inv_smul₀ nz,add_comm]
  change patchFourierPhase (-q) x * B (probe r q) x = _
  rw [act,chartIntegral,← integral_add_right_eq_self (chartIntegrand F (probe r q) x) q,
    ← integral_const_mul]
  unfold compactRadianReducedAmplitudeSymbol radianAmplitudeReduced
  apply integral_congr_ae
  filter_upwards with η
  have px : patchFourierPhase (-q) x * patchFourierPhase (η + q) x = patchFourierPhase η x := by
    rw [← patch_fourier_phase_add,show -q + (η + q) = η by abel]
  have py (y : E) : patchFourierPhase (-(η + q)) y * patchFourierPhase q y =
      patchFourierPhase (-η) y := by
    rw [← patch_fourier_phase_add,show -(η + q) + q = -η by abel]
  rw [chartIntegrand,← mul_assoc,px,fr,radianSchwartzAmplitudeProfile,
    radian_fourier_phase_neg_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [compact_radian_two_point_slice_apply,cropped,one,one_mul,eq,probe_apply,← py y]
  ac_rfl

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

variable {U V : Set E} {H : ℝ} {a : E → E → ℝ}

theorem inheritOrder (o : IsOpen V) (p q : E → E → ℂ)
    (eq : ∀ x ∈ V, p x = q x) (bd : LeftOrder univ q) : LeftOrder V p := by
  intro n m
  obtain ⟨C,b⟩ := bd n m
  refine ⟨C,?_⟩
  intro x hx ξ
  have germ : (fun y => iteratedFDeriv ℝ n (p y) ξ) =ᶠ[𝓝 x]
      fun y => iteratedFDeriv ℝ n (q y) ξ := by
    filter_upwards [o.eventually_mem hx] with y hy
    rw [eq y hy]
  rw [(germ.iteratedFDeriv ℝ m).self_of_nhds]
  exact b x (mem_univ _) ξ

theorem addTail (o : IsOpen V) (H : ℝ) (f g t : E → E → ℂ)
    (sf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ {ξ | H < ‖ξ‖}))
    (sg : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ {ξ | H < ‖ξ‖}))
    (bf : ChartTail univ H f) (bg : ChartTail univ H g)
    (eq : ∀ x ∈ V, ∀ ξ, t x ξ = f x ξ + g x ξ) : ChartTail V H t := by
  let w : Fin 2 → E → E → ℂ := ![f,g]
  apply aggregateTail Finset.univ H w _ _ t
  · intro x hx
    filter_upwards [o.eventually_mem hx] with y hy
    funext ξ
    rw [eq y hy,Fin.sum_univ_two]
    rfl
  · intro i _
    fin_cases i
    · exact sf
    · exact sg
  · intro i _
    fin_cases i
    · exact bf
    · exact bg

/-- Add the two different order-zero errors. The first is produced by
the reduction and the second comes from the original diagonal. Only
the second needs a high-frequency restriction. -/
theorem inheritTail (o : IsOpen U) (v : IsOpen V) (high : 1 ≤ H)
    (sa : ContDiffOn ℝ ∞ (uncurry a) (U ×ˢ {ξ : E | ξ ≠ 0}))
    (F : E → E → E → ℂ)
    (sm : ContDiffOn ℝ ∞ (fun z : E × E × E => F z.1 z.2.1 z.2.2) (U ×ˢ U ×ˢ univ))
    (tail : ChartTail U H (fun x ξ => F x x ξ - (a x ξ : ℂ)))
    (χ : SchwartzMap E ℂ) (cp : HasCompactSupport (χ : E → ℂ)) (su : tsupport (χ : E → ℂ) ⊆ U)
    (one : ∀ x ∈ V, χ x = 1)
    (p q : E → E → ℂ) (eq : ∀ x ∈ V, p x = q x)
    (err : ContDiff ℝ ∞ (uncurry (fun x ξ => q x ξ - cropped χ F x x ξ)))
    (zero : RadianOrderZeroSymbolSeminorms (fun x ξ => q x ξ - cropped χ F x x ξ)) :
    ChartTail V H (fun x ξ => p x ξ - (a x ξ : ℂ)) := by
  let f (x ξ : E) := q x ξ - cropped χ F x x ξ
  have bf : ChartTail univ H f := by
    intro n m
    obtain ⟨C,nc,c⟩ := zero.estimate n m
    exact ⟨⟨C,nc⟩,fun x _ ξ _ => c x ξ⟩
  let s (x ξ : E) := F x x ξ - (a x ξ : ℂ)
  have ss : ContDiffOn ℝ ∞ (uncurry s) (U ×ˢ {ξ | H < ‖ξ‖}) := by
    have diag : ContDiffOn ℝ ∞ (fun z : E × E => F z.1 z.1 z.2)
        (U ×ˢ {ξ | H < ‖ξ‖}) :=
      sm.comp (contDiffOn_fst.prodMk (contDiffOn_fst.prodMk contDiffOn_snd))
        (fun _ hz => ⟨hz.1,hz.1,mem_univ _⟩)
    have inc : U ×ˢ {ξ | H < ‖ξ‖} ⊆ U ×ˢ {ξ : E | ξ ≠ 0} := by
      intro z hz
      exact ⟨hz.1,norm_pos_iff.mp ((zero_lt_one.trans_le high).trans hz.2)⟩
    exact diag.sub (Complex.ofRealCLM.contDiff.comp_contDiffOn (sa.mono inc))
  apply addTail v H f (fun x ξ => χ x * s x ξ) _ err.contDiffOn
    (windowTailSmooth U o χ cp su H s ss) bf (windowTail U o χ cp su H s ss tail)
  intro x hx ξ
  simp only [f,s,cropped,eq x hx,one x hx,one_mul,sub_add_sub_cancel]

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

/-- An ordinary local two-point quantization, specified before any
choice of spatial cutoff. The equation is tested only on compact inputs. -/
def LocalAmplitude (Ω : Set E) (a : E → E → ℝ) (B : ChartOp) : Prop :=
  ∀ D : Set E, IsCompact D → D ⊆ Ω →
    ∃ (U : Set E) (H : ℝ) (F : E → E → E → ℂ), IsOpen U ∧ D ⊆ U ∧ U ⊆ Ω ∧ 1 ≤ H ∧
      ContDiffOn ℝ ∞ (fun z : E × E × E => F z.1 z.2.1 z.2.2) (U ×ˢ U ×ˢ univ) ∧
      ChartOrderOne U F ∧ ChartTail U H (fun x ξ => F x x ξ - (a x ξ : ℂ)) ∧
      ∀ u : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) → tsupport (u : E → ℂ) ⊆ U →
        ∀ x ∈ U, B u x = chartIntegral F u x

theorem amplitudeToProbe
    (sa : ContDiffOn ℝ ∞ (uncurry a) (Ω ×ˢ {ξ : E | ξ ≠ 0}))
    (h : LocalAmplitude Ω a B) : ProbeOrderOne Ω a B := by
  intro D cp sub
  obtain ⟨U,H,F,o,du,uΩ,high,sm,ord,tail,action⟩ := h D cp sub
  obtain ⟨ρ,sρ,cρ,su,V,v,dv,vu,e⟩ := AnalysisFormalization.P01.exists_projectedChartCutoff cp o du
  let r : ProbeCut Ω := ⟨ρ,sρ,cρ,su.trans uΩ⟩
  have hc : HasCompactSupport (fun x : E => (ρ x : ℂ)) := cρ.comp_left Complex.ofReal_zero
  let χ := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp sρ)
  have eq (x : E) : χ x = (r.ρ x : ℂ) := rfl
  have one (x : E) (hx : x ∈ V) : χ x = 1 :=
    (congrArg Complex.ofReal (show ρ x = 1 from e hx)).trans Complex.ofReal_one
  have inside : tsupport (χ : E → ℂ) ⊆ U := by
    apply Subset.trans _ su
    apply closure_mono
    intro x hx hz
    exact hx ((congrArg Complex.ofReal hz).trans Complex.ofReal_zero)
  obtain ⟨R,amp,est⟩ := croppedData o F sm ord χ hc inside
  let p := compactRadianReducedAmplitudeSymbol (cropped χ F) R R amp
  obtain ⟨sp,bd,reg,zero⟩ := reducedOrders _ _ amp est
  have agree (x) (hx : x ∈ V) : total B r x = p x := by
    refine funext (readSymbol F χ r eq R amp x (one x hx) ?_)
    intro q
    have hs : tsupport (probe r q : E → ℂ) ⊆ U := by
      apply Subset.trans _ su
      apply closure_mono
      intro y hy hz
      apply hy
      change ρ y = 0 at hz
      change (ρ y : ℂ) * patchFourierPhase q y = 0
      rw [hz,Complex.ofReal_zero,zero_mul]
    exact action _ (probe_support r q).1 hs x (vu hx)
  refine ⟨V,r,H,v,dv,vu.trans uΩ,fun _ hx => e hx,high,?_,inheritOrder v _ p agree bd,?_⟩
  · exact sp.contDiffOn.congr (fun z hz => congrFun (agree z.1 hz.1) z.2)
  · exact inheritTail o v high (sa.mono (Set.prod_mono uΩ (Set.Subset.refl _)))
      F sm tail χ hc inside one _ p agree reg zero

end AnalysisFormalization.QuantitativeFreezing.AmplitudeReduction

end
