module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.LeftSymbolJets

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

/-- The given operator is tested on compact inputs in the chart only.
No oscillatory integral formula, kernel, or continuity in a test-function
topology is included. -/
structure SymmetricTest (Ω : Set E) (B : ChartOp) : Prop where
  continuous : ∀ u : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) →
    tsupport (u : E → ℂ) ⊆ Ω → ContinuousOn (B u) Ω
  pair : ∀ u v : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) →
    tsupport (u : E → ℂ) ⊆ Ω → HasCompactSupport (v : E → ℂ) →
    tsupport (v : E → ℂ) ⊆ Ω →
    (∫ x, conj (v x) * B u x) = ∫ x, conj (B v x) * u x

def PreservesReal (Ω : Set E) (B : ChartOp) : Prop :=
  ∀ u : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) →
    tsupport (u : E → ℂ) ⊆ Ω → (∀ x, conj (u x) = u x) →
    ∀ x ∈ Ω, conj ((-Complex.I) * B u x) = (-Complex.I) * B u x

structure ProbeCut (Ω : Set E) where
  ρ : E → ℝ
  smooth : ContDiff ℝ ∞ ρ
  compact : HasCompactSupport ρ
  inside : tsupport ρ ⊆ Ω

variable {Ω : Set E}

theorem phaseSmooth (ξ : E) : ContDiff ℝ ∞ (patchFourierPhase ξ) := by
  have h := (AnalysisFormalization.Analysis.CarlesonEmbedding.fourier_phase_contDiff_and_derivative_bound ξ).1
  change ContDiff ℝ ∞ (fun x : E => patchFourierPhase ξ x)
  simpa only [Real.fourierChar_apply, patchFourierPhase,
    AnalysisFormalization.Microlocal.Overlap.baseFourierPhase, tau] using h

/-- The probe parameter uses cycles, matching the Fourier transform. -/
def probe (r : ProbeCut Ω) (ξ : E) : SchwartzMap E ℂ :=
  let cp : HasCompactSupport (fun x => (r.ρ x : ℂ)) := r.compact.comp_left Complex.ofReal_zero
  let h : HasCompactSupport (fun x => (r.ρ x : ℂ) * patchFourierPhase ξ x) := cp.mul_right
  h.toSchwartzMap ((Complex.ofRealCLM.contDiff.comp r.smooth).mul (phaseSmooth ξ))

theorem probe_apply (r : ProbeCut Ω) (ξ x : E) :
    probe r ξ x = (r.ρ x : ℂ) * patchFourierPhase ξ x := rfl

theorem probe_support (r : ProbeCut Ω) (ξ : E) :
    HasCompactSupport (probe r ξ : E → ℂ) ∧ tsupport (probe r ξ : E → ℂ) ⊆ Ω := by
  have h : tsupport (probe r ξ : E → ℂ) ⊆ tsupport r.ρ := by
    apply closure_mono
    intro x hx h
    apply hx
    change r.ρ x = 0 at h
    rw [probe_apply,h,Complex.ofReal_zero,zero_mul]
  exact ⟨r.compact.of_isClosed_subset (isClosed_tsupport _) h,h.trans r.inside⟩

/-- Intrinsic cut-input total symbol in radian coordinates. -/
def total (B : ChartOp) (r : ProbeCut Ω) (x η : E) : ℂ :=
  patchFourierPhase (-(tau⁻¹ • η)) x * B (probe r (tau⁻¹ • η)) x

/-- The only order-one bounds imposed on the operator concern its responses
to localized exponentials. No estimate on a three-variable amplitude occurs. -/
def LeftOrder (U : Set E) (p : E → E → ℂ) : Prop :=
  ∀ n m : ℕ, ∃ C : ℝ≥0, ∀ x ∈ U, ∀ ξ : E,
    (1+‖ξ‖)^n * ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (p y) ξ) x‖ ≤
      C * (1+‖ξ‖)

def ProbeOrderOne (Ω : Set E) (a : E → E → ℝ) (B : ChartOp) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ Ω →
    ∃ (U : Set E) (r : ProbeCut Ω) (H : ℝ), IsOpen U ∧ K ⊆ U ∧ U ⊆ Ω ∧
      (∀ x ∈ U, r.ρ x = 1) ∧ 1 ≤ H ∧
      ContDiffOn ℝ ∞ (uncurry (total B r)) (U ×ˢ univ) ∧
      LeftOrder U (total B r) ∧ ChartTail U H (fun x ξ => total B r x ξ - (a x ξ : ℂ))

theorem cancelPhase (B : ChartOp) (r : ProbeCut Ω) (x ξ : E) :
    patchFourierPhase ξ x * total B r x (tau • ξ) = B (probe r ξ) x := by
  have nz : tau ≠ 0 := ne_of_gt (mul_pos (by norm_num) Real.pi_pos)
  rw [total,inv_smul_smul₀ nz,← mul_assoc,mul_comm (patchFourierPhase ξ x),
    patch_fourier_phase_neg_mul,one_mul]

theorem probeIntegrand (B : ChartOp) (r : ProbeCut Ω) (u : SchwartzMap E ℂ) (x ξ : E) :
    chartIntegrand (fun x _ η => total B r x η) u x ξ =
    B (probe r ξ) x * 𝓕 (u : E → ℂ) ξ := by
  rw [chartIntegrand,← cancelPhase B r x ξ,radian_fourier_phase_neg_integral,mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ac_rfl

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

/-- Integrate a test against a physical action. The compact support in x
and the local integrable envelope in frequency justify Fubini. -/
theorem shiftTest {U : Set E} (op : IsOpen U) (F : E → E → E → ℂ)
    (sm : ContDiffOn ℝ ∞ (fun z : E × E × E => F z.1 z.2.1 z.2.2) (U ×ˢ U ×ˢ univ))
    (est : ChartOrderOne U F) (u : SchwartzMap E ℂ)
    (cu : HasCompactSupport (u : E → ℂ)) (hu : tsupport (u : E → ℂ) ⊆ U)
    (φ : E → ℝ) (sφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) (hφ : tsupport φ ⊆ U) :
    (∫ x : E, φ x • chartIntegral F u x) =
      ∫ ξ : E, ∫ x : E, φ x • chartIntegrand F u x ξ := by
  obtain ⟨g,w,cg,wi,bg,same⟩ := chartIntegrand_localModel U op F sm est u cu hu
    (tsupport φ) cφ.isCompact hφ
  let h (x ξ : E) := φ x • g x ξ
  have he (x ξ : E) : φ x • chartIntegrand F u x ξ = h x ξ := by
    by_cases hx : x ∈ tsupport φ
    · rw [(same x hx).self_of_nhds]
    · simp only [h,image_eq_zero_of_notMem_tsupport hx,zero_smul]
  have ih : Integrable (uncurry h) (volume.prod volume) := by
    have c : Continuous (uncurry h) := (sφ.continuous.comp continuous_fst).smul cg
    apply (((sφ.continuous.integrable_of_hasCompactSupport cφ).norm.mul_prod wi)).mono'
      c.aestronglyMeasurable
    filter_upwards with z
    change ‖φ z.1 • g z.1 z.2‖ ≤ ‖φ z.1‖ * w z.2
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (bg _ _) (norm_nonneg _)
  simp_rw [chartIntegral,← integral_smul,he]
  exact integral_integral_swap ih

/-- Inverse Fourier synthesis under an integrable functional. Both
pairings use the cycle form of the Fourier transform. -/
theorem inversePair (v : E → ℂ) (cv : Continuous v) (iv : Integrable v volume)
    (u : SchwartzMap E ℂ) :
    (∫ ξ : E, (∫ x : E, v x * patchFourierPhase ξ x) * 𝓕 (u : E → ℂ) ξ) =
      ∫ x : E, v x * u x := by
  let f := SchwartzMap.fourierTransformCLM ℂ u
  have inv (x : E) : (∫ ξ, patchFourierPhase ξ x * 𝓕 (u : E → ℂ) ξ) = u x := by
    have eq := congrFun (u.continuous.fourierInv_fourier_eq u.integrable f.integrable) x
    rw [Real.fourierInv_eq'] at eq
    simpa only [AnalysisFormalization.Microlocal.Overlap.baseFourierPhase,tau,smul_eq_mul] using eq
  let h (ξ x : E) := v x * patchFourierPhase ξ x * f ξ
  have c : Continuous (uncurry h) :=
    ((cv.comp continuous_snd).mul patch_fourier_phase_continuous).mul (f.continuous.comp continuous_fst)
  have ih : Integrable (uncurry h) (volume.prod volume) := by
    apply (f.integrable.norm.mul_prod iv.norm).mono' c.aestronglyMeasurable
    filter_upwards with z
    change ‖v z.2 * patchFourierPhase z.1 z.2 * f z.1‖ ≤ ‖f z.1‖ * ‖v z.2‖
    rw [norm_mul,norm_mul,patch_fourier_phase_norm,mul_one,mul_comm]
  calc
    _ = ∫ ξ : E, ∫ x : E, h ξ x := by
      apply integral_congr_ae
      filter_upwards with ξ
      unfold h
      rw [integral_mul_const]
      rfl
    _ = ∫ x : E, ∫ ξ : E, h ξ x := integral_integral_swap ih
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      change (∫ ξ, v x * patchFourierPhase ξ x * 𝓕 (u : E → ℂ) ξ) = _
      simp_rw [mul_assoc,integral_const_mul,inv]

/-- Compact restriction of a chart function, including at the boundary
of the chart where no regularity of the original values is assumed. -/
theorem compactPair {Ω : Set E} (op : IsOpen Ω) (r : ProbeCut Ω) (v : E → ℂ)
    (cv : ContinuousOn v Ω) :
    let q := fun x => conj (v x) * (r.ρ x : ℂ)
    Continuous q ∧ Integrable q volume := by
  intro q
  have c : Continuous q := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport r.ρ
    · have cc := cv.continuousAt (op.mem_nhds (r.inside hx))
      exact (continuous_star.continuousAt.comp cc).mul
        (Complex.continuous_ofReal.comp r.smooth.continuous).continuousAt
    · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport r.ρ).isOpen_compl.mem_nhds hx] with y hy
      simp only [q,image_eq_zero_of_notMem_tsupport hy,Complex.ofReal_zero,mul_zero]
  have cp : HasCompactSupport (fun x => (r.ρ x : ℂ)) := r.compact.comp_left Complex.ofReal_zero
  exact ⟨c,c.integrable_of_hasCompactSupport (show HasCompactSupport q from cp.mul_left)⟩

end AnalysisFormalization.QuantitativeFreezing.TestSymbols

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 6000
namespace AnalysisFormalization.QuantitativeFreezing.TestSymbols
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open AnalysisFormalization.QuantitativeFreezing.ChartModel AnalysisFormalization.QuantitativeFreezing.Localization
open scoped ContDiff ENNReal NNReal Topology FourierTransform ComplexConjugate BigOperators

variable {Ω U : Set E} {B : ChartOp}

/-- The test on the left is real, but the symmetry hypothesis applies to
complex probes. The support conditions localize both sides to the chart. -/
theorem moveTest (h : SymmetricTest Ω B)
    (φ : E → ℝ) (sφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) (hφ : tsupport φ ⊆ Ω) :
    ∃ v : SchwartzMap E ℂ, ContinuousOn (B v) Ω ∧
      ∀ u : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) → tsupport (u : E → ℂ) ⊆ Ω →
        (∫ x, φ x • B u x) = ∫ x, conj (B v x) * u x := by
  have cv : HasCompactSupport (fun x => (φ x : ℂ)) := cφ.comp_left Complex.ofReal_zero
  let v := cv.toSchwartzMap (Complex.ofRealCLM.contDiff.comp sφ)
  have sv : tsupport (v : E → ℂ) ⊆ Ω := by
    refine Subset.trans (closure_mono ?_) hφ
    intro x hx hz
    exact hx ((congrArg Complex.ofReal hz).trans Complex.ofReal_zero)
  refine ⟨v,h.continuous v cv sv,?_⟩
  intro u cu su
  rw [← h.pair u v cu su cv sv]
  apply integral_congr_ae
  filter_upwards with x
  change φ x • B u x = conj (φ x : ℂ) * B u x
  rw [Complex.conj_ofReal,Complex.real_smul]

theorem liftSmooth (p : E → E → ℂ)
    (sm : ContDiffOn ℝ ∞ (uncurry p) (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : E × E × E => p z.1 z.2.2) (U ×ˢ U ×ˢ univ) := by
  let π : E × E × E → E × E := fun z => (z.1,z.2.2)
  have smooth : ContDiff ℝ ∞ π := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have maps : MapsTo π (U ×ˢ U ×ˢ univ) (U ×ˢ univ) := fun _ hz => ⟨hz.1,mem_univ _⟩
  exact sm.comp smooth.contDiffOn maps

/-- Pairing recovery from the cut exponential responses alone. -/
theorem weakRecovery (op : IsOpen Ω) (h : SymmetricTest Ω B)
    (o : IsOpen U) (sub : U ⊆ Ω) (r : ProbeCut Ω) (one : ∀ x ∈ U, r.ρ x = 1)
    (sm : ContDiffOn ℝ ∞ (uncurry (total B r)) (U ×ˢ univ)) (bd : LeftOrder U (total B r))
    (u : SchwartzMap E ℂ) (cu : HasCompactSupport (u : E → ℂ)) (su : tsupport (u : E → ℂ) ⊆ U) :
    WeakOn U (chartIntegral (fun x _ ξ => total B r x ξ) u) (B u) := by
  intro φ sφ cφ hφ
  obtain ⟨v,cv,mv⟩ := moveTest h φ sφ cφ (hφ.trans sub)
  let q := fun x => conj (B v x) * (r.ρ x : ℂ)
  obtain ⟨cq,iq⟩ := compactPair op r (B v) cv
  have cs := liftSmooth (total B r) sm
  rw [shiftTest o (fun x _ ξ => total B r x ξ) cs (leftJets o (total B r) sm bd) u cu su φ sφ cφ hφ,
    mv u cu (su.trans sub)]
  calc
    _ = ∫ ξ : E, (∫ x : E, q x * patchFourierPhase ξ x) * 𝓕 (u : E → ℂ) ξ := by
      apply integral_congr_ae
      filter_upwards with ξ
      have flip : (∫ x, φ x • B (probe r ξ) x) = ∫ x, q x * patchFourierPhase ξ x := by
        rw [mv _ (probe_support r ξ).1 (probe_support r ξ).2]
        simp only [probe_apply,q,mul_assoc]
      rw [← flip, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with x
      rw [probeIntegrand,smul_mul_assoc]
    _ = ∫ x, q x * u x := inversePair q cq iq u
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ tsupport (u : E → ℂ)
      · simp only [q,one x (su hx),Complex.ofReal_one,mul_one]
      · simp only [image_eq_zero_of_notMem_tsupport hx,mul_zero]

/-- Continuity of the given representative turns the weak identity into
a pointwise equality on the entire open set. -/
theorem recover (op : IsOpen Ω) (h : SymmetricTest Ω B)
    (o : IsOpen U) (sub : U ⊆ Ω) (r : ProbeCut Ω) (one : ∀ x ∈ U, r.ρ x = 1)
    (sm : ContDiffOn ℝ ∞ (uncurry (total B r)) (U ×ˢ univ)) (bd : LeftOrder U (total B r))
    (u : SchwartzMap E ℂ) (cu : HasCompactSupport (u : E → ℂ)) (su : tsupport (u : E → ℂ) ⊆ U) :
    EqOn (B u) (chartIntegral (fun x _ ξ => total B r x ξ) u) U := by
  have cs := liftSmooth (total B r) sm
  have c := chartIntegral_continuousOn U o (fun x _ ξ => total B r x ξ) cs (leftJets o (total B r) sm bd) u cu su
  exact ((weakOn_iff o c ((h.continuous u cu (su.trans sub)).mono sub)).mp
    (weakRecovery op h o sub r one sm bd u cu su)).symm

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

/-- The output is smooth on the whole chart. The localization may be
chosen after both the input support and the evaluation point. -/
theorem smoothOnChart (op : IsOpen Ω) (h : SymmetricTest Ω B) (s : ProbeOrderOne Ω a B)
    (u : SchwartzMap E ℂ) (cu : HasCompactSupport (u : E → ℂ)) (su : tsupport (u : E → ℂ) ⊆ Ω) :
    ContDiffOn ℝ ∞ (B u) Ω := by
  intro x hx
  obtain ⟨U,r,H,o,sub,inside,one,_,sm,bd,_⟩ :=
    s _ (cu.isCompact.insert x) (insert_subset hx su)
  have hxU := sub (mem_insert x _)
  have suU : tsupport (u : E → ℂ) ⊆ U := fun y hy => sub (mem_insert_of_mem x hy)
  have eq := recover op h o inside r one sm bd u cu suU
  apply ContDiffAt.contDiffWithinAt
  exact ((leftSmooth o (total B r) sm bd u).contDiffAt (o.mem_nhds hxU)).congr_of_eventuallyEq
    (Filter.mem_of_superset (o.mem_nhds hxU) fun _ hy => eq hy)

theorem realSmooth (op : IsOpen Ω) (h : SymmetricTest Ω B)
    (s : ProbeOrderOne Ω a B) (re : PreservesReal Ω B) : SmoothRealSkewOn Ω B :=
  fun u cu su => ⟨smoothOnChart op h s u cu su, re u cu su⟩

/-- On each compact subset of the chart a single left symbol works
simultaneously for every test input. Its off-diagonal values are included
in the left action. Here the additional kernel can be set to zero. -/
theorem compactModel (op : IsOpen Ω) (h : SymmetricTest Ω B)
    (s : ProbeOrderOne Ω a B) : OrderOneOn Ω a B := by
  intro K ck sub
  obtain ⟨U,r,H,o,inside,inc,one,high,sm,bd,tail⟩ := s K ck sub
  refine ⟨H,fun x _ ξ => total B r x ξ,fun _ _ => 0,high,
    (liftSmooth (total B r) sm).mono (Set.prod_mono inside (Set.prod_mono inside (Set.Subset.refl _))),
    ?_,?_,contDiffOn_const,?_⟩
  · intro k
    obtain ⟨C,hC⟩ := leftJets o (total B r) sm bd k
    exact ⟨C,fun x hx y hy => hC x (inside hx) y (inside hy)⟩
  · intro n m
    obtain ⟨C,hC⟩ := tail n m
    exact ⟨C,fun x hx => hC x (inside hx)⟩
  · intro u su x hx
    have cu : HasCompactSupport (u : E → ℂ) := ck.of_isClosed_subset (isClosed_tsupport _) su
    have eq := recover op h o inc r one sm bd u cu (su.trans inside) (inside hx)
    simpa only [compactKernelAction,zero_mul,integral_zero,add_zero] using eq

end AnalysisFormalization.QuantitativeFreezing.TestSymbols

end
