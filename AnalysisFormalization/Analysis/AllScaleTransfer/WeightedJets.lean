module

public import AnalysisFormalization.Analysis.AllScaleTransfer.FixedAnnularCutoff
public import AnalysisFormalization.Analysis.FrozenTransport.GaugeCorrection.CompactParameterIntegral

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3800
set_option maxHeartbeats 2400000
namespace AnalysisFormalization.Analysis.CapProfileJets
open Set Filter MeasureTheory
open scoped ContDiff Topology Interval

variable {I X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {w : I → ℝ} {N : ℕ}

structure Jets (w : I → ℝ) (N : ℕ) (f : I → X → Y) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  bound : ∀ K : Set X, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ i x, x ∈ K → ∀ n : ℕ, n ≤ N → ‖iteratedFDeriv ℝ n (f i) x‖ ≤ C * w i

end AnalysisFormalization.Analysis.CapProfileJets

end

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3800
set_option maxHeartbeats 2400000
namespace AnalysisFormalization.Analysis.CapProfileJets
open Set Filter MeasureTheory
open scoped ContDiff Topology Interval

variable {I X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {w : I → ℝ} {N : ℕ}

open AnalysisFormalization.A05.BoxFourier
namespace Jets

theorem deriv {f : I → X → Y} (hf : Jets w (N+1) f) :
    Jets w N (fun i => fderiv ℝ (f i)) := by
  refine ⟨fun i => (hf.smooth i).fderiv_right (by simp),?_⟩
  intro K hK
  obtain ⟨C,hC,b⟩ := hf.bound K hK
  refine ⟨C,hC,fun i x hx n hn => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact b i x hx _ (Nat.succ_le_succ hn)

theorem truncate {f : I → X → Y} {M : ℕ} (hf : Jets w N f) (h : M ≤ N) :
    Jets w M f := by
  refine ⟨hf.smooth,?_⟩
  intro K hK
  obtain ⟨C,hC,b⟩ := hf.bound K hK
  exact ⟨C,hC,fun i x hx n hn => b i x hx n (hn.trans h)⟩

theorem sub {f g : I → X → Y} (hf : Jets w N f) (hg : Jets w N g) :
    Jets w N (fun i x => f i x - g i x) := by
  refine ⟨fun i => (hf.smooth i).sub (hg.smooth i),?_⟩
  intro K hK
  obtain ⟨C,hC,b⟩ := hf.bound K hK
  obtain ⟨D,hD,d⟩ := hg.bound K hK
  refine ⟨C+D,add_nonneg hC hD,fun i x hx n hn => ?_⟩
  change ‖iteratedFDeriv ℝ n (f i - g i) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((hf.smooth i).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    ((hg.smooth i).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (b i x hx n hn) (d i x hx n hn))

theorem post {f : I → X → Y} (hf : Jets w N f) (L : Y →L[ℝ] Z) :
    Jets w N (fun i x => L (f i x)) := by
  refine ⟨fun i => L.contDiff.comp (hf.smooth i),?_⟩
  intro K hK
  obtain ⟨C,hC,b⟩ := hf.bound K hK
  refine ⟨‖L‖ * C,by positivity,fun i x hx n hn => ?_⟩
  rw [mul_assoc]
  exact (L.norm_iteratedFDeriv_comp_left (n := n) (hf.smooth i).contDiffAt
    (WithTop.coe_le_coe.mpr le_top)).trans
      (mul_le_mul_of_nonneg_left (b i x hx n hn) (norm_nonneg _))

/-- Compose with a common smooth change of variables. No derivative is taken
with respect to the index i which labels the varying test. -/
theorem pre {f : I → Y → Z} (hf : Jets w N f) (g : X → Y) (hg : ContDiff ℝ ∞ g) :
    Jets w N (fun i x => f i (g x)) := by
  refine ⟨fun i => (hf.smooth i).comp hg,?_⟩
  intro K hK
  obtain ⟨C,hC,b⟩ := hf.bound _ (hK.image hg.continuous)
  obtain ⟨D,hD,d⟩ := exists_compact_contDiffOn_jet_bound hK isOpen_univ (subset_univ _) hg.contDiffOn N
  have h1 : 1 ≤ 1+D := by linarith
  refine ⟨(N.factorial:ℝ) * C * (1+D)^N,by positivity,fun i x hx n hn => ?_⟩
  have out (j : ℕ) (hj : j ≤ n) := b i (g x) ⟨x,hx,rfl⟩ j (hj.trans hn)
  have inn (j : ℕ) (hj : 1 ≤ j) (hs : j ≤ n) :
      ‖iteratedFDeriv ℝ j g x‖ ≤ (1+D)^j :=
    (d j (hs.trans hn) x hx).trans ((by linarith : D ≤ 1+D).trans (le_self_pow₀ h1 (by omega)))
  have hp : 0 ≤ C * w i := (norm_nonneg _).trans (out 0 (Nat.zero_le n))
  refine (norm_iteratedFDeriv_comp_le (hf.smooth i) hg (n:=n)
    (WithTop.coe_le_coe.mpr le_top) x out inn).trans ?_
  calc
    _ ≤ (N.factorial:ℝ) * (C * w i) * (1+D)^N :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hn) hp)
        (pow_le_pow_right₀ h1 hn) (by positivity) (by positivity)
    _ = _ := by ring

private theorem leibniz {f : I → X → Y} {g : X → Z}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (h : I → X → W)
    (hf : Jets w N f) (hg : ContDiff ℝ ∞ g) (hs : ∀ i, ContDiff ℝ ∞ (h i))
    (bound : ∀ i x n, n ≤ N → ‖iteratedFDeriv ℝ n (h i) x‖ ≤ ∑ j ∈ Finset.range (n+1),
      (n.choose j:ℝ) * ‖iteratedFDeriv ℝ j (f i) x‖ * ‖iteratedFDeriv ℝ (n-j) g x‖) :
    Jets w N h := by
  refine ⟨hs,?_⟩
  intro K hK
  obtain ⟨C,hC,b⟩ := hf.bound K hK
  obtain ⟨D,hD,d⟩ := exists_compact_contDiffOn_jet_bound hK isOpen_univ (subset_univ _) hg.contDiffOn N
  refine ⟨(2:ℝ)^N*C*D,by positivity,fun i x hx n hn => ?_⟩
  have hp : 0 ≤ C * w i := (norm_nonneg _).trans (b i x hx 0 (Nat.zero_le N))
  refine (bound i x n hn).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*(C*w i)*D := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hle : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (b i x hx j (hle.trans hn)) (by positivity))
        (d _ ((Nat.sub_le n j).trans hn) x hx) (norm_nonneg _) (by positivity)
    _ = (2:ℝ)^n*(C*w i)*D := by
      rw [← Finset.sum_mul,← Finset.sum_mul]
      have e : (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)) = 2^n := by exact_mod_cast Nat.sum_range_choose n
      rw [e]
    _ ≤ (2:ℝ)^N*(C*w i)*D := by gcongr; norm_num
    _ = _ := by ring

theorem applyTo {f : I → X → Y →L[ℝ] Z} (hf : Jets w N f) (g : X → Y) (hg : ContDiff ℝ ∞ g) :
    Jets w N (fun i x => f i x (g x)) :=
  leibniz _ hf hg (fun i => (hf.smooth i).clm_apply hg)
    (fun i x n _ => norm_iteratedFDeriv_clm_apply (hf.smooth i) hg x (n:=n)
      (WithTop.coe_le_coe.mpr le_top))

theorem times {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {f : I → X → A}
    (hf : Jets w N f) (g : X → A) (hg : ContDiff ℝ ∞ g) :
    Jets w N (fun i x => f i x * g x) :=
  leibniz _ hf hg (fun i => (hf.smooth i).mul hg)
    (fun i x n _ => norm_iteratedFDeriv_mul_le (hf.smooth i) hg x (n:=n)
      (WithTop.coe_le_coe.mpr le_top))

end Jets
end AnalysisFormalization.Analysis.CapProfileJets

end

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3800
set_option maxHeartbeats 2400000
namespace AnalysisFormalization.Analysis.CapProfileJets

open Set Filter MeasureTheory Metric AnalysisFormalization.A03
open AnalysisFormalization.Analysis.CarlesonEmbedding (contDiff_firstPartialJet)
open scoped ContDiff Topology Interval

private theorem jet_first_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (n : ℕ) (x : X) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (fun y => F (y,t)) x‖ ≤ ‖iteratedFDeriv ℝ n F (x,t)‖ := by
  let e : X →ₗᵢ[ℝ] X × ℝ := ⟨(ContinuousLinearMap.inl ℝ X ℝ).toLinearMap, by
    intro y
    simp [Prod.norm_def]⟩
  let G : X × ℝ → ℝ := fun p => F (p + (0,t))
  have hG : ContDiff ℝ ∞ G := hF.comp (contDiff_id.add contDiff_const)
  have hOrder : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have base := e.toContinuousLinearMap.iteratedFDeriv_comp_right hG x hOrder
  have he : G ∘ e.toContinuousLinearMap = fun y => F (y,t) := by
    funext y
    change F ((y, 0) + (0, t)) = F (y,t)
    simp
  rw [he] at base
  have shift : iteratedFDeriv ℝ n G (e x) = iteratedFDeriv ℝ n F (x,t) := by
    change iteratedFDeriv ℝ n (fun p => F (p + (0,t))) (x,0) = _
    rw [iteratedFDeriv_comp_add_right]
    simp
  change iteratedFDeriv ℝ n (fun y => F (y,t)) x =
    (iteratedFDeriv ℝ n G (e x)).compContinuousLinearMap (fun _ => e.toContinuousLinearMap) at base
  rw [base, shift]
  exact ContinuousMultilinearMap.norm_compContinuous_linearIsometry_le _ _

private theorem jet_interval_eq {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {F : X × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (n : ℕ) (x : X) :
    iteratedFDeriv ℝ n (fun y => ∫ t in (0:ℝ)..1, F (y,t)) x =
      ∫ t in (0:ℝ)..1, iteratedFDeriv ℝ n (fun y => F (y,t)) x := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have hμ : μ univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Ioc_subset_Icc_self).trans_lt
      (isCompact_Icc.measure_lt_top (μ := (volume : Measure ℝ)))
  have : IsFiniteMeasure μ := ⟨hμ⟩
  let s : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hs : Continuous s := continuous_const.max (continuous_const.min continuous_id)
  have mem (t : ℝ) : s t ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have id_on (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : s t = t := by
    simp only [s, min_eq_right ht.2, max_eq_right ht.1.le]
  let G (y : X) (t : ℝ) := F (y,s t)
  let J (k : ℕ) : X × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k => X) ℝ :=
    fun p => iteratedFDeriv ℝ k (fun y => F (y,p.2)) p.1
  have hJ (k : ℕ) : Continuous (J k) := (contDiff_firstPartialJet hF k).continuous
  have dom : DominatedIntegralJets μ G := by
    constructor
    · exact fun _ => hF.comp (contDiff_id.prodMk contDiff_const)
    · intro k y
      exact ((hJ k).comp ((continuous_const (y := y)).prodMk hs)).aestronglyMeasurable
    · intro k y
      obtain ⟨B, _, hB⟩ :=
        (((isCompact_closedBall y 1).prod isCompact_Icc).image (hJ k)).isBounded.exists_pos_norm_le
      refine ⟨1, zero_lt_one, fun _ => B, integrable_const _, ?_⟩
      intro z hz t
      have point : (z,s t) ∈ closedBall y 1 ×ˢ Icc (0:ℝ) 1 :=
        ⟨ball_subset_closedBall hz, mem t⟩
      exact hB (J k (z,s t)) (mem_image_of_mem (J k) point)
  have same (y : X) : (∫ t in (0:ℝ)..1, F (y,t)) = ∫ t, G y t ∂μ := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [G, id_on t ht]
  rw [funext same, iteratedFDeriv_integral_eq_of_dominated_jets μ G dom,
    intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [G, id_on t ht]

/-- A parameter integral on a segment preserves the order and the weight
of the compact frequency derivative bounds. -/
theorem Jets.integral {I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {w : I → ℝ} {N : ℕ} {f : I → X × ℝ → ℝ} (hf : Jets w N f) :
    Jets w N (fun i x => ∫ t in (0:ℝ)..1, f i (x,t)) := by
  refine ⟨fun i => V08.contDiff_unitIntervalIntegral (f i) (hf.smooth i), ?_⟩
  intro K hK
  obtain ⟨C,hC,bound⟩ := hf.bound (K ×ˢ Icc (0:ℝ) 1) (hK.prod isCompact_Icc)
  refine ⟨C,hC,?_⟩
  intro i x hx n hn
  rw [jet_interval_eq (hf.smooth i)]
  have h (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ n (fun y => f i (y,t)) x‖ ≤ C * w i := by
    rw [uIoc_of_le zero_le_one] at ht
    exact (jet_first_le (hf.smooth i) n x t).trans
      (bound i (x,t) ⟨hx,Ioc_subset_Icc_self ht⟩ n hn)
  simpa using (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun t => iteratedFDeriv ℝ n (fun y => f i (y,t)) x) (C := C * w i) h)

end AnalysisFormalization.Analysis.CapProfileJets

end
