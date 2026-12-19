module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.LocalKernelAction

@[expose] public section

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

def cutPrincipal (η : E → ℝ) (a : E → E → ℝ) (x ξ : E) : ℝ := η x ^ 2 * a x ξ

def cutOperator (χ : SchwartzMap E ℂ) (B : ChartOp) (u : SchwartzMap E ℂ) (x : E) : ℂ :=
  χ x * B (energyProduct χ u) x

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

open AnalysisFormalization.P01 (exists_projectedChartCutoff)

structure Plateau (Ω S : Set E) (R : ℝ) where
  η : E → ℝ
  χ : SchwartzMap E ℂ
  limit : ℝ
  pos : 0 < limit
  smooth : ContDiff ℝ ∞ η
  eq : ∀ x, χ x = (η x : ℂ)
  compact : HasCompactSupport (χ : E → ℂ)
  inside : tsupport (χ : E → ℂ) ⊆ Ω
  one : ∀ c ∈ S, ∀ ℓ : ℝ, ℓ ≤ limit → ∀ x ∈ ball c (R * ℓ), η x = 1

variable {Ω S : Set E} {R : ℝ}

theorem hasPlateau (op : IsOpen Ω) (comp : IsCompact S) (sub : S ⊆ Ω) (hR : 0 < R) :
    Nonempty (Plateau Ω S R) := by
  obtain ⟨η,sm,cp,within,V,opV,inV,_,one⟩ := exists_projectedChartCutoff comp op sub
  obtain ⟨δ,hδ,area⟩ := comp.exists_thickening_subset_open opV inV
  have hc : HasCompactSupport (fun x : E => (η x : ℂ)) := cp.comp_left Complex.ofReal_zero
  let χ := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp sm)
  have inc : tsupport (χ : E → ℂ) ⊆ tsupport η := by
    apply closure_mono
    intro x hx
    change (η x : ℂ) ≠ 0 at hx
    exact fun h => hx ((congrArg Complex.ofReal h).trans Complex.ofReal_zero)
  refine ⟨⟨η,χ,δ/R,div_pos hδ hR,sm,fun _ => rfl,hc,inc.trans within,?_⟩⟩
  intro c h ℓ le x hx
  have gap : R*ℓ ≤ δ := by rw [mul_comm]; exact (le_div_iff₀ hR).mp le
  exact one (area (ball_subset_thickening h δ (ball_subset_ball gap hx)))

variable (p : Plateau Ω S R)

theorem Plateau.vanish {x : E} (hx : x ∉ Ω) : p.η x = 0 := by
  have h : p.χ x = 0 := image_eq_zero_of_notMem_tsupport (fun y => hx (p.inside y))
  simpa only [p.eq,Complex.ofReal_eq_zero] using h

theorem Plateau.punctured (op : IsOpen Ω) (a : E → E → ℝ)
    (sm : ContDiffOn ℝ ∞ (uncurry a) (Ω ×ˢ {ξ : E | ξ ≠ 0})) :
    ContDiffOn ℝ ∞ (uncurry (cutPrincipal p.η a)) (univ ×ˢ {ξ : E | ξ ≠ 0}) := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  by_cases hx : z.1 ∈ tsupport (p.χ : E → ℂ)
  · have g : ContDiffAt ℝ ∞ (uncurry a) z :=
      sm.contDiffAt ((op.prod isClosed_singleton.isOpen_compl).mem_nhds ⟨p.inside hx,hz.2⟩)
    exact ((p.smooth.comp contDiff_fst).pow 2).contDiffAt.mul g
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have eq : (fun t : E × E => p.χ t.1) =ᶠ[𝓝 z] fun _ => 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto continuous_fst.continuousAt
    filter_upwards [eq] with t ht
    have zero : p.η t.1 = 0 := by simpa only [p.eq,Complex.ofReal_eq_zero] using ht
    simp [uncurry,cutPrincipal,zero]

theorem Plateau.odd (a : E → E → ℝ) (odd : ∀ x ∈ Ω, ∀ ξ, a x (-ξ) = -a x ξ)
    (x ξ : E) : cutPrincipal p.η a x (-ξ) = -cutPrincipal p.η a x ξ := by
  by_cases hx : x ∈ Ω
  · simp only [cutPrincipal,odd x hx,mul_neg]
  · simp [cutPrincipal,p.vanish hx]

theorem Plateau.hom (a : E → E → ℝ)
    (hom : ∀ t : ℝ, 0 < t → ∀ x ∈ Ω, ∀ ξ, a x (t • ξ) = t * a x ξ)
    (t : ℝ) (ht : 0 < t) (x ξ : E) : cutPrincipal p.η a x (t • ξ) = t * cutPrincipal p.η a x ξ := by
  by_cases hx : x ∈ Ω
  · simp only [cutPrincipal,hom t ht x hx,mul_left_comm t]
  · simp [cutPrincipal,p.vanish hx]

theorem Plateau.smoothValues (op : IsOpen Ω) {B : ChartOp} (values : SmoothRealSkewOn Ω B) :
    SmoothRealSkewOn univ (cutOperator p.χ B) := by
  intro u _ _
  let w := energyProduct p.χ u
  have wc : HasCompactSupport (w : E → ℂ) := p.compact.mul_right
  have ws : tsupport (w : E → ℂ) ⊆ Ω := tsupport_mul_subset_left.trans p.inside
  obtain ⟨sm,real⟩ := values w wc ws
  constructor
  · intro x _
    apply ContDiffAt.contDiffWithinAt
    by_cases hx : x ∈ Ω
    · exact p.χ.smooth'.contDiffAt.mul (sm.contDiffAt (op.mem_nhds hx))
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
        (show x ∉ tsupport (p.χ : E → ℂ) from fun h => hx (p.inside h))] with y hy
      change p.χ y = 0 at hy
      simp only [cutOperator,hy,zero_mul]
  · intro ru x _
    have rw' (x : E) : conj (p.χ x) = p.χ x := by rw [p.eq,Complex.conj_ofReal]
    have rg (y : E) : conj (w y) = w y := by simp only [w,energyProduct_apply,map_mul,rw',ru]
    change conj ((-Complex.I) * (p.χ x * B w x)) = (-Complex.I) * (p.χ x * B w x)
    by_cases hx : x ∈ Ω
    · rw [mul_left_comm (-Complex.I),map_mul,rw',real rg x hx]
    · simp [p.eq,p.vanish hx]

theorem Plateau.cut_agrees (B : ChartOp) {c : E} (hc : c ∈ S) {ℓ : ℝ} (le : ℓ ≤ p.limit)
    (u : SchwartzMap E ℂ) (supp : tsupport (u : E → ℂ) ⊆ ball c (R*ℓ))
    (x : E) (hx : x ∈ ball c (R*ℓ)) : cutOperator p.χ B u x = B u x := by
  have eq : energyProduct p.χ u = u := by
    ext y
    by_cases hy : y ∈ ball c (R*ℓ)
    · simp [p.eq,p.one c hc ℓ le y hy]
    · have e : u y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (supp h))
      simp [e]
  simp [cutOperator,eq,p.eq,p.one c hc ℓ le x hx]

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
open AnalysisFormalization.P01 (exists_projectedChartCutoff)
open scoped ContDiff NNReal Topology

private theorem globalKernel (U : Set E) (op : IsOpen U) (χ : SchwartzMap E ℂ)
    (sub : tsupport (χ : E → ℂ) ⊆ U) (K : E → E → ℂ)
    (reg : ContDiffOn ℝ 1 (uncurry K) (U ×ˢ U)) :
    ContDiff ℝ 1 (uncurry (fun x y => χ x * χ y * K x y)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases inside : z.1 ∈ U ∧ z.2 ∈ U
  · have h : ContDiffAt ℝ 1 (uncurry K) z := reg.contDiffAt ((op.prod op).mem_nhds inside)
    have pair : ContDiff ℝ 1 (fun t : E × E => χ t.1 * χ t.2) :=
      ((χ.smooth _).comp contDiff_fst).mul ((χ.smooth _).comp contDiff_snd)
    exact pair.contDiffAt.mul h
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    have outside : z ∉ tsupport (χ : E → ℂ) ×ˢ tsupport (χ : E → ℂ) :=
      fun h => inside ⟨sub h.1,sub h.2⟩
    filter_upwards [((isClosed_tsupport _).prod (isClosed_tsupport _)).isOpen_compl.mem_nhds
      outside] with t ht
    by_cases hx : t.1 ∈ tsupport (χ : E → ℂ)
    · have hy : t.2 ∉ tsupport (χ : E → ℂ) := fun hh => ht ⟨hx,hh⟩
      simp [uncurry,image_eq_zero_of_notMem_tsupport hy]
    · simp [uncurry,image_eq_zero_of_notMem_tsupport hx]

private theorem cutPhysical (F : E → E → E → ℂ) (K : E → E → ℂ)
    (χ u : SchwartzMap E ℂ) (x : E) :
    chartIntegral (fun t y ξ => χ t * χ y * F t y ξ) u x +
      compactKernelAction (fun t y => χ t * χ y * K t y) u x =
      χ x * (chartIntegral F (energyProduct χ u) x +
        compactKernelAction K (energyProduct χ u) x) := by
  rw [mul_add]
  congr 1
  · unfold chartIntegral
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ξ
    unfold chartIntegrand
    rw [mul_left_comm (χ x) (patchFourierPhase ξ x), ← integral_const_mul (χ x)]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    rw [energyProduct_apply]
    ac_rfl
  · unfold compactKernelAction
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [energyProduct_apply]
    ac_rfl

private theorem cutTail (U : Set E) (op : IsOpen U) (H : ℝ) (hH : 1 ≤ H)
    (F : E → E → E → ℂ) (a : E → E → ℝ)
    (sm : ContDiffOn ℝ ∞ (fun z : E × E × E => F z.1 z.2.1 z.2.2) (U ×ˢ U ×ˢ univ))
    (sa : ContDiffOn ℝ ∞ (uncurry a) (U ×ˢ {ξ : E | ξ ≠ 0}))
    (tail : ChartTail U H (fun x ξ => F x x ξ - (a x ξ : ℂ)))
    (η : E → ℝ) (χ : SchwartzMap E ℂ) (eq : ∀ x, χ x = (η x : ℂ))
    (hc : HasCompactSupport (χ : E → ℂ)) (sub : tsupport (χ : E → ℂ) ⊆ U) :
    ChartTail univ H (fun x ξ => χ x * χ x * F x x ξ - (cutPrincipal η a x ξ : ℂ)) := by
  let s (x ξ : E) := F x x ξ - (a x ξ : ℂ)
  have smooth : ContDiffOn ℝ ∞ (uncurry s) (U ×ˢ {ξ | H < ‖ξ‖}) := by
    have diag : ContDiffOn ℝ ∞ (fun z : E × E => F z.1 z.1 z.2)
        (U ×ˢ {ξ | H < ‖ξ‖}) :=
      sm.comp (contDiffOn_fst.prodMk (contDiffOn_fst.prodMk contDiffOn_snd))
        (fun _ hz => ⟨hz.1,hz.1,mem_univ _⟩)
    have inc : U ×ˢ {ξ | H < ‖ξ‖} ⊆ U ×ˢ {ξ : E | ξ ≠ 0} := by
      intro z hz
      have pos : 0 < ‖z.2‖ := (zero_lt_one.trans_le hH).trans hz.2
      exact ⟨hz.1,norm_pos_iff.mp pos⟩
    exact diag.sub (Complex.ofRealCLM.contDiff.comp_contDiffOn (sa.mono inc))
  have same : (fun x ξ => χ x * χ x * F x x ξ - (cutPrincipal η a x ξ : ℂ)) =
      (fun x ξ => energyProduct χ χ x * s x ξ) := by
    funext x ξ
    simp only [s,energyProduct_apply,eq,cutPrincipal,Complex.ofReal_mul,pow_two,mul_sub]
  rw [same]
  exact windowTail U op (energyProduct χ χ) hc.mul_right (tsupport_mul_subset_left.trans sub)
    H s smooth tail

/-- A single choice of amplitude, kernel and threshold works globally for
the localized operator, on every Schwartz input and at every point. -/
theorem cutGlobalData (Ω : Set E) (op : IsOpen Ω) (a : E → E → ℝ) (B : ChartOp)
    (sa : ContDiffOn ℝ ∞ (uncurry a) (Ω ×ˢ {ξ : E | ξ ≠ 0}))
    (h : OrderOneOn Ω a B) (η : E → ℝ) (χ : SchwartzMap E ℂ) (eq : ∀ x, χ x = (η x : ℂ))
    (hc : HasCompactSupport (χ : E → ℂ)) (sub : tsupport (χ : E → ℂ) ⊆ Ω) :
    ∃ (H : ℝ) (F : E → E → E → ℂ) (K : E → E → ℂ), 1 ≤ H ∧
      ContDiff ℝ ∞ (fun z : E × E × E => F z.1 z.2.1 z.2.2) ∧
      AmplitudePartialEstimates F ∧ ChartOrderOne univ F ∧
      ChartTail univ H (fun x ξ => F x x ξ - (cutPrincipal η a x ξ : ℂ)) ∧
      ContDiff ℝ 1 (uncurry K) ∧
      (∀ x y, x ∉ tsupport (χ : E → ℂ) ∨ y ∉ tsupport (χ : E → ℂ) →
        (∀ ξ, F x y ξ = 0) ∧ K x y = 0) ∧
      ∀ u x, cutOperator χ B u x = chartIntegral F u x + compactKernelAction K u x := by
  obtain ⟨θ,_,cθ,sθ,U,openU,sU,uΩ,one⟩ := exists_projectedChartCutoff hc.isCompact op sub
  have inD : U ⊆ tsupport θ := by
    intro x hx
    have hx1 : θ x = 1 := one hx
    exact subset_tsupport θ (show θ x ≠ 0 by rw [hx1]; exact one_ne_zero)
  obtain ⟨H,F,K,hH,sm,est,tail,reg,action⟩ := h (tsupport θ) cθ.isCompact sθ
  have smU := sm.mono (Set.prod_mono inD (Set.prod_mono inD (Set.Subset.refl _)))
  have estU : ChartOrderOne U F := by
    intro k
    obtain ⟨C,b⟩ := est k
    exact ⟨C,fun x hx y hy => b x (inD hx) y (inD hy)⟩
  have tailU : ChartTail U H (fun x ξ => F x x ξ - (a x ξ : ℂ)) := by
    intro n m
    obtain ⟨C,b⟩ := tail n m
    exact ⟨C,fun x hx => b x (inD hx)⟩
  obtain ⟨smooth,partial',order⟩ := windowOrder U openU χ χ hc hc sU sU F smU estU
  refine ⟨H,fun x y ξ => χ x * χ y * F x y ξ,fun x y => χ x * χ y * K x y,
    hH,smooth,partial',order,
    cutTail U openU H hH F a smU (sa.mono (Set.prod_mono uΩ (Set.Subset.refl _)))
      tailU η χ eq hc sU,
    globalKernel U openU χ sU K (reg.mono (Set.prod_mono inD inD)),?_,?_⟩
  · intro x y out
    rcases out with hx|hy
    · simp [image_eq_zero_of_notMem_tsupport hx]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  · intro u x
    rw [cutPhysical,cutOperator]
    by_cases hx : x ∈ tsupport (χ : E → ℂ)
    · have inside : tsupport (energyProduct χ u : E → ℂ) ⊆ tsupport θ :=
        tsupport_mul_subset_left.trans (sU.trans inD)
      rw [action _ inside x (inD (sU hx))]
    · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Restriction of the same global data to every compact subset of Euclidean
space. No ball containing the window has to lie in the original domain. -/
theorem cutOrderOne (Ω : Set E) (op : IsOpen Ω) (a : E → E → ℝ) (B : ChartOp)
    (sa : ContDiffOn ℝ ∞ (uncurry a) (Ω ×ˢ {ξ : E | ξ ≠ 0}))
    (h : OrderOneOn Ω a B) (η : E → ℝ) (χ : SchwartzMap E ℂ) (eq : ∀ x, χ x = (η x : ℂ))
    (hc : HasCompactSupport (χ : E → ℂ)) (sub : tsupport (χ : E → ℂ) ⊆ Ω) :
    OrderOneOn univ (cutPrincipal η a) (cutOperator χ B) := by
  obtain ⟨H,F,K,hH,sm,_,est,tail,reg,_,action⟩ := cutGlobalData Ω op a B sa h η χ eq hc sub
  intro D _ _
  refine ⟨H,F,K,hH,sm.contDiffOn,?_,?_,reg.contDiffOn,fun u _ x _ => action u x⟩
  · intro k
    obtain ⟨C,b⟩ := est k
    exact ⟨C,fun x _ y _ => b x (mem_univ _) y (mem_univ _)⟩
  · intro n m
    obtain ⟨C,b⟩ := tail n m
    exact ⟨C,fun x _ => b x (mem_univ _)⟩

end AnalysisFormalization.QuantitativeFreezing.Localization

end
