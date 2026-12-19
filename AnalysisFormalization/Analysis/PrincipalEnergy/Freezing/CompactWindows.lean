module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.ChartOperators
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.HomogeneousMultiplier
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.QuantitativeFreezing

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace AnalysisFormalization.QuantitativeFreezing.ChartModel
open AnalysisFormalization.QuantitativeFreezing.InfraredBounds
open AnalysisFormalization.A02.FrequencySplit.CMBilinearDual (schwartzBump schwartzBump_apply)
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview
open AnalysisFormalization.A03 AnalysisFormalization.V03 AnalysisFormalization.V03.Palatini
open AnalysisFormalization.V03.Palatini.InfraredCubicEstimates
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology BigOperators AnalysisFormalization.A03

theorem windowRegular (ψ σ : ContDiffBump (0 : E)) (inclusion : ψ.rOut < σ.rOut)
    (a : E → E → ℝ)
    (smooth : ContDiffOn ℝ ∞ (uncurry a) (closedBall (0:E) σ.rOut ×ˢ {ξ : E | ξ ≠ 0})) :
    ContDiffOn ℝ ∞ (fun p : E × E => (windowPrincipal ψ a p.1 p.2 : ℂ)) radianPuncturedSymbolDomain := by
  have inside : ContDiffOn ℝ ∞ (fun p : E × E => (windowPrincipal ψ a p.1 p.2 : ℂ))
      (ball (0:E) σ.rOut ×ˢ {ξ : E | ξ ≠ 0}) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (((ψ.contDiff.comp contDiff_fst).pow 2).contDiffOn.mul
        (smooth.mono (Set.prod_mono ball_subset_closedBall (Set.Subset.refl _))))
  have op : IsOpen (ball (0:E) σ.rOut ×ˢ {ξ : E | ξ ≠ 0}) :=
    isOpen_ball.prod isClosed_singleton.isOpen_compl
  intro p hp
  by_cases hx : p.1 ∈ closedBall (0:E) ψ.rOut
  · exact (inside.contDiffAt (op.mem_nhds ⟨closedBall_subset_ball inclusion hx,hp.2⟩)).contDiffWithinAt
  · apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (isClosed_closedBall.isOpen_compl.mem_nhds hx)] with z hz
    change z.1 ∉ closedBall (0:E) ψ.rOut at hz
    simp [windowPrincipal,ψ.zero_of_le_dist (le_of_lt (lt_of_not_ge hz))]

theorem windowBudget (ψ σ : ContDiffBump (0:E)) (inclusion : ψ.rOut < σ.rOut)
    (a : E → E → ℝ)
    (smooth : ContDiffOn ℝ ∞ (uncurry a) (closedBall (0:E) σ.rOut ×ˢ {ξ : E | ξ ≠ 0})) :
    ∃ Ma : ℝ, 0 ≤ Ma ∧ PrincipalSymbolJetBudget (windowPrincipal ψ a) Ma := by
  apply exists_smooth_principal_symbol_jet_budget _ ψ.rOut
    (principal_real_smooth _ (windowRegular ψ σ inclusion a smooth))
  intro x ξ hx
  simp [windowPrincipal,ψ.zero_of_le_dist (le_of_lt (lt_of_not_ge hx))]

end AnalysisFormalization.QuantitativeFreezing.ChartModel

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4500
namespace AnalysisFormalization.QuantitativeFreezing.ChartModel
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03
open AnalysisFormalization.A02.FrequencySplit.CMBilinearDual (schwartzBump schwartzBump_apply)
open scoped ContDiff NNReal Topology ComplexConjugate

/-- Raw chart operator. Values at unused inputs and points outside the
chart are arbitrary. Smooth output on compact tests and preservation of
reality by the skew action are required only on the larger open ball. -/
structure NativeChartData (ψ ρ σ : ContDiffBump (0 : E)) (H : ℝ)
    (A : E → E → E → ℂ) (a : E → E → ℝ) (K : E → E → ℂ)
    (B : SchwartzMap E ℂ → E → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (fun p : E × E × E => A p.1 p.2.1 p.2.2)
    (closedBall (0:E) σ.rOut ×ˢ closedBall (0:E) σ.rOut ×ˢ univ)
  estimates : ChartOrderOne (closedBall 0 ρ.rOut) A
  principalSmooth : ContDiffOn ℝ ∞ (uncurry a) (closedBall (0:E) σ.rOut ×ˢ {ξ : E | ξ ≠ 0})
  tail : ChartTail (closedBall 0 ρ.rOut) H (fun x ξ => A x x ξ - (a x ξ : ℂ))
  kernel : ContDiffOn ℝ 1 (uncurry K) (closedBall (0:E) σ.rOut ×ˢ closedBall (0:E) σ.rOut)
  action : ∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ closedBall (0 : E) ψ.rOut →
    ∀ x ∈ closedBall (0 : E) ψ.rOut, B u x = chartIntegral A u x + compactKernelAction K u x
  smoothValues : ∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ closedBall (0:E) ρ.rOut →
    ContDiffOn ℝ ∞ (B u) (ball (0:E) σ.rIn)
  real : ∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ closedBall (0:E) ρ.rOut →
    (∀ x, conj (u x) = u x) →
    ∀ x ∈ ball (0:E) σ.rIn, conj ((-Complex.I) * B u x) = (-Complex.I) * B u x

/-- Passage from the local operator to the Schwartz representative
used in freezing. The representative is fixed for all input fields. -/
theorem localizeChart (ψ ρ σ : ContDiffBump (0:E))
    (middle : ψ.rOut ≤ ρ.rIn) (small : ρ.rOut < σ.rIn)
    (H : ℝ) (A : E → E → E → ℂ) (a : E → E → ℝ)
    (K : E → E → ℂ) (B : SchwartzMap E ℂ → E → ℂ)
    (h : NativeChartData ψ ρ σ H A a K B) :
    ∃ B' : SchwartzMap E ℂ → SchwartzMap E ℂ,
      LocalChartData ψ ρ σ H A a K B' ∧
      (∀ u x, B' u x = sandwichedScalarTest (schwartzBump ρ) B u x) ∧
      (∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ closedBall (0:E) ψ.rOut →
        ∀ x ∈ closedBall (0:E) ψ.rOut, B' u x = B u x) ∧
      (∀ u : SchwartzMap E ℂ, (∀ x, conj (u x) = u x) →
        ∀ x, conj ((-Complex.I) * B' u x) = (-Complex.I) * B' u x) := by
  obtain ⟨B',eq,loc,real⟩ := extendChartOperator ψ ρ middle (ball (0:E) σ.rIn)
    isOpen_ball (closedBall_subset_ball small) B h.smoothValues
  refine ⟨B',⟨h.smooth,h.estimates,h.principalSmooth,h.tail,h.kernel,?_⟩,eq,loc,real h.real⟩
  exact fun u hu x hx => (loc u hu x hx).trans (h.action u hu x hx)

end AnalysisFormalization.QuantitativeFreezing.ChartModel

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace AnalysisFormalization.QuantitativeFreezing.ChartModel
open AnalysisFormalization.QuantitativeFreezing.InfraredBounds
open AnalysisFormalization.A02.FrequencySplit.CMBilinearDual (schwartzBump schwartzBump_apply)
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview
open AnalysisFormalization.A03 AnalysisFormalization.V03 AnalysisFormalization.V03.Palatini
open AnalysisFormalization.V03.Palatini.InfraredCubicEstimates
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology BigOperators AnalysisFormalization.A03

open AnalysisFormalization.A03.LowerCubicEstimates (lowerValueTest lowerDerivativeTest)

variable {J : Type} [Fintype J]

theorem slotSupport {U : Set E} {z : J → SchwartzMap E ℂ}
    (hz : tsupport (fieldValueArray z) ⊆ U) (i : J) : tsupport (z i : E → ℂ) ⊆ U := by
  apply (closure_mono ?_).trans hz
  intro x hx
  change z i x ≠ 0 at hx
  change fieldValueArray z x ≠ 0
  exact fun h => hx (congrArg (fun v => v i) h)

/-- Locality of the differentiated part, including all three placements. -/
theorem principalHere (C : Index → Index → J → J → J → E → ℝ)
    (z v w : J → SchwartzMap E ℂ) (U : Set E) (op : IsOpen U)
    (hz : tsupport (fieldValueArray z) ⊆ U)
    (agree : ∀ i x, x ∈ U → v i x = w i x) :
    realPrincipalVariation C z (fun i => v i) = realPrincipalVariation C z (fun i => w i) := by
  unfold realPrincipalVariation
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ U
  · have deriv (i : J) : fderiv ℝ (v i) x = fderiv ℝ (w i) x :=
      by
        have eq : (v i : E → ℂ) =ᶠ[𝓝 x] (w i : E → ℂ) := by
          filter_upwards [op.mem_nhds hx] with y hy using agree i y hy
        exact eq.fderiv_eq
    have val (i : J) := agree i x hx
    simp only [principalVariationDensity, val, deriv]
  · have outside (i : J) : x ∉ tsupport (z i : E → ℂ) := fun hs => hx (slotSupport hz i hs)
    have zeros (i : J) : z i x = 0 := image_eq_zero_of_notMem_tsupport (outside i)
    have first (i : J) (a : Index) : energyPartial a (z i) x = 0 := by
      change fderiv ℝ (z i) x (EuclideanSpace.single a 1) = 0
      rw [fderiv_of_notMem_tsupport ℝ (outside i)]
      rfl
    simp only [principalVariationDensity, zeros, first, mul_zero, zero_mul,
      add_zero, Finset.sum_const_zero]

private theorem placements (c u v w a b d a' b' d' : SchwartzMap E ℂ)
    (U : Set E) (hu : tsupport (u : E → ℂ) ⊆ U) (hv : tsupport (v : E → ℂ) ⊆ U)
    (ha : ∀ x ∈ U, a x = a' x) (hb : ∀ x ∈ U, b x = b' x) (hd : ∀ x ∈ U, d x = d' x) :
    lowerValueTest c u v w a b d = lowerValueTest c u v w a' b' d' := by
  unfold lowerValueTest weightedCubicIntegral
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;> apply integral_congr_ae
  · filter_upwards with x
    by_cases hx : x ∈ U
    · rw [ha x hx]
    · have h : v x = 0 := image_eq_zero_of_notMem_tsupport (fun y => hx (hv y))
      simp [h]
  · filter_upwards with x
    by_cases hx : x ∈ U
    · rw [hb x hx]
    · have h : u x = 0 := image_eq_zero_of_notMem_tsupport (fun y => hx (hu y))
      simp [h]
  · filter_upwards with x
    by_cases hx : x ∈ U
    · rw [hd x hx]
    · have h : u x = 0 := image_eq_zero_of_notMem_tsupport (fun y => hx (hu y))
      simp [h]

theorem lowerHere (C₀ : J × J × J → SchwartzMap E ℂ) (C₁ : Index × J × J × J → SchwartzMap E ℂ)
    (z v w : J → SchwartzMap E ℂ) (U : Set E) (op : IsOpen U)
    (hz : tsupport (fieldValueArray z) ⊆ U)
    (agree : ∀ i x, x ∈ U → v i x = w i x) :
    realLowerCubicVariation C₀ C₁ z v = realLowerCubicVariation C₀ C₁ z w := by
  unfold realLowerCubicVariation
  refine congrArg Complex.re (congrArg₂ (· + ·) ?_ ?_) <;> apply Finset.sum_congr rfl
  · intro i _
    exact placements _ _ _ _ _ _ _ _ _ _ U (slotSupport hz _) (slotSupport hz _)
      (agree _) (agree _) (agree _)
  · intro i _
    unfold lowerDerivativeTest
    refine placements _ _ _ _ _ _ _ _ _ _ U (slotSupport hz _) (slotSupport hz _)
      (agree _) (agree _) ?_
    intro x hx
    have eq : (v i.2.2.2 : E → ℂ) =ᶠ[𝓝 x] (w i.2.2.2 : E → ℂ) :=
      by filter_upwards [op.mem_nhds hx] with y hy using agree _ y hy
    change fderiv ℝ (v i.2.2.2) x (EuclideanSpace.single i.1 1) =
      fderiv ℝ (w i.2.2.2) x (EuclideanSpace.single i.1 1)
    rw [eq.fderiv_eq]

end AnalysisFormalization.QuantitativeFreezing.ChartModel

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace AnalysisFormalization.QuantitativeFreezing.ChartModel
open AnalysisFormalization.QuantitativeFreezing.InfraredBounds
open AnalysisFormalization.A02.FrequencySplit.CMBilinearDual (schwartzBump schwartzBump_apply)
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview
open AnalysisFormalization.A03 AnalysisFormalization.V03 AnalysisFormalization.V03.Palatini
open AnalysisFormalization.V03.Palatini.InfraredCubicEstimates
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology BigOperators AnalysisFormalization.A03

/-- Local amplitude definition on a Euclidean coordinate domain.
Representations and the threshold may depend on the compact set. The
input is the raw action, without a prescribed left symbol or pairing. -/
def OrderOneOn (Ω : Set E) (a : E → E → ℝ) (B : SchwartzMap E ℂ → E → ℂ) : Prop :=
  ∀ D : Set E, IsCompact D → D ⊆ Ω →
    ∃ (H : ℝ) (F : E → E → E → ℂ) (K : E → E → ℂ), 1 ≤ H ∧
      ContDiffOn ℝ ∞ (fun p : E × E × E => F p.1 p.2.1 p.2.2) (D ×ˢ D ×ˢ univ) ∧
      ChartOrderOne D F ∧
      ChartTail D H (fun x ξ => F x x ξ - (a x ξ : ℂ)) ∧
      ContDiffOn ℝ 1 (uncurry K) (D ×ˢ D) ∧
      ∀ u : SchwartzMap E ℂ, tsupport (u : E → ℂ) ⊆ D →
        ∀ x ∈ D, B u x = chartIntegral F u x + compactKernelAction K u x

def SmoothRealSkewOn (Ω : Set E) (B : SchwartzMap E ℂ → E → ℂ) : Prop :=
  ∀ u : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) → tsupport (u : E → ℂ) ⊆ Ω →
    ContDiffOn ℝ ∞ (B u) Ω ∧
    ((∀ x, conj (u x) = u x) → ∀ x ∈ Ω, conj ((-Complex.I) * B u x) = (-Complex.I) * B u x)

theorem extractChart (Ω : Set E) (a : E → E → ℝ) (B : SchwartzMap E ℂ → E → ℂ)
    (smooth : ContDiffOn ℝ ∞ (uncurry a) (Ω ×ˢ {ξ : E | ξ ≠ 0}))
    (op : OrderOneOn Ω a B) (values : SmoothRealSkewOn Ω B)
    (ψ ρ σ : ContDiffBump (0:E)) (mid : ψ.rOut ≤ ρ.rIn) (small : ρ.rOut < σ.rIn)
    (inside : closedBall (0:E) σ.rOut ⊆ Ω) :
    ∃ (H : ℝ) (F : E → E → E → ℂ) (K : E → E → ℂ),
      1 ≤ H ∧ NativeChartData ψ ρ σ H F a K B := by
  let D := closedBall (0:E) σ.rOut
  obtain ⟨H,F,K,hH,sm,est,tail,ks,action⟩ := op D (isCompact_closedBall _ _) inside
  have sub : closedBall (0:E) ρ.rOut ⊆ D :=
    closedBall_subset_closedBall (small.trans σ.rIn_lt_rOut).le
  have sub' : closedBall (0:E) ψ.rOut ⊆ D :=
    (closedBall_subset_closedBall (mid.trans ρ.rIn_lt_rOut.le)).trans sub
  have sub'' : ball (0:E) σ.rIn ⊆ Ω :=
    ((ball_subset_ball σ.rIn_lt_rOut.le).trans ball_subset_closedBall).trans inside
  have comp (u : SchwartzMap E ℂ) (hu : tsupport (u : E → ℂ) ⊆ closedBall (0:E) ρ.rOut) :
      HasCompactSupport (u : E → ℂ) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hu
  refine ⟨H,F,K,hH,sm,?_,smooth.mono (Set.prod_mono inside (Set.Subset.refl _)),?_,ks,?_,?_,?_⟩
  · intro k
    obtain ⟨C,hC⟩ := est k
    exact ⟨C,fun x hx y hy => hC x (sub hx) y (sub hy)⟩
  · intro n m
    obtain ⟨C,hC⟩ := tail n m
    exact ⟨C,fun x hx => hC x (sub hx)⟩
  · exact fun u hu x hx => action u (hu.trans sub') x (sub' hx)
  · exact fun u hu => (values u (comp u hu) ((hu.trans sub).trans inside)).1.mono sub''
  · exact fun u hu real x hx =>
      (values u (comp u hu) ((hu.trans sub).trans inside)).2 real x (sub'' hx)

/-- A single set of windows and a common scale work simultaneously for
all centers in a compact subset of a coordinate ball. -/
theorem commonWindows (rad R : ℝ) (hrad : 0 < rad) (hR : 0 < R)
    (S : Set E) (comp : IsCompact S) (sub : S ⊆ ball (0:E) rad) :
    ∃ (ψ ρ σ : ContDiffBump (0:E)) (ℓ₀ : ℝ), 0 < ℓ₀ ∧ ℓ₀ ≤ 1 ∧
      ψ.rOut ≤ ρ.rIn ∧ ρ.rOut < σ.rIn ∧ σ.rOut < rad ∧
      ∀ c ∈ S, ∀ ℓ : ℝ, ℓ ≤ ℓ₀ → ball c (R*ℓ) ⊆ ball (0:E) ψ.rIn := by
  obtain ⟨y,hy,mx⟩ := (comp.insert (0:E)).exists_isMaxOn (insert_nonempty _ _)
    (continuous_id.dist (continuous_const (y := (0:E)))).continuousOn
  let t := dist y (0:E)
  have ht : t < rad := by
    rcases mem_insert_iff.mp hy with h|h
    · simp [t,h,hrad]
    · exact mem_ball.mp (sub h)
  obtain ⟨u,h₁,h₂⟩ := exists_between ht
  obtain ⟨v,h₃,h₄⟩ := exists_between h₂
  obtain ⟨w,h₅,h₆⟩ := exists_between h₄
  obtain ⟨p,h₇,h₈⟩ := exists_between h₆
  obtain ⟨q,h₉,h₁₀⟩ := exists_between h₈
  have hu : 0 < u := lt_of_le_of_lt dist_nonneg h₁
  let ψ : ContDiffBump (0:E) := ⟨u,v,hu,h₃⟩
  let ρ : ContDiffBump (0:E) := ⟨v,w,hu.trans h₃,h₅⟩
  let σ : ContDiffBump (0:E) := ⟨p,q,((hu.trans h₃).trans h₅).trans h₇,h₉⟩
  let ℓ₀ := min 1 ((u-t)/R)
  refine ⟨ψ,ρ,σ,ℓ₀,lt_min zero_lt_one (div_pos (sub_pos.mpr h₁) hR),
    min_le_left _ _,le_rfl,h₇,h₁₀,?_⟩
  intro c hc ℓ hℓ x hx
  have bound : dist c (0:E) ≤ t := mx (mem_insert_of_mem _ hc)
  have gap := (le_div_iff₀ hR).mp (hℓ.trans (min_le_right _ _))
  change dist x (0:E) < u
  have hx' := mem_ball.mp hx
  nlinarith only [dist_triangle x c (0:E),hx',gap,bound]

end AnalysisFormalization.QuantitativeFreezing.ChartModel

end
