module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.PrincipalCutoffs
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.PrincipalRates

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
namespace AnalysisFormalization.QuantitativeFreezing.PrincipalBounds
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03
open AnalysisFormalization.QuantitativeFreezing.Localization (cutPrincipal)
open AnalysisFormalization.P01 (exists_projectedChartCutoff)
open scoped ContDiff NNReal Topology BigOperators

/-- Least nonnegative common bound for the original symbol on T and the
open annulus. Spatial orders include zero, and all derivatives are ambient. -/
def rawSize (a : E → E → ℝ) (T : Set E) : ℝ :=
  sInf {m : ℝ | 0 ≤ m ∧ PrincipalAnnulusJetBudgetOn T a m}

private theorem rightSliceAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : E → E → V} {p : E × E} (h : ContDiffAt ℝ ∞ (uncurry a) p) (r : ℕ) :
    ContDiffAt ℝ ∞ (fun q : E × E => iteratedFDeriv ℝ r (a q.1) q.2) p := by
  induction r with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp p h
  | succ r ih =>
    let J (q : E × E) (η : E) := iteratedFDeriv ℝ r (a q.1) η
    have joint : ContDiffAt ℝ ∞ (uncurry J) (p, p.2) :=
      ih.comp (p, p.2) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    have hd : ContDiffAt ℝ ∞ (fun q : E × E => fderiv ℝ (J q) q.2) p :=
      joint.fderiv contDiffAt_snd (by simp)
    let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r+1) => E) V
    exact curry.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp p hd

private theorem mixedAt {a : E → E → ℝ} {p : E × E}
    (h : ContDiffAt ℝ ∞ (uncurry a) p) (r j : ℕ) :
    ContDiffAt ℝ ∞ (fun z : E × E =>
      iteratedFDeriv ℝ j (fun y => iteratedFDeriv ℝ r (a y) z.2) z.1) p := by
  let σ (z : E × E) := (z.2,z.1)
  have swap : ContDiff ℝ ∞ σ := contDiff_snd.prodMk contDiff_fst
  let b (ξ x : E) := iteratedFDeriv ℝ r (a x) ξ
  have hσ : ContDiffAt ℝ ∞ (uncurry a) (σ (σ p)) := h
  have hb : ContDiffAt ℝ ∞ (uncurry b) (σ p) := by
    change ContDiffAt ℝ ∞ ((fun z : E × E => iteratedFDeriv ℝ r (a z.1) z.2) ∘ σ) (σ p)
    exact (rightSliceAt hσ r).comp (σ p) swap.contDiffAt
  change ContDiffAt ℝ ∞ ((fun q : E × E => iteratedFDeriv ℝ j (b q.1) q.2) ∘ σ) p
  exact (rightSliceAt hb j).comp p swap.contDiffAt

/-- A compact set inside the chart has a finite common raw bound. The
closed annulus is used only for compactness and stays off zero. -/
theorem rawAttained (a : E → E → ℝ) (T Ω : Set E) (ct : IsCompact T)
    (op : IsOpen Ω) (sub : T ⊆ Ω)
    (sa : ContDiffOn ℝ ∞ (uncurry a) (Ω ×ˢ {ξ : E | ξ ≠ 0})) :
    0 ≤ rawSize a T ∧ PrincipalAnnulusJetBudgetOn T a (rawSize a T) := by
  let A : Set E := closedBall 0 2 ∩ {ξ | (1/2 : ℝ) ≤ ‖ξ‖}
  have ca : IsCompact A :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have ann : principalSymbolAnnulus ⊆ A := by
    intro ξ hξ
    exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hξ.2.le, hξ.1.le⟩
  have entry (k : Fin 17 × Fin 9) : ∃ C : ℝ, ∀ x ∈ T, ∀ ξ ∈ principalSymbolAnnulus,
      ‖iteratedFDeriv ℝ k.2.val (fun y => iteratedFDeriv ℝ k.1.val (a y) ξ) x‖ ≤ C := by
    let f (z : E × E) := iteratedFDeriv ℝ k.2.val
      (fun y => iteratedFDeriv ℝ k.1.val (a y) z.2) z.1
    have sf : ContinuousOn f (T ×ˢ A) := by
      intro z hz
      have ne : z.2 ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le hz.2.2)
      have h : ContDiffAt ℝ ∞ (uncurry a) z :=
        sa.contDiffAt ((op.prod isOpen_ne).mem_nhds ⟨sub hz.1,ne⟩)
      exact (mixedAt h k.1.val k.2.val).continuousAt.continuousWithinAt
    obtain ⟨C,b⟩ := (ct.prod ca).exists_bound_of_continuousOn sf
    exact ⟨C,fun x hx ξ hξ => b (x,ξ) ⟨hx,ann hξ⟩⟩
  choose C b using entry
  obtain ⟨M,m⟩ := (Set.finite_range C).bddAbove
  let W := {n : ℝ | 0 ≤ n ∧ PrincipalAnnulusJetBudgetOn T a n}
  have ne : W.Nonempty := by
    refine ⟨max M 0,le_max_right _ _,?_⟩
    intro r hr j hj x hx ξ hξ
    let k : Fin 17 × Fin 9 := (⟨r,by omega⟩,⟨j,by omega⟩)
    exact (b k x hx ξ hξ).trans ((m (mem_range_self k)).trans (le_max_left _ _))
  refine ⟨le_csInf ne (fun _ h => h.1),?_⟩
  intro r hr j hj x hx ξ hξ
  exact le_csInf ne (fun _ h => h.2 r hr j hj x hx ξ hξ)

/-- The auxiliary extension equals a on a neighborhood of every point of
the prescribed compact set. Its own derivatives do not enter the bound. -/
private theorem extendRaw (a : E → E → ℝ) (T Ω : Set E) (ct : IsCompact T)
    (op : IsOpen Ω) (sub : T ⊆ Ω)
    (sa : ContDiffOn ℝ ∞ (uncurry a) (Ω ×ˢ {ξ : E | ξ ≠ 0})) :
    ∃ b : E → E → ℝ, ContDiffOn ℝ ∞ (uncurry b) radianPuncturedSymbolDomain ∧
      ∀ x ∈ T, b =ᶠ[𝓝 x] a := by
  obtain ⟨η,dη,_,sη,V,oV,hV,_,one⟩ := exists_projectedChartCutoff ct op sub
  let b (x ξ : E) := η x * a x ξ
  refine ⟨b,?_,?_⟩
  · intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hx : z.1 ∈ Ω
    · have h : ContDiffAt ℝ ∞ (uncurry a) z :=
        sa.contDiffAt ((op.prod isClosed_singleton.isOpen_compl).mem_nhds ⟨hx,hz.2⟩)
      exact (dη.comp contDiff_fst).contDiffAt.mul h
    · have n : z.1 ∉ tsupport η := fun hs => hx (sη hs)
      have zero : (fun t : E × E => η t.1) =ᶠ[𝓝 z] fun _ => 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp n).comp_tendsto continuous_fst.continuousAt
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [zero] with t ht
      simp only [uncurry,b,ht,zero_mul]
  · intro x hx
    filter_upwards [oV.mem_nhds (hV hx)] with y hy
    funext ξ
    exact (congrArg (· * a y ξ) (show η y = 1 from one hy)).trans (one_mul _)

/-- The window factor is fixed before the domain or its local symbol.
This also bounds the pure frequency derivatives on the unit sphere. -/
theorem rawBudget (θ : E → ℝ) (sm : ContDiff ℝ ∞ θ) (cp : HasCompactSupport θ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (Ω : Set E), IsOpen Ω → tsupport θ ⊆ Ω →
      ∀ a : E → E → ℝ, ContDiffOn ℝ ∞ (uncurry a) (Ω ×ˢ {ξ : E | ξ ≠ 0}) →
        0 ≤ rawSize a (tsupport θ) ∧
        PrincipalSymbolJetBudget (cutPrincipal θ a) (P * rawSize a (tsupport θ)) := by
  let w := cp.toSchwartzMap sm
  refine ⟨cutoffSquaredPrincipalJetFactor w,cutoffSquaredPrincipalJetFactor_nonneg w,?_⟩
  intro Ω op sub a sa
  obtain ⟨nn,bound⟩ := rawAttained a (tsupport θ) Ω cp.isCompact op sub sa
  obtain ⟨b,sb,same⟩ := extendRaw a (tsupport θ) Ω cp.isCompact op sub sa
  have jets : PrincipalAnnulusJetBudgetOn (tsupport θ) b (rawSize a (tsupport θ)) := by
    intro r hr j hj x hx ξ hξ
    have ev : (fun y => iteratedFDeriv ℝ r (b y) ξ) =ᶠ[𝓝 x]
        (fun y => iteratedFDeriv ℝ r (a y) ξ) := by
      filter_upwards [same x hx] with y hy
      rw [hy]
    rw [(ev.iteratedFDeriv ℝ j).self_of_nhds]
    exact bound r hr j hj x hx ξ hξ
  have eq : cutPrincipal θ a = cutoffSquaredPrincipal w b := by
    change cutoffSquaredPrincipal w a = _
    apply (cutoffSquaredPrincipal_eq_iff w a b).mpr
    intro x hx
    exact (same x (subset_tsupport θ hx)).self_of_nhds.symm
  rw [eq]
  exact ⟨nn,cutoffSquaredPrincipal_jetBudget w nn sb jets⟩

end AnalysisFormalization.QuantitativeFreezing.PrincipalBounds

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
namespace AnalysisFormalization.QuantitativeFreezing.PrincipalBounds
open Filter Function MeasureTheory Metric Set AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview
open AnalysisFormalization.A03 AnalysisFormalization.V03 AnalysisFormalization.V03.Palatini
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology BigOperators AnalysisFormalization.A03

open AnalysisFormalization.QuantitativeFreezing.ChartModel

/-- A zero is inserted so that no convention on an empty family of
centers changes the bound. -/
def centerSup (a : E → E → ℝ) (S : Set E) : ℝ :=
  sSup (insert 0 ((fun c => sphereJetWeight 16 (a c)) '' S))

theorem centerFormula (a : E → E → ℝ) (Ω S : Set E) (op : IsOpen Ω)
    (comp : IsCompact S) (sub : S ⊆ Ω)
    (smooth : ContDiffOn ℝ ∞ (uncurry a) (Ω ×ˢ {ξ : E | ξ ≠ 0})) :
    frozenSize a S = centerSup a S := by
  obtain ⟨pos,bound⟩ := rawAttained a S Ω comp op sub smooth
  have jet (c : E) (hc : c ∈ S) : AtCenter (a c) (rawSize a S) := by
    intro n hn ξ hξ
    have e := bound n hn 0 (by decide) c hc ξ (sphere_subset_principalSymbolAnnulus hξ)
    rw [norm_iteratedFDeriv_zero] at e
    exact e
  have freq (c : E) (hc : c ∈ S) : ContDiffOn ℝ ∞ (a c) {ξ | ξ ≠ 0} :=
    smooth.comp (f := fun ξ : E => (c,ξ))
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ h => ⟨sub hc,h⟩)
  let I := insert (0:ℝ) ((fun c => sphereJetWeight 16 (a c)) '' S)
  obtain ⟨hf,_,h⟩ := frozenNorm a S _ pos jet
  have upper (r : ℝ) (hr : r ∈ I) : r ≤ frozenSize a S := by
    rcases mem_insert_iff.mp hr with rfl | ⟨c,hc,rfl⟩
    · exact hf
    · exact sphereJetWeight_le hf (h c hc)
  have bdd : BddAbove I := ⟨_,fun _ hr => upper _ hr⟩
  have zero : (0:ℝ) ∈ I := mem_insert _ _
  refine le_antisymm ?_ (csSup_le ⟨0,zero⟩ upper)
  have h0 : 0 ≤ centerSup a S := le_csSup bdd zero
  apply (frozenNorm a S (centerSup a S) h0 ?_).2.1
  intro c hc n hn ξ hξ
  exact (le_sphereJetWeight (freq c hc) n hn ξ hξ).trans
    (le_csSup bdd (mem_insert_of_mem _ (mem_image_of_mem _ hc)))

end AnalysisFormalization.QuantitativeFreezing.PrincipalBounds

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
namespace AnalysisFormalization.QuantitativeFreezing.PrincipalBounds
open Filter Function MeasureTheory Metric Set AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FieldAndCoefficientReview
open AnalysisFormalization.A03 AnalysisFormalization.V03 AnalysisFormalization.V03.Palatini
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology BigOperators AnalysisFormalization.A03
open AnalysisFormalization.QuantitativeFreezing.InfraredBounds AnalysisFormalization.QuantitativeFreezing.ChartModel
open AnalysisFormalization.A02.FrequencySplit.CMBilinearDual (schwartzBump schwartzBump_apply)
open AnalysisFormalization.V03.Palatini.InfraredCubicEstimates

open AnalysisFormalization.QuantitativeFreezing.Localization

theorem absorbWindow {M L A F G P k : ℝ}
    (hk : 0 ≤ k) (hM : 0 ≤ M) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hF : 0 ≤ F) (bound : G ≤ P * A) :
    k * (M * G + L * F) ≤ k * max 1 P * (M * A + L * F) := by
  rw [mul_assoc k (max 1 P), mul_add (max 1 P)]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hk
  · rw [mul_left_comm (max 1 P)]
    exact mul_le_mul_of_nonneg_left
      (bound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hA)) hM
  · exact le_mul_of_one_le_left (mul_nonneg hL hF) (le_max_left _ _)

end AnalysisFormalization.QuantitativeFreezing.PrincipalBounds

end

noncomputable section
/- The localization of DomainRate, with compact-set integral data directly.
No separated kernel is required here. -/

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

/-- The same radius, window and factor work before choosing the symbol.
Only the second term samples pure jets at frozen centers. -/
theorem compactDomainRate {J : Type} [Fintype J] (R : ℝ) (hR : 0 < R) :
    ∃ k : ℝ, 0 ≤ k ∧
    ∀ (Ω : Set E), IsOpen Ω → ∀ S : Set E, IsCompact S → S ⊆ Ω →
    ∃ (ℓ₀ : ℝ) (θ : E → ℝ), 0 < ℓ₀ ∧ ℓ₀ ≤ 1 ∧
      ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ω ∧
      (∀ c ∈ S, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ → ∀ x ∈ ball c (R * ℓ), θ x = 1) ∧
      ∀ (a : E → E → ℝ),
      ContDiffOn ℝ ∞ (uncurry a) (Ω ×ˢ {ξ : E | ξ ≠ 0}) →
      (∀ x ∈ Ω, ∀ ξ, a x (-ξ) = -a x ξ) →
      (∀ t : ℝ, 0 < t → ∀ x ∈ Ω, ∀ ξ, a x (t • ξ) = t * a x ξ) →
      let Ms := mixedSize (cutPrincipal θ a)
      let Mf := frozenSize a S
      0 ≤ Ms ∧ 0 ≤ Mf ∧
      ∀ L M : ℝ, 0 ≤ L → 0 ≤ M →
      ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ →
      ∀ B : SchwartzMap E ℂ → E → ℂ, OrderOneOn Ω a B →
      SmoothRealSkewOn Ω B →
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
            (∀ i x, x ∈ ball c (R * ℓ) → w.val i x = radianSkewAction (a c) (z.val i) x)
          (∃ v w, agrees v w) ∧
          ∀ v w, agrees v w →
            |T.action z z v - (T₀ c).action z z w| ≤
              rate k M Ms L Mf * ℓ * euclideanFieldGradientL3 z.val ^ 3 +
              D * A03.euclideanFieldValueL3 z.val * euclideanFieldGradientL3 z.val ^ 2 := by
  obtain ⟨k,hk,chooseWindow⟩ := nativeFactor (J:=J) R hR
  refine ⟨k,hk,?_⟩
  intro Ω op S comp sub
  obtain ⟨p⟩ := hasPlateau op comp sub hR
  obtain ⟨rad,hr⟩ := (comp.insert (0:E)).isBounded.subset_ball (0:E)
  have hrad : 0 < rad := by
    have h : (0:E) ∈ ball (0:E) rad := hr (mem_insert _ _)
    simpa only [mem_ball,dist_self] using h
  obtain ⟨ψ,ρ,σ,δ,hδ,le,mid,small,_,patch⟩ :=
    commonWindows rad R hrad hR S comp (fun _ hx => hr (mem_insert_of_mem _ hx))
  let θ := fun x => ψ x * p.η x
  have subset : tsupport θ ⊆ tsupport (p.χ : E → ℂ) := by
    apply closure_mono
    intro x hx
    change p.χ x ≠ 0
    rw [p.eq,Complex.ofReal_ne_zero]
    exact right_ne_zero_of_mul hx
  have ct : HasCompactSupport θ :=
    p.compact.of_isClosed_subset (isClosed_tsupport _) subset
  have pos₀ := lt_min p.pos hδ
  have one (c : E) (hc : c ∈ S) (ℓ : ℝ) (bound : ℓ ≤ min p.limit δ)
      (x : E) (hx : x ∈ ball c (R*ℓ)) : θ x = 1 := by
    have wx := patch c hc ℓ (bound.trans (min_le_right _ _)) hx
    exact (congrArg₂ (· * ·) (ψ.one_of_mem_closedBall (ball_subset_closedBall wx))
      (p.one c hc ℓ (bound.trans (min_le_left _ _)) x hx)).trans (one_mul _)
  refine ⟨min p.limit δ,θ,pos₀,(min_le_right _ _).trans le,
    ψ.contDiff.mul p.smooth,ct,subset.trans p.inside,fun c hc ℓ _ => one c hc ℓ,?_⟩
  intro a smooth odd hom Ms Mf
  let a' := cutPrincipal p.η a
  have sa : ContDiffOn ℝ ∞ (uncurry a') (univ ×ˢ {ξ : E | ξ ≠ 0}) :=
    p.punctured op a smooth
  have localSmooth := sa.mono (Set.prod_mono (subset_univ (closedBall (0:E) σ.rOut))
    (Set.Subset.refl _))
  have inc := mid.trans_lt (ρ.rIn_lt_rOut.trans (small.trans σ.rIn_lt_rOut))
  obtain ⟨Ma,hMa,budget⟩ := windowBudget ψ σ inc a' localSmooth
  have eq : cutPrincipal θ a = windowPrincipal ψ a' := by
    funext x ξ
    dsimp only [θ,cutPrincipal,windowPrincipal,a']
    ring
  have mb : PrincipalSymbolJetBudget (cutPrincipal θ a) Ma := eq.symm ▸ budget
  obtain ⟨hs,_,mix⟩ := attainedMixed _ _ hMa mb
  have ctr (c : E) (hc : c ∈ S) : cutPrincipal θ a c = a c := by
    funext ξ
    simp [cutPrincipal,one c hc _ le_rfl c (mem_ball_self (mul_pos hR pos₀))]
  have pure (c : E) (hc : c ∈ S) : AtCenter (a c) Ma := by
    rw [← ctr c hc]
    exact fun r hr => mb.2 r hr c
  obtain ⟨hf,_,frozen⟩ := frozenNorm a S Ma hMa pure
  refine ⟨hs,hf,?_⟩
  intro L M hL hM ℓ pos bound B model values C₀ C₁
  have main := chooseWindow L M Ma Ms Mf hL hM hMa hs hf ψ ρ σ mid small
  have mx : Mixed (windowPrincipal ψ a') Ms := by rw [← eq]; exact mix
  have near := bound.trans (min_le_left _ _)
  have scale := bound.trans (min_le_right _ _)
  let B' := cutOperator p.χ B
  have full : OrderOneOn univ a' B' :=
    cutOrderOne Ω op a B smooth model
      p.η p.χ p.eq p.compact p.inside
  obtain ⟨H,F,K,hH,data⟩ := extractChart univ a' B' sa full (p.smoothValues op values)
    ψ ρ σ mid small (subset_univ _)
  obtain ⟨D,hD,est⟩ := main a' localSmooth (fun x _ => p.odd a odd x)
    (fun t ht x _ => p.hom a hom t ht x) budget mx ℓ pos (scale.trans le) H hH F K B' data C₀ C₁
  refine ⟨D,hD,?_⟩
  intro C s compact symm grad val T T₀ diag fdiag c hc z supp agrees
  have effect (i : J) (x : E) (hx : x ∈ ball c (R*ℓ)) : B' (z.val i) x = B (z.val i) x :=
    p.cut_agrees B hc near (z.val i) (slotSupport supp i) x hx
  have pc : a' c = a c := by
    funext ξ
    simp [a',cutPrincipal,p.one c hc ℓ near c (mem_ball_self (mul_pos hR pos))]
  have center : AtCenter (a' c) Mf := by rw [pc]; exact frozen c hc
  have res := est C s compact symm grad val T T₀ diag fdiag c z center (patch c hc ℓ scale) supp
  rw [pc] at res
  obtain ⟨⟨v,w,bv,bw⟩,allPairs⟩ := res
  refine ⟨⟨v,w,?_,bw⟩,?_⟩
  · intro i x hx
    rw [bv i x hx,effect i x hx]
  · intro v' w' same
    apply allPairs v' w'
    refine ⟨?_,same.2⟩
    intro i x hx
    rw [effect i x hx,same.1 i x hx]

/-- Both coefficient factors are actual suprema. The mixed jet seminorm
is evaluated on the fixed, smoothly localized principal symbol. -/
theorem compactExactRate {J : Type} [Fintype J] (R : ℝ) (hR : 0 < R) :
    ∃ k : ℝ, 0 ≤ k ∧
    ∀ (Ω : Set E), IsOpen Ω → ∀ S : Set E, IsCompact S → S ⊆ Ω →
    ∃ (ℓ₀ : ℝ) (θ : E → ℝ), 0 < ℓ₀ ∧ ℓ₀ ≤ 1 ∧
      ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ω ∧
      (∀ c ∈ S, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ → ∀ x ∈ ball c (R * ℓ), θ x = 1) ∧
      ∀ (a : E → E → ℝ),
      ContDiffOn ℝ ∞ (uncurry a) (Ω ×ˢ {ξ : E | ξ ≠ 0}) →
      (∀ x ∈ Ω, ∀ ξ, a x (-ξ) = -a x ξ) →
      (∀ t : ℝ, 0 < t → ∀ x ∈ Ω, ∀ ξ, a x (t • ξ) = t * a x ξ) →
      let Ms := mixedSize (cutPrincipal θ a)
      let Mf := frozenSize a S
      0 ≤ Ms ∧ 0 ≤ Mf ∧
      ∀ (C : Index → Index → J → J → J → E → ℝ)
        (_hSmooth : ∀ a d i j k, ContDiff ℝ ∞ (C a d i j k))
        (_hCompact : ∀ a d i j k, HasCompactSupport (C a d i j k))
        (_hSymm : ∀ a d i j k, C a d i j k = C d a i k j),
      ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ →
      ∀ B : SchwartzMap E ℂ → E → ℂ, OrderOneOn Ω a B →
      SmoothRealSkewOn Ω B →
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
  obtain ⟨k,hk,main⟩ := compactDomainRate (J:=J) R hR
  refine ⟨k,hk,?_⟩
  intro Ω op S compact inside
  obtain ⟨ℓ₀,θ,pos,small,sm,cp,sub,one,use⟩ := main Ω op S compact inside
  refine ⟨ℓ₀,θ,pos,small,sm,cp,sub,one,?_⟩
  intro a smooth odd hom Ms Mf
  obtain ⟨hs,hf,freeze⟩ := use a smooth odd hom
  refine ⟨hs,hf,?_⟩
  intro C s support symm ℓ hℓ le B model values C₀ C₁
  obtain ⟨hM,hL,val,grad⟩ := coeffNorms C s support
  obtain ⟨D,hD,allC⟩ := freeze (gradSize C) (coeffSize C) hL hM ℓ hℓ le B model values C₀ C₁
  exact ⟨D,hD,allC C s support symm grad val⟩

/-- In a fixed chart the leading constant is a fixed multiple of the two
products of seminorms of the original coefficients and principal symbol.
The compact neighborhood and the multiplier precede every symbol and field. -/
theorem compactProduct {J : Type} [Fintype J] (R : ℝ) (hR : 0 < R) :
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
      ∀ B : SchwartzMap E ℂ → E → ℂ, OrderOneOn Ω a B →
      SmoothRealSkewOn Ω B →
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
  intro Ω op S compact inside
  obtain ⟨k,hk,chooseWindow⟩ := compactExactRate (J:=J) R hR
  obtain ⟨ℓ₀,θ,pos,small,sm,cp,sub,one,use⟩ := chooseWindow Ω op S compact inside
  obtain ⟨P,hP,localize⟩ := rawBudget θ sm cp
  refine ⟨k * max 1 P,ℓ₀,tsupport θ,mul_nonneg hk (hP.trans (le_max_right _ _)),
    pos,small,cp.isCompact,sub,?_,?_⟩
  · intro c hc x hx
    apply subset_tsupport θ
    change θ x ≠ 0
    rw [one c hc ℓ₀ pos le_rfl x hx]
    exact one_ne_zero
  intro a smooth odd hom
  rw [← centerFormula a Ω S op compact inside smooth]
  intro Ms Mf
  obtain ⟨_,hf,freeze⟩ := use a smooth odd hom
  obtain ⟨hs,jets⟩ := localize Ω op sub a smooth
  have bound := (attainedMixed _ _ (mul_nonneg hP hs) jets).2.1
  refine ⟨hs,hf,?_⟩
  intro C s support symm ℓ hℓ le B model values C₀ C₁
  obtain ⟨hM,hL,_,_⟩ := coeffNorms C s support
  have lead := absorbWindow hk hM hL hs hf bound
  obtain ⟨D,hD,allT⟩ := freeze C s support symm ℓ hℓ le B model values C₀ C₁
  refine ⟨D,hD,?_⟩
  intro T T₀ diag fdiag c hc z supp agrees
  obtain ⟨existsPair,allPairs⟩ := allT T T₀ diag fdiag c hc z supp
  refine ⟨existsPair,?_⟩
  intro v w same
  have hx : 0 ≤ euclideanFieldGradientL3 z.val := ENNReal.toReal_nonneg
  exact (allPairs v w same).trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lead hℓ.le) (pow_nonneg hx 3)) le_rfl)

end AnalysisFormalization.QuantitativeFreezing.TestSymbols

end
