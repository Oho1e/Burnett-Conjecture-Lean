module

public import AnalysisFormalization.Analysis.Microlocal.Overlap.ReceivingJointClassicalTransport
public import AnalysisFormalization.Analysis.Microlocal.Overlap.JointClassicalBilateralMixing
public import AnalysisFormalization.Analysis.Microlocal.Overlap.JointClassicalBilateralToLocal

@[expose] public section

/-! Keep the cutoff principal and its regularity in an actual chart transport. -/
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 6000000

noncomputable section
namespace AnalysisFormalization.Microlocal.AtlasOverlapKernel

open Filter Function MeasureTheory Set AnalysisFormalization.Fourier
open AnalysisFormalization.Geometry ConnectionDifference
open AnalysisFormalization.Geometry.MaximalChart (AtlasChart)
open AnalysisFormalization.Microlocal.AngularCommutator (DegreeZero)
open AnalysisFormalization.Microlocal.AngularDyadicKernel (E)
open AnalysisFormalization.Microlocal.Overlap
open AnalysisFormalization.Microlocal.BesselLocalization (coeffMul coeffMul_toLp physicalCoefficient)
open AnalysisFormalization.Microlocal.SeparablePositive (conjugateSymbol conjugateSymbol_apply inner_symbolCLM_left)
open AnalysisFormalization.X02.SobolevTestJet (D)
open scoped ContDiff InnerProduct Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace CoordinateSpace M]

private theorem receivingJointSymbol_contDiffOn (c d : AtlasChart M)
    (χ : E → ℂ) (hχ : ContDiff ℝ ∞ χ) (hχS : tsupport χ ⊆ (c.transition d).source)
    (p : E → E → ℂ) (hp : ContDiffOn ℝ ∞ (uncurry p) (univ ×ˢ ({0}ᶜ : Set E))) :
    ContDiffOn ℝ ∞ (uncurry (receivingJointSymbol c d χ p)) (univ ×ˢ ({0}ᶜ : Set E)) := by
  let U := (c.transition d).source
  have hU : IsOpen (U ×ˢ ({0}ᶜ : Set E)) := (c.transition d).open_source.prod isOpen_compl_singleton
  let G (z : E × E) := (overlapTransition c d z.1, receivingFrequency c d z.1 z.2)
  have hMap : MapsTo G (U ×ˢ ({0}ᶜ : Set E)) (univ ×ˢ ({0}ᶜ : Set E)) := by
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    change receivingFrequency c d z.1 z.2 ≠ 0
    rw [chartTransitionFrequency_eq_frozen c d hz.1]
    intro h
    exact hz.2 ((frozenChartFrequency c d hz.1).injective (h.trans (map_zero _).symm))
  have hBase : MapsTo (Prod.fst : E × E → E) (U ×ˢ ({0}ᶜ : Set E)) U :=
    fun _ hz => hz.1
  have hG : ContDiffOn ℝ ∞ G (U ×ˢ ({0}ᶜ : Set E)) :=
    ((overlapTransition_contDiffOn c d).comp contDiffOn_fst hBase).prodMk
      (((contDiffOn_receivingFrequency c d).comp contDiffOn_fst hBase).clm_apply contDiffOn_snd)
  have hComp := (hχ.comp contDiff_fst).contDiffOn.mul (hp.comp hG hMap)
  intro z hz
  by_cases hx : z.1 ∈ U
  · exact (hComp.contDiffAt (hU.mem_nhds ⟨hx, hz.2⟩)).contDiffWithinAt
  · have hZero : χ =ᶠ[𝓝 z.1] fun _ => 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hχS h))
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E × E => (0 : ℂ)) z).congr_of_eventuallyEq
    filter_upwards [hZero.comp_tendsto (continuous_fst.continuousAt :
      ContinuousAt (Prod.fst : E × E → E) z)] with z' hz'
    change χ z'.1 = (0 : ℂ) at hz'
    simp only [uncurry, receivingJointSymbol, hz', zero_mul]

private theorem receivingJointSymbol_zero_smooth (c d : AtlasChart M)
    (χ : E → ℂ) (hχ : ContDiff ℝ ∞ χ) (hχS : tsupport χ ⊆ (c.transition d).source)
    (p : E → E → ℂ) (hp : ContDiff ℝ ∞ (fun z => p z 0)) :
    ContDiff ℝ ∞ (fun x => receivingJointSymbol c d χ p x 0) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ (c.transition d).source
  · simp only [receivingJointSymbol, map_zero]
    exact hχ.contDiffAt.mul ((hp.comp_contDiffOn (overlapTransition_contDiffOn c d)).contDiffAt
      ((c.transition d).open_source.mem_nhds hx))
  · have hZero : χ =ᶠ[𝓝 x] fun _ => 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hχS h))
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (0 : ℂ)) x).congr_of_eventuallyEq
    filter_upwards [hZero] with x' hx'
    simp only [receivingJointSymbol, hx', zero_mul]

/-- The same cutoff representative has compact base support, punctured and zero
smoothness, and all the bounds needed for bilateral principal mixing. -/
theorem receivingJointSymbol_regular_of_compactSupport
    (c d : AtlasChart M) (K : Set E) (hK : IsCompact K)
    (hKU : K ⊆ (c.transition d).source) (χ : E → ℂ) (hχ : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ K) (a : E → E → ℂ)
    (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ ({0}ᶜ : Set E)))
    (ha₀ : ContDiff ℝ ∞ (fun x => a x 0)) (hAd : ∀ x, DegreeZero (a x)) :
    let p := receivingJointSymbol c d χ a
    (∀ ξ, tsupport (fun x => p x ξ) ⊆ K) ∧
      ContDiffOn ℝ ∞ (uncurry p) (univ ×ˢ ({0}ᶜ : Set E)) ∧
      ContDiff ℝ ∞ (fun x => p x 0) ∧ HasAngularPrincipalRegularity p := by
  intro p
  have hpS (ξ : E) : tsupport (fun x => p x ξ) ⊆ K := by
    change tsupport (fun x => χ x * a (overlapTransition c d x) (receivingFrequency c d x ξ)) ⊆ K
    exact tsupport_mul_subset_left.trans hχK
  have hp : ContDiffOn ℝ ∞ (uncurry p) (univ ×ˢ ({0}ᶜ : Set E)) :=
    receivingJointSymbol_contDiffOn c d χ hχ (hχK.trans hKU) a ha
  have hp₀ : ContDiff ℝ ∞ (fun x => p x 0) :=
    receivingJointSymbol_zero_smooth c d χ hχ (hχK.trans hKU) a ha₀
  have hpD (x : E) : DegreeZero (p x) := by
    intro s hs ξ
    change χ x * a (overlapTransition c d x) (receivingFrequency c d x (s • ξ)) = _
    rw [map_smul, hAd _ s hs]
    rfl
  obtain ⟨C, _, hC⟩ := exists_uniform_baseDerivative_of_homogeneousAngular p K hK hpS hp hp₀ hpD 0
  refine ⟨hpS, hp, hp₀, ⟨⟨C, fun x ξ => ?_⟩, (contDiff_uncurry_infraredAngularPrincipal hp).continuous,
    fun ξ _ => (contDiff_baseAngularSection p hp hp₀ ξ).continuous, fun x ξ hξ => ?_, hpD⟩⟩
  · simpa only [norm_iteratedFDeriv_zero] using hC x ξ
  · have h := hp.comp (contDiffOn_const.prodMk contDiffOn_id : ContDiffOn ℝ ∞
        (fun η : E => (x, η)) ({0}ᶜ : Set E)) (fun _ hy => ⟨mem_univ _, hy⟩)
    exact h.continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds (mem_compl_singleton_iff.mpr hξ))

/-- An exact half-density transport with the actual cutoff principal retained.
Left localization on a larger certified window identifies this representative
globally and preserves the actual pairing on both inputs in the inner window. -/
theorem exists_receivingJointClassicalOperator_of_representation_with_regular_principal
    (c d : AtlasChart M) (K L : Set E) (hK : IsCompact K) (hL : IsCompact L)
    (hLK : L ⊆ interior K) (hKU : K ⊆ (c.transition d).source) (hConv : Convex ℝ K)
    (a : E → E → ℂ) (S : Set E) (hS : IsCompact S)
    (haS : ∀ ξ, tsupport (fun x => a x ξ) ⊆ S)
    (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ ({0}ᶜ : Set E)))
    (ha₀ : ContDiff ℝ ∞ (fun x => a x 0)) (hAd : ∀ x, DegreeZero (a x))
    (A : ComplexL2 E →L[ℂ] ComplexL2 E)
    (hA : HasLocalClassicalRepresentation A a (c.transition d '' K)) :
    ∃ (η : D) (T : ComplexL2 E →L[ℂ] ComplexL2 E),
      tsupport (η : E → ℝ) ⊆ K ∧ (∀ x ∈ L, (η : E → ℝ) x = 1) ∧
      let p := receivingJointSymbol c d (physicalCoefficient η) a
      (∀ x (hx : x ∈ L) ξ,
        p x ξ = a (c.transition d x) (frozenChartFrequency c d (hKU (interior_subset (hLK hx))) ξ)) ∧
      HasAngularPrincipalRegularity p ∧ HasLocalClassicalRepresentation T p L ∧
      ∀ (f v : SchwartzMap E ℂ) (hf : tsupport (f : E → ℂ) ⊆ L) (hv : tsupport (v : E → ℂ) ⊆ L),
        let hLK' := hLK.trans interior_subset
        let F := transportedHalfDensitySchwartz c d K hK hKU f (hf.trans hLK')
        let V := transportedHalfDensitySchwartz c d K hK hKU v (hv.trans hLK')
        inner ℂ (V.toLp 2 volume) (A (F.toLp 2 volume)) =
          inner ℂ (v.toLp 2 volume) (T (f.toLp 2 volume)) := by
  obtain ⟨C, hC, hBounds⟩ := exists_uniform_baseDerivative_of_homogeneousAngular a S hS haS ha ha₀ hAd 0
  have hSmooth (x : E) : ContDiffOn ℝ ∞ (a x) ({0}ᶜ : Set E) :=
    ha.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => ⟨mem_univ _, hz⟩)
  let a' (x : E) : BoundedSymbol E :=
    { toFun := a x
      measurable := (measurable_of_continuousOn_compl_singleton 0 (hSmooth x).continuousOn).aestronglyMeasurable
      bound := C
      bound_nonneg := hC
      norm_le := fun ξ => by simpa only [norm_iteratedFDeriv_zero] using hBounds x ξ }
  obtain ⟨J, hJ, hLJ, hJK, α, hα, hαC, hαS, _, hαL⟩ :=
    AnalysisFormalization.Geometry.FlatRigidity.exists_smooth_cutoff_on_compact_chart hL isOpen_interior hLK
  let η : D := ⟨α, hα, hαC⟩
  let χ := physicalCoefficient η
  have hLJ' : L ⊆ J := hLJ.trans interior_subset
  have hηK : tsupport (η : E → ℝ) ⊆ K := hαS.trans (hJK.trans interior_subset)
  have hSupport : tsupport (χ : E → ℂ) ⊆ tsupport (η : E → ℝ) := by
    apply closure_mono
    intro x hx
    change χ x ≠ 0 at hx
    change (η : E → ℝ) x ≠ 0
    intro h
    exact hx (by simp [χ, physicalCoefficient, h])
  have hχJ : tsupport (χ : E → ℂ) ⊆ J := hSupport.trans hαS
  have hχK : tsupport (χ : E → ℂ) ⊆ K := hχJ.trans (hJK.trans interior_subset)
  have hχD : ContDiff ℝ ∞ (χ : E → ℂ) := Complex.ofRealCLM.contDiff.comp hα
  let p := receivingJointSymbol c d χ a
  obtain ⟨p₀, T₀, hSymbol, hRep, hPair⟩ :=
    exists_receivingJointClassicalOperator_of_representation c d K J hK hJ hJK hKU hConv a'
      S hS haS ha ha₀ hAd A hA
  obtain ⟨R, hR, hAct⟩ := hRep
  let T := (symbolCLM χ).comp T₀
  have hRep₁ := hasLocalClassicalRepresentation_leftCutoff_of_bilateral T₀ R hR p₀ J L η hαS
    (fun f v _ hv => hAct f v (hv.trans hLJ'))
  have hEq : (fun x ξ => χ x * p₀ x ξ) = p := by
    funext x ξ
    change χ x * p₀ x ξ = χ x * a (overlapTransition c d x) (receivingFrequency c d x ξ)
    by_cases hx : x ∈ J
    · rw [hSymbol x hx ξ]
    · have hχ₀ := image_eq_zero_of_notMem_tsupport (fun hz => hx (hχJ hz))
      rw [hχ₀, zero_mul, zero_mul]
  have hRep₂ : HasLocalClassicalRepresentation T p L := hEq ▸ hRep₁
  have hReg := (receivingJointSymbol_regular_of_compactSupport c d K hK hKU χ hχD hχK a ha ha₀ hAd).2.2.2
  refine ⟨η, T, hηK, hαL, fun x hx ξ => ?_, hReg, hRep₂, fun f v hf hv => ?_⟩
  · let hxU := hKU (interior_subset (hLK hx))
    have hOne : χ x = 1 := by
      change (α x : ℂ) = 1
      rw [hαL x hx, Complex.ofReal_one]
    change χ x * a (overlapTransition c d x) (receivingFrequency c d x ξ) = _
    rw [hOne, one_mul, overlapTransition_eq c d hxU, chartTransitionFrequency_eq_frozen c d hxU]
  · intro _ F V
    refine (hPair f v (hf.trans hLJ') (hv.trans hLJ')).trans ?_
    change inner ℂ (v.toLp 2 volume) (T₀ (f.toLp 2 volume)) =
      inner ℂ (v.toLp 2 volume) (symbolCLM χ (T₀ (f.toLp 2 volume)))
    have h := inner_symbolCLM_left χ (v.toLp 2 volume) (T₀ (f.toLp 2 volume))
    have hConj (u : ComplexL2 E) : symbolCLM (conjugateSymbol χ) u = symbolCLM χ u :=
      symbolL2_congr_ae _ _ (Eventually.of_forall fun x => by
        simp [χ, physicalCoefficient, conjugateSymbol_apply]) u
    have hCutoff : coeffMul η v = v := by
      apply SchwartzMap.ext
      intro x
      change χ x * v x = v x
      by_cases hx : x ∈ tsupport (v : E → ℂ)
      · simp [χ, physicalCoefficient, η, hαL x (hv hx)]
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    rw [hConj, ← coeffMul_toLp, hCutoff] at h
    exact h

end AnalysisFormalization.Microlocal.AtlasOverlapKernel
