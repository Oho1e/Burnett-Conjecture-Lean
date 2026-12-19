module

public import AnalysisFormalization.Analysis.TransportWard.Weyl.WeylGradientLimit
public import AnalysisFormalization.Analysis.TransportWard.Weyl.OriginalLocalizedWeylInputBounds
public import AnalysisFormalization.Analysis.TransportWard.Weyl.OriginalLocalizedWeylPrincipalLimit
public import AnalysisFormalization.Analysis.TransportWard.Weyl.CanonicalPoissonSymbolRegularity
public import AnalysisFormalization.Analysis.TransportWard.Weyl.ActualWeylSameMeasureContraction

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 2200

noncomputable section

namespace AnalysisFormalization.V03.Palatini

open Function Filter Set AnalysisFormalization.Geometry ConnectionDifference ManifoldMetric
open ManifoldBilinear ManifoldMetricTransition AnalysisFormalization.RicciSymbol AnalysisFormalization.V02
open AnalysisFormalization.Analysis.TransportWardSymbol (Mat)
open AnalysisFormalization.Bianchi.RayIdentification (canonicalBracket)
open AnalysisFormalization.RotatingNullMoments.CanonicalHamilton (basePartial momentumPartial)
open AnalysisFormalization.A02.FrequencySplit (tau)
open scoped ContDiff Topology Manifold BigOperators Matrix.Norms.Elementwise

local notation "E₀" => CoordinateSpace
local notation "I" => SymmetricMetricSlot
local notation "P" => E₀ × Covector

namespace CanonicalWeylSymbol

theorem canonicalBracket_eq_zero_off_base {L : Set E₀} (hL : IsClosed L)
    (a A : E₀ → Covector → ℝ) (hA : ∀ x ∉ L, ∀ ζ, a x ζ = 0)
    (x : E₀) (hx : x ∉ L) (ξ : Covector) : canonicalBracket A a x ξ = 0 := by
  have hBase : (fun y => a y ξ) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hL.isOpen_compl.mem_nhds hx] with y hy
    exact hA y hy ξ
  have hFiber : a x = fun _ => 0 := funext (hA x hx)
  simp only [canonicalBracket,basePartial,momentumPartial,hBase.fderiv_eq,hFiber,
    fderiv_const_apply,zero_apply,mul_zero,sub_zero,Finset.sum_const_zero]

end CanonicalWeylSymbol

open CanonicalWeylSymbol

private theorem canonicalBracket_global_fiber_of_baseWindow
    {U L : Set E₀} (hU : IsOpen U) (hL : IsClosed L) (hLU : L ⊆ U)
    {V : Set Covector} (hV : IsOpen V) (A a : E₀ → Covector → ℝ)
    (hAD : ContDiffOn ℝ ∞ (uncurry A) (U ×ˢ V))
    (haD : ContDiffOn ℝ ∞ (uncurry a) (U ×ˢ V))
    (haS : ∀ x ∉ L, ∀ ξ, a x ξ = 0) :
    ContDiffOn ℝ ∞ (uncurry (canonicalBracket A a)) (univ ×ˢ V) := by
  have hD := canonicalBracket_contDiffOn (hU.prod hV) hAD haD
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  by_cases hX : z.1 ∈ L
  · exact hD.contDiffAt ((hU.prod hV).mem_nhds ⟨hLU hX,hz.2⟩)
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually (hL.isOpen_compl.mem_nhds hX)] with w hw
    exact canonicalBracket_eq_zero_off_base hL a A haS w.1 hw w.2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₀ M] [IsManifold Model ∞ M]

private theorem contDiffOn_actualFrozenDensityPrincipalPhase {ι : Type*} (S : ι → Mat)
    (B : Field (M := M)) (hB : IsSmooth B) (hSig : HasLorentzSignature B)
    (c : M) (i j : ι) :
    let E := (chartAt E₀ c).target
    ContDiffOn ℝ ∞ (uncurry (fun x ξ =>
      frozenDensityPrincipalPhase S (chartLowerMetric B c x) ξ i j)) (E ×ˢ univ) := by
  intro E
  let G := chartLowerMetric B c
  obtain ⟨hG,hDet,_⟩ := chartLowerMetric_phase_inputs B hB hSig.isNondegenerate hSig.isSymmetric c
  have hM : ContDiffOn ℝ ∞ G E := contDiffOn_pi.mpr (fun a => contDiffOn_pi.mpr (fun b => hG a b))
  have hC (a b : Fin 4) : ContDiffOn ℝ ∞ (fun x => metricActionCoefficient S (a,i) (b,j) (G x)) E :=
    (contDiffOn_metricActionCoefficient S (a,i) (b,j)).comp hM (fun x hx => hDet x hx)
  have hP (k : Fin 4) : ContDiff ℝ ∞ (fun z : P => z.2 k) :=
    (ContinuousLinearMap.proj k : Covector →L[ℝ] ℝ).contDiff.comp contDiff_snd
  change ContDiffOn ℝ ∞ (fun z : P => ∑ a, ∑ b,
    metricActionCoefficient S (a,i) (b,j) (G z.1) * (z.2 a * z.2 b)) (E ×ˢ univ)
  have hBase : MapsTo (Prod.fst : P → E₀) (E ×ˢ (univ : Set Covector)) E := fun _ hz => hz.1
  exact ContDiffOn.sum (fun a _ => ContDiffOn.sum fun b _ =>
    ((hC a b).comp contDiff_fst.contDiffOn hBase).mul
      (((hP a).mul (hP b)).contDiffOn))

/-- The full infrared test uses the actual chart metric on its closed
base support. Its canonical quadratic symbol is smooth on all frequencies. -/
theorem contDiff_actualCanonicalWeyl_fullSymbol
    (B : Field (M := M)) (hB : IsSmooth B) (hSig : HasLorentzSignature B) (c : M)
    (β : E₀ → Covector → ℝ) (hβ : ContDiff ℝ ∞ (uncurry β))
    (L : Set E₀) (hL : IsClosed L) (hLU : L ⊆ (chartAt E₀ c).target)
    (hSupp : ∀ x ∉ L, ∀ ξ, β x ξ = 0) (i j : I) :
    ContDiff ℝ ∞ (fun p : E₀ × E₀ =>
      (canonicalBracket (fun y ζ => frozenDensityPrincipalPhase orthonormalMetricDirection
        (chartLowerMetric B c y) ζ i j) β p.1 (fun k => (tau • p.2) k) : ℂ)) := by
  let G := chartLowerMetric B c
  let A (y : E₀) (ζ : Covector) := frozenDensityPrincipalPhase orthonormalMetricDirection (G y) ζ i j
  let U := (chartAt E₀ c).target
  have hA : ContDiffOn ℝ ∞ (uncurry A) (U ×ˢ (univ : Set Covector)) :=
    contDiffOn_actualFrozenDensityPrincipalPhase orthonormalMetricDirection B hB hSig c i j
  have hβU : ContDiffOn ℝ ∞ (uncurry β) (U ×ˢ (univ : Set Covector)) := hβ.contDiffOn
  have hD : ContDiffOn ℝ ∞ (uncurry (canonicalBracket A β)) ((univ : Set E₀) ×ˢ (univ : Set Covector)) :=
    canonicalBracket_global_fiber_of_baseWindow (chartAt E₀ c).open_target hL hLU
      (isOpen_univ : IsOpen (univ : Set Covector)) A β hA hβU hSupp
  have hGlobal : ContDiff ℝ ∞ (uncurry (canonicalBracket A β)) := by
    rw [univ_prod_univ, contDiffOn_univ] at hD
    exact hD
  let Q : E₀ ≃L[ℝ] Covector := PiLp.continuousLinearEquiv 2 ℝ _
  let transform (p : E₀ × E₀) : E₀ × Covector := (p.1, Q (tau • p.2))
  have hSnd : ContDiff ℝ ∞ (Prod.snd : E₀ × E₀ → E₀) := contDiff_snd
  have hScale : ContDiff ℝ ∞ (tau • (Prod.snd : E₀ × E₀ → E₀)) := hSnd.const_smul tau
  have hTransform : ContDiff ℝ ∞ transform :=
    contDiff_fst.prodMk (Q.contDiff.comp hScale)
  have hComp := hGlobal.comp hTransform
  have hComplex := Complex.ofRealCLM.contDiff.comp hComp
  apply contDiffOn_univ.mp
  refine hComplex.contDiffOn.congr ?_
  intro p _
  rfl

/-- The actual unregularized Poisson test is jointly smooth on the
punctured frequency domain, including its zero region off the chart. -/
theorem contDiffOn_actualCanonicalWeyl_homogeneousSymbol
    (B : Field (M := M)) (hB : IsSmooth B) (hSig : HasLorentzSignature B) (c : M)
    (a : E₀ → Covector → ℝ)
    (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ ({0}ᶜ : Set Covector)))
    (L : Set E₀) (hL : IsClosed L) (hLU : L ⊆ (chartAt E₀ c).target)
    (hSupp : ∀ x ∉ L, ∀ ξ, a x ξ = 0) (i j : I) :
    ContDiffOn ℝ ∞ (fun p : E₀ × E₀ =>
      (canonicalBracket (fun y ζ => frozenDensityPrincipalPhase orthonormalMetricDirection
        (chartLowerMetric B c y) ζ i j) a p.1 (WithLp.ofLp p.2) : ℂ)) (univ ×ˢ ({0}ᶜ : Set E₀)) := by
  let G := chartLowerMetric B c
  let A (y : E₀) (ζ : Covector) := frozenDensityPrincipalPhase orthonormalMetricDirection (G y) ζ i j
  let U := (chartAt E₀ c).target
  let V := ({0}ᶜ : Set Covector)
  have hA : ContDiffOn ℝ ∞ (uncurry A) (U ×ˢ V) :=
    (contDiffOn_actualFrozenDensityPrincipalPhase orthonormalMetricDirection B hB hSig c i j).mono
      (prod_mono_right (subset_univ V))
  have haU : ContDiffOn ℝ ∞ (uncurry a) (U ×ˢ V) :=
    ha.mono (prod_mono_left (subset_univ U))
  have hD : ContDiffOn ℝ ∞ (uncurry (canonicalBracket A a)) ((univ : Set E₀) ×ˢ V) :=
    canonicalBracket_global_fiber_of_baseWindow (chartAt E₀ c).open_target hL hLU
      (isOpen_compl_singleton : IsOpen V) A a hA haU hSupp
  let Q : E₀ ≃L[ℝ] Covector := PiLp.continuousLinearEquiv 2 ℝ _
  let transform (p : E₀ × E₀) : E₀ × Covector := (p.1, Q p.2)
  have hTransform : ContDiff ℝ ∞ transform :=
    contDiff_fst.prodMk (Q.contDiff.comp contDiff_snd)
  have hInto : MapsTo transform (univ ×ˢ ({0}ᶜ : Set E₀))
      ((univ : Set E₀) ×ˢ V) := by
    intro p hp
    refine ⟨mem_univ _, ?_⟩
    change Q p.2 ≠ 0
    have hp₂ : p.2 ≠ 0 := hp.2
    exact fun h => hp₂ (Q.injective (h.trans Q.map_zero.symm))
  have hComp := hD.comp hTransform.contDiffOn hInto
  have hComplex := Complex.ofRealCLM.contDiff.comp_contDiffOn hComp
  refine hComplex.congr ?_
  intro p _
  rfl

end AnalysisFormalization.V03.Palatini
