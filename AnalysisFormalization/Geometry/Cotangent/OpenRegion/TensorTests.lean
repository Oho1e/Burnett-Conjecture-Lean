module

public import AnalysisFormalization.Geometry.Cotangent.TensorPhaseTests
public import AnalysisFormalization.Geometry.Cotangent.OpenRegion.TestExtension

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 5500000

noncomputable section

namespace AnalysisFormalization.Geometry.OpenRegion

open Set Filter Bundle
open TopologicalSpace (Opens)
open scoped BigOperators ContDiff Manifold Topology
open AnalysisFormalization.RicciSymbol AnalysisFormalization.Geometry.ConnectionDifference AnalysisFormalization.Geometry.ManifoldMetric
open AnalysisFormalization.Geometry.ContravariantTensor AnalysisFormalization.Geometry.UnitNullCompactness
open AnalysisFormalization.Geometry.CotangentAngularExtension
open AnalysisFormalization.Geometry.UnitNullAngular (Phase)

local notation "E" => CoordinateSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold Model ∞ M]

private theorem extendCotangentTest_contMDiff [T2Space M] (U : Opens M) (a : CotangentBundle U → ℝ)
    (ha : ContMDiff CotangentModelWithCorners 𝓘(ℝ) ∞ a)
    {K : Set U} (hK : IsCompact K) (hSupp : tsupport a ⊆ (fun p => p.1) ⁻¹' K) :
    ContMDiff CotangentModelWithCorners 𝓘(ℝ) ∞ (extendCotangentTest U a) := by
  intro p
  by_cases hp : p ∈ cotangentOver U
  · let q : cotangentOverOpen U := ⟨p, hp⟩
    have hEq : (fun z : cotangentOverOpen U => extendCotangentTest U a z.val) =
        a ∘ (fun z : cotangentOverOpen U => (cotangentOpenHomeomorph U).symm z) := by
      funext z
      exact dite_eq_left z.property
    have hc : ContMDiffAt CotangentModelWithCorners 𝓘(ℝ) ∞
        (a ∘ (fun z : cotangentOverOpen U => (cotangentOpenHomeomorph U).symm z)) q :=
      (ha.comp (contMDiff_cotangentOpenHomeomorph_inv U)).contMDiffAt
    rw [← hEq] at hc
    exact contMDiffAt_subtype_iff.mp hc
  · have hOut : p.1 ∉ Subtype.val '' K := by
      rintro ⟨x, _, hx⟩
      exact hp (show p.1 ∈ U from hx ▸ x.property)
    have hClosed : IsClosed (Subtype.val '' K : Set M) := (hK.image continuous_subtype_val).isClosed
    have hNear : ∀ᶠ q : CotangentBundle M in 𝓝 p, q.1 ∉ (Subtype.val '' K : Set M) :=
      continuous_cotangent_projection.continuousAt.preimage_mem_nhds (hClosed.isOpen_compl.mem_nhds hOut)
    have hEq : extendCotangentTest U a =ᶠ[𝓝 p] (fun _ => 0) := hNear.mono fun q hq =>
      image_eq_zero_of_notMem_tsupport (fun hz => hq (extendCotangentTest_support U a hK hSupp hz))
    exact hEq.contMDiffAt_iff.mpr contMDiffAt_const

/-- Extend an actual contravariant test by zero outside its open base region. -/
def extendContravariantTest (U : Opens M) (Q : ContravariantTwoTensor U) : ContravariantTwoTensor M := by
  classical
  exact fun x => if h : x ∈ U then Q ⟨x, h⟩ else 0

theorem extendContravariantTest_in_region (U : Opens M) (Q : ContravariantTwoTensor U) (x : U) :
    extendContravariantTest U Q x.val = Q x := dite_eq_left x.property

private theorem extendContravariantTest_outside_region (U : Opens M)
    (Q : ContravariantTwoTensor U) {x : M} (hx : x ∉ U) :
    extendContravariantTest U Q x = 0 := dite_eq_right hx

theorem intrinsicTensorPhase_extendContravariantTest (U : Opens M) (Q : ContravariantTwoTensor U) :
    intrinsicTensorPhase (extendContravariantTest U Q) = extendCotangentTest U (intrinsicTensorPhase Q) := by
  funext p
  by_cases hp : p.1 ∈ U
  · rw [extendCotangentTest, dite_eq_left (show p ∈ cotangentOver U from hp)]
    change extendContravariantTest U Q (⟨p.1, hp⟩ : U).val p.2.toLinearMap p.2.toLinearMap = _
    rw [extendContravariantTest_in_region]
    rfl
  · rw [extendCotangentTest, dite_eq_right (show p ∉ cotangentOver U from hp)]
    simp only [intrinsicTensorPhase, extendContravariantTest_outside_region U Q hp, LinearMap.zero_apply]

private theorem covectorCLM_add (ξ η : Covector) : covectorCLM (ξ + η) = covectorCLM ξ + covectorCLM η := by
  unfold covectorCLM
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- A symmetric tensor's coordinate components are recovered smoothly by
polarizing its quadratic evaluation. -/
theorem isSmoothContravariant_of_contMDiff_tensorPhase (Q : ContravariantTwoTensor M)
    (hs : ∀ x, (Q x).IsSymm)
    (hQ : ContMDiff CotangentModelWithCorners 𝓘(ℝ) ∞ (intrinsicTensorPhase Q)) : IsSmoothContravariant Q := by
  intro c i j
  let e := chartAt E c
  let φ (ξ : Covector) (y : E) := intrinsicTensorPhase Q (cotangentChartInverse c (y, ξ))
  have hφ (ξ : Covector) : ContDiffOn ℝ ∞ (φ ξ) e.target := by
    have hL : ContMDiff Model CoordinatePhaseModel ∞ (fun y : E => (y, ξ)) := contMDiff_id.prodMk contMDiff_const
    have hI := (contMDiffOn_cotangentChartInverse c).comp hL.contMDiffOn
      (show MapsTo (fun y : E => (y, ξ)) e.target (phaseTarget c) from fun _ h => ⟨h, trivial⟩)
    exact (hQ.comp_contMDiffOn hI).contDiffOn
  let ξ : Covector := fun k => if k = i then 1 else 0
  let η : Covector := fun k => if k = j then 1 else 0
  have hPolar (y : E) (hy : y ∈ e.target) :
      contravariantComponents Q c y i j = (φ (ξ + η) y - φ ξ y - φ η y) / 2 := by
    let x := e.symm y
    let a := coordinateCovectorBasis c x i
    let b := coordinateCovectorBasis c x j
    let _ : (cotangentTrivialization c).IsLinear ℝ := by
      unfold cotangentTrivialization
      infer_instance
    let T := (cotangentTrivialization c).symmL ℝ x
    have hx : x ∈ (cotangentTrivialization c).baseSet := by
      rw [cotangentTrivialization_baseSet]
      exact e.map_target hy
    have hSymm (ζ : Covector) : (T (covectorCLM ζ)).toLinearMap =
        ((cotangentTrivialization c).symm x (covectorCLM ζ)).toLinearMap :=
      congrArg (fun L => L.toLinearMap) ((cotangentTrivialization c).symmL_apply hx (covectorCLM ζ))
    have hξ : (T (covectorCLM ξ)).toLinearMap = a := hSymm ξ
    have hη : (T (covectorCLM η)).toLinearMap = b := hSymm η
    have hAdd : (T (covectorCLM (ξ + η))).toLinearMap = a + b := by
      rw [covectorCLM_add, map_add]
      exact congrArg₂ (· + ·) hξ hη
    change Q x a b = (Q x ((cotangentTrivialization c).symm x (covectorCLM (ξ + η))).toLinearMap
      ((cotangentTrivialization c).symm x (covectorCLM (ξ + η))).toLinearMap - Q x a a - Q x b b) / 2
    rw [← hSymm, hAdd]
    simp only [map_add, LinearMap.add_apply, (hs x).eq b a]
    ring
  exact ((((hφ (ξ + η)).sub (hφ ξ)).sub (hφ η)).div_const 2).congr hPolar

theorem extendContravariantTest_isTensorTest [T2Space M] (U : Opens M) (Q : ContravariantTwoTensor U)
    (hQ : IsTensorTest Q) : IsTensorTest (extendContravariantTest U Q) := by
  have hs (x : M) : (extendContravariantTest U Q x).IsSymm := by
    by_cases hx : x ∈ U
    · have h := extendContravariantTest_in_region U Q ⟨x, hx⟩
      rw [h]
      exact hQ.1 ⟨x, hx⟩
    · rw [extendContravariantTest_outside_region U Q hx]
      exact ⟨fun u v => by simp⟩
  let K := closure {x | Q x ≠ 0}
  have hK : IsCompact K := hQ.2.1
  have hK' := hK.image (continuous_subtype_val : Continuous (Subtype.val : U → M))
  have hSupp : closure {x | extendContravariantTest U Q x ≠ 0} ⊆ Subtype.val '' K := by
    apply closure_minimal _ hK'.isClosed
    intro x hx
    by_cases h : x ∈ U
    · refine ⟨⟨x, h⟩, subset_closure ?_, rfl⟩
      have he := extendContravariantTest_in_region U Q ⟨x, h⟩
      change Q ⟨x, h⟩ ≠ 0
      intro hZero
      exact hx (he.trans hZero)
    · exact (hx (extendContravariantTest_outside_region U Q h)).elim
  refine ⟨hs, hK'.of_isClosed_subset isClosed_closure hSupp, isSmoothContravariant_of_contMDiff_tensorPhase _ hs ?_⟩
  rw [intrinsicTensorPhase_extendContravariantTest]
  exact extendCotangentTest_contMDiff U _ (contMDiff_intrinsicTensorPhase Q hQ.2.2) hK (intrinsicTensorPhase_tsupport Q)

end AnalysisFormalization.Geometry.OpenRegion
