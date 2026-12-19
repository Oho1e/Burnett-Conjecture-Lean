module

public import AnalysisFormalization.Geometry.ConnectionDifference
public import AnalysisFormalization.Geometry.InverseField
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

/-! # Continuity and compact bounds for the computed metric connection -/

noncomputable section

namespace AnalysisFormalization.Geometry.BackgroundConnection

open AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry.ConnectionDifference
open AnalysisFormalization.Geometry.InverseField
open scoped BigOperators Topology

theorem continuousOn_components_of_contDiffOn
    (A : CoordinateSpace → Tensor2) (U : Set CoordinateSpace)
    (hc : ∀ a b, ContDiffOn ℝ 1 (fun x => A x a b) U) : ContinuousOn A U :=
  continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => (hc a b).continuousOn

theorem continuousOn_coordinateJet (A : CoordinateSpace → Tensor2)
    (U : Set CoordinateSpace) (hU : IsOpen U)
    (hc : ∀ a b, ContDiffOn ℝ 1 (fun x => A x a b) U) : ContinuousOn (coordinateJet A) U := by
  refine continuousOn_pi.mpr fun d => continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
  exact ((hc a b).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const

theorem continuousOn_christoffel {X : Type*} [TopologicalSpace X]
    (A : X → Tensor2) (J : X → FirstJet) (K : Set X)
    (hA : ContinuousOn A K) (hJ : ContinuousOn J K) :
    ContinuousOn (fun x => christoffel (A x) (J x)) K := by
  have entries_A (a d : Index) : ContinuousOn (fun x => A x a d) K :=
    continuousOn_pi.mp (continuousOn_pi.mp hA a) d
  have entries_J (d a b : Index) : ContinuousOn (fun x => J x d a b) K :=
    continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_pi.mp hJ d) a) b
  refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => continuousOn_pi.mpr fun c => ?_
  exact continuousOn_finsetSum Finset.univ fun d _ =>
    (entries_A a d).mul ((((entries_J b c d).add (entries_J c b d)).sub (entries_J d b c)).div_const 2)

/-- Compute the connection in coordinates using the inverse matrix and the first jet. -/
def computedConnection
    (g : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace) (x : CoordinateSpace) : Connection :=
  christoffel (matrixInverse (metricComponents g x)) (coordinateJet (metricComponents g) x)

theorem computedConnection_eq_metricConnection
    (g : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (x : CoordinateSpace) (hn : (g x).Nondegenerate) (hs : (g x).IsSymm) :
    computedConnection g x = metricConnection g x hn := by
  simp only [computedConnection, metricConnection, metricInverse, metricComponents,
    matrixInverse_covariant (g x) hn hs coordinateBasis]

theorem continuousOn_computedConnection
    (g : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (U K : Set CoordinateSpace) (hU : IsOpen U) (hKU : K ⊆ U)
    (hc : ∀ a b, ContDiffOn ℝ 1 (fun x => metricComponents g x a b) U)
    (hn : ∀ x ∈ K, (g x).Nondegenerate) (hs : ∀ x ∈ K, (g x).IsSymm) :
    ContinuousOn (computedConnection g) K := by
  have components := continuousOn_components_of_contDiffOn (metricComponents g) U hc
  have inverse := continuousOn_inverseMetric g coordinateBasis K (components.mono hKU) hn hs
  exact continuousOn_christoffel _ _ K inverse
    ((continuousOn_coordinateJet (metricComponents g) U hU hc).mono hKU)

theorem continuous_metricConnection_restrict
    (g : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (U K : Set CoordinateSpace) (hU : IsOpen U) (hKU : K ⊆ U)
    (hc : ∀ a b, ContDiffOn ℝ 1 (fun x => metricComponents g x a b) U)
    (hn : ∀ x ∈ K, (g x).Nondegenerate) (hs : ∀ x ∈ K, (g x).IsSymm) :
    Continuous (fun x : K => metricConnection g x (hn x x.property)) := by
  have eq : (fun x : K => computedConnection g x) =
      (fun x : K => metricConnection g x (hn x x.property)) :=
    funext fun x => computedConnection_eq_metricConnection g x (hn x x.property) (hs x x.property)
  exact eq ▸ (continuousOn_computedConnection g U K hU hKU hc hn hs).domRestrict

theorem exists_pos_bound_metricConnection
    (g : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (U K : Set CoordinateSpace) (hU : IsOpen U) (hKU : K ⊆ U) (hK : IsCompact K)
    (hc : ∀ a b, ContDiffOn ℝ 1 (fun x => metricComponents g x a b) U)
    (hn : ∀ x ∈ K, (g x).Nondegenerate) (hs : ∀ x ∈ K, (g x).IsSymm) :
    ∃ G > 0, ∀ x (hx : x ∈ K), ‖metricConnection g x (hn x hx)‖ ≤ G := by
  have compact := hK.image_of_continuousOn (continuousOn_computedConnection g U K hU hKU hc hn hs)
  obtain ⟨G, positive, bound⟩ := compact.isBounded.exists_pos_norm_le
  refine ⟨G, positive, fun x hx => ?_⟩
  rw [← computedConnection_eq_metricConnection g x (hn x hx) (hs x hx)]
  exact bound _ (Set.mem_image_of_mem _ hx)

end AnalysisFormalization.Geometry.BackgroundConnection
