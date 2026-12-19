module

public import AnalysisFormalization.Geometry.AuxiliaryConnection
public import AnalysisFormalization.Analysis.UniformLInfinity
public import AnalysisFormalization.Analysis.LocalAeBound

@[expose] public section

/-! # Restricted L∞ convergence of the coordinate connection error -/

noncomputable section

namespace AnalysisFormalization.Geometry.ConnectionErrorLInfinity

open Filter MeasureTheory
open scoped Topology ENNReal
open AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry.ConnectionDifference
open AnalysisFormalization.Geometry.ConnectionError
open AnalysisFormalization.Geometry.BackgroundConnection
open AnalysisFormalization.Geometry.InverseField
open AnalysisFormalization.Geometry.AuxiliaryConnection

def computedError
    (g₀ g₁ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (x : CoordinateSpace) : Connection :=
  (computedConnection g₁ x - computedConnection g₀ x) -
    christoffel (matrixInverse (metricComponents g₀ x)) (auxiliaryPerturbationJet g₀ g₀ g₁ x)

theorem computedError_eq_metricConnectionError
    (g₀ g₁ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (x : CoordinateSpace) (hn₀ : (g₀ x).Nondegenerate) (hn₁ : (g₁ x).Nondegenerate)
    (hs₀ : (g₀ x).IsSymm) (hs₁ : (g₁ x).IsSymm) :
    computedError g₀ g₁ x = metricConnectionError g₀ g₁ x hn₀ hn₁ := by
  have connection₀ := computedConnection_eq_metricConnection g₀ x hn₀ hs₀
  have connection₁ := computedConnection_eq_metricConnection g₁ x hn₁ hs₁
  have inverse₀ : matrixInverse (metricComponents g₀ x) = metricInverse (g₀ x) hn₀ := by
    unfold metricComponents metricInverse
    exact matrixInverse_covariant (g₀ x) hn₀ hs₀ coordinateBasis
  simp only [computedError, metricConnectionError, auxiliaryPerturbationJet,
    perturbationCovariantJet, connection₀, connection₁, inverse₀]

theorem continuousOn_computedError
    (U K : Set CoordinateSpace) (hU : IsOpen U) (hKU : K ⊆ U)
    (g₀ g₁ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hn₀ : ∀ x ∈ K, (g₀ x).Nondegenerate) (hn₁ : ∀ x ∈ K, (g₁ x).Nondegenerate)
    (hs₀ : ∀ x ∈ K, (g₀ x).IsSymm) (hs₁ : ∀ x ∈ K, (g₁ x).IsSymm)
    (hc₀ : ∀ a b, ContDiffOn ℝ 1 (fun y => metricComponents g₀ y a b) U)
    (hc₁ : ∀ a b, ContDiffOn ℝ 1 (fun y => metricComponents g₁ y a b) U) :
    ContinuousOn (computedError g₀ g₁) K := by
  have connection₀ := continuousOn_computedConnection g₀ U K hU hKU hc₀ hn₀ hs₀
  have connection₁ := continuousOn_computedConnection g₁ U K hU hKU hc₁ hn₁ hs₁
  have continuous_metric := (continuousOn_components_of_contDiffOn (metricComponents g₀) U hc₀).mono hKU
  have inverse := continuousOn_inverseMetric g₀ coordinateBasis K continuous_metric hn₀ hs₀
  have jet := continuousOn_auxiliaryPerturbationJet U K hU hKU g₀ g₀ g₁ hc₀ hn₀ hs₀ hc₀ hc₁
  exact (connection₁.sub connection₀).sub (continuousOn_christoffel _ _ K inverse jet)

theorem continuousOn_metricConnectionErrorOn
    (U K : Set CoordinateSpace) (hU : IsOpen U) (hKU : K ⊆ U)
    (g₀ g₁ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hn₀ : ∀ x ∈ K, (g₀ x).Nondegenerate) (hn₁ : ∀ x ∈ K, (g₁ x).Nondegenerate)
    (hs₀ : ∀ x ∈ K, (g₀ x).IsSymm) (hs₁ : ∀ x ∈ K, (g₁ x).IsSymm)
    (hc₀ : ∀ a b, ContDiffOn ℝ 1 (fun y => metricComponents g₀ y a b) U)
    (hc₁ : ∀ a b, ContDiffOn ℝ 1 (fun y => metricComponents g₁ y a b) U) :
    ContinuousOn (metricConnectionErrorOn K g₀ g₁ hn₀ hn₁) K := by
  refine (continuousOn_computedError U K hU hKU g₀ g₁ hn₀ hn₁ hs₀ hs₁ hc₀ hc₁).congr fun x hx => ?_
  rw [metricConnectionErrorOn_of_mem _ _ _ _ _ hx,
    computedError_eq_metricConnectionError g₀ g₁ x (hn₀ x hx) (hn₁ x hx) (hs₀ x hx) (hs₁ x hx)]

theorem metricConnectionError_memLp_top
    (μ : Measure CoordinateSpace)
    (U K : Set CoordinateSpace) (hU : IsOpen U) (hKU : K ⊆ U) (hK : IsCompact K)
    (g₀ g₁ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hn₀ : ∀ x ∈ K, (g₀ x).Nondegenerate) (hn₁ : ∀ x ∈ K, (g₁ x).Nondegenerate)
    (hs₀ : ∀ x ∈ K, (g₀ x).IsSymm) (hs₁ : ∀ x ∈ K, (g₁ x).IsSymm)
    (hc₀ : ∀ a b, ContDiffOn ℝ 1 (fun y => metricComponents g₀ y a b) U)
    (hc₁ : ∀ a b, ContDiffOn ℝ 1 (fun y => metricComponents g₁ y a b) U) :
    MemLp (metricConnectionErrorOn K g₀ g₁ hn₀ hn₁) ∞ (μ.restrict K) :=
  AnalysisFormalization.Analysis.LocalAeBound.memLp_top_restrict_of_continuousOn_isCompact
    μ hK hK.measurableSet
    (continuousOn_metricConnectionErrorOn U K hU hKU g₀ g₁ hn₀ hn₁ hs₀ hs₁ hc₀ hc₁)

theorem metricConnectionError_exists_tendstoLp
    (μ : Measure CoordinateSpace)
    (U K : Set CoordinateSpace) (hU : IsOpen U) (hKU : K ⊆ U) (hK : IsCompact K)
    (g₀ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (g : ℕ → CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hn₀ : ∀ x ∈ K, (g₀ x).Nondegenerate)
    (hn : ∀ n x, x ∈ K → (g n x).Nondegenerate)
    (hs₀ : ∀ x ∈ K, (g₀ x).IsSymm) (hs : ∀ n x, x ∈ K → (g n x).IsSymm)
    (hc₀ : ∀ a b, ContDiffOn ℝ 1 (fun y => metricComponents g₀ y a b) U)
    (hc : ∀ n a b, ContDiffOn ℝ 1 (fun y => metricComponents (g n) y a b) U)
    (hu : TendstoUniformlyOn (fun n => metricConnectionErrorOn K g₀ (g n) hn₀ (hn n))
      (fun _ => 0) atTop K) :
    ∃ hf : ∀ n, MemLp (metricConnectionErrorOn K g₀ (g n) hn₀ (hn n)) ∞ (μ.restrict K),
      Tendsto (fun n => (hf n).toLp (metricConnectionErrorOn K g₀ (g n) hn₀ (hn n))) atTop (𝓝 0) := by
  let f n := metricConnectionErrorOn K g₀ (g n) hn₀ (hn n)
  have membership (n : ℕ) : MemLp (f n) ∞ (μ.restrict K) :=
    metricConnectionError_memLp_top μ U K hU hKU hK g₀ (g n) hn₀ (hn n) hs₀ (hs n) hc₀ (hc n)
  exact ⟨membership, AnalysisFormalization.Analysis.tendsto_toLp_top_of_uniformlyOn_zero
    hK.measurableSet f membership hu⟩

end AnalysisFormalization.Geometry.ConnectionErrorLInfinity
