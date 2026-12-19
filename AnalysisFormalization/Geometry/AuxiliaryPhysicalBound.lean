module

public import AnalysisFormalization.Geometry.AuxiliaryConnection
public import AnalysisFormalization.Geometry.CovariantTensorNorm
public import AnalysisFormalization.Analysis.LocalAeBound
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import AnalysisFormalization.Geometry.ConnectionErrorLInfinity

@[expose] public section

/-! # From local physical derivative bounds to convergence of the connection error -/

noncomputable section

namespace AnalysisFormalization.Geometry.AuxiliaryPhysicalBound

open MeasureTheory Filter
open scoped Topology ENNReal
open AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry.ConnectionDifference
open AnalysisFormalization.Geometry.AuxiliaryConnection
open AnalysisFormalization.Geometry.CovariantTensorNorm
open AnalysisFormalization.Geometry.BackgroundConnection
open AnalysisFormalization.Geometry.ConnectionError
open AnalysisFormalization.Analysis.LocalAeBound

theorem nondegenerate_of_posDef_components
    (r : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (x : CoordinateSpace) (hr : Matrix.PosDef (metricComponents r x)) : (r x).Nondegenerate := by
  apply LinearMap.BilinForm.nondegenerate_of_det_ne_zero (r x) coordinateBasis
  have matrix_eq : LinearMap.BilinForm.toMatrix coordinateBasis (r x) = metricComponents r x := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, metricComponents, FiberMetric.covariant]
  rw [matrix_eq]
  exact hr.det_pos.ne'

theorem symmetric_of_posDef_components
    (r : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (x : CoordinateSpace) (hr : Matrix.PosDef (metricComponents r x)) : (r x).IsSymm := by
  refine (LinearMap.BilinForm.isSymm_iff_basis coordinateBasis).2 fun i j => ?_
  simpa only [star_trivial, metricComponents, FiberMetric.covariant] using hr.1.apply j i

/-- The inverse-metric contraction controls the coordinate jet on the smaller compact set. -/
theorem exists_auxiliary_coordinate_bound_of_physical_LInfinity
    (μ : Measure CoordinateSpace)
    (U K S : Set CoordinateSpace) (hU : IsOpen U) (hS : IsCompact S)
    (hKS : K ⊆ interior S) (hSU : S ⊆ U)
    (hpos : ∀ V : Set CoordinateSpace, IsOpen V → V ⊆ U → V.Nonempty → μ V ≠ 0)
    (r g₀ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (g : ℕ → CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hrc : ∀ a b, ContDiffOn ℝ 1 (fun y => metricComponents r y a b) U)
    (hrp : ∀ x ∈ S, Matrix.PosDef (metricComponents r x))
    (hc₀ : ∀ a b, ContDiffOn ℝ 1 (fun y => metricComponents g₀ y a b) U)
    (hc : ∀ n a b, ContDiffOn ℝ 1 (fun y => metricComponents (g n) y a b) U)
    {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ n, eLpNormEssSup
      (fun x => norm3 (metricComponents r x) (auxiliaryPerturbationJet r g₀ (g n) x))
      (μ.restrict S) ≤ ENNReal.ofReal D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, x ∈ K → ‖auxiliaryPerturbationJet r g₀ (g n) x‖ ≤ C := by
  obtain ⟨C, positive_C, comparison⟩ := exists_uniform_norm3_control (metricComponents r) S hS
    (fun i => (hrc i i).continuousOn.mono hSU) hrp
  have inside : interior S ⊆ U := interior_subset.trans hSU
  refine ⟨C * D, mul_nonneg positive_C.le hD, fun n => ?_⟩
  have continuous_jet := continuousOn_auxiliaryPerturbationJet U (interior S) hU inside r g₀ (g n)
    hrc
    (fun x hx => nondegenerate_of_posDef_components r x (hrp x (interior_subset hx)))
    (fun x hx => symmetric_of_posDef_components r x (hrp x (interior_subset hx))) hc₀ (hc n)
  have component_bound : ∀ᵐ x ∂μ.restrict S, ‖auxiliaryPerturbationJet r g₀ (g n) x‖ ≤ C * D := by
    filter_upwards [ae_restrict_mem hS.measurableSet, ae_norm_le_of_eLpNorm_top_le hD (hb n)]
      with x hx physical_bound
    have bounded : norm3 (metricComponents r x) (auxiliaryPerturbationJet r g₀ (g n) x) ≤ D :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using physical_bound)
    exact (comparison x hx _).trans (mul_le_mul_of_nonneg_left bounded positive_C.le)
  exact norm_le_on_of_ae_restrict_of_local_pos μ isOpen_interior hKS interior_subset
    (fun V open_V subset nonempty => hpos V open_V (subset.trans inside) nonempty)
    continuous_jet.norm component_bound

theorem metricConnectionError_uniform_and_LInfinity_of_local_physical_bounds
    (μ : Measure CoordinateSpace)
    (U K : Set CoordinateSpace) (hU : IsOpen U) (hKU : K ⊆ U) (hK : IsCompact K)
    (hpos : ∀ V : Set CoordinateSpace, IsOpen V → V ⊆ U → V.Nonempty → μ V ≠ 0)
    (r g₀ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (g : ℕ → CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hrc : ∀ a b, ContDiffOn ℝ 1 (fun y => metricComponents r y a b) U)
    (hrp : ∀ x ∈ U, Matrix.PosDef (metricComponents r x))
    (hn₀ : ∀ x ∈ K, (g₀ x).Nondegenerate)
    (hn : ∀ n x, x ∈ K → (g n x).Nondegenerate)
    (hs₀ : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, (g₀ y).IsSymm)
    (hs : ∀ n x, x ∈ K → ∀ᶠ y in 𝓝 x, (g n y).IsSymm)
    (hc₀ : ∀ a b, ContDiffOn ℝ 1 (fun y => metricComponents g₀ y a b) U)
    (hc : ∀ n a b, ContDiffOn ℝ 1 (fun y => metricComponents (g n) y a b) U)
    (hb : ∀ S : Set CoordinateSpace, IsCompact S → S ⊆ U → ∃ D : ℝ, 0 ≤ D ∧
      ∀ n, eLpNormEssSup
        (fun x => norm3 (metricComponents r x) (auxiliaryPerturbationJet r g₀ (g n) x))
        (μ.restrict S) ≤ ENNReal.ofReal D)
    (hconv : TendstoUniformlyOn (fun n => metricComponents (g n)) (metricComponents g₀) atTop K) :
    (TendstoUniformlyOn (fun n => metricConnectionErrorOn K g₀ (g n) hn₀ (hn n))
      (fun _ => 0) atTop K) ∧
    ∃ hf : ∀ n, MemLp (metricConnectionErrorOn K g₀ (g n) hn₀ (hn n)) ∞ (μ.restrict K),
      Tendsto (fun n => (hf n).toLp (metricConnectionErrorOn K g₀ (g n) hn₀ (hn n)))
        atTop (𝓝 0) := by
  obtain ⟨S, compact, neighborhood, inside⟩ := exists_compact_between hK hU hKU
  obtain ⟨D, nonneg_D, physical_bound⟩ := hb S compact inside
  obtain ⟨C, nonneg_C, coordinate_bound⟩ := exists_auxiliary_coordinate_bound_of_physical_LInfinity
    μ U K S hU compact neighborhood inside hpos r g₀ g hrc (fun x hx => hrp x (inside hx))
    hc₀ hc nonneg_D physical_bound
  have differentiable (n : ℕ) (x : CoordinateSpace) (hx : x ∈ K) :
      DifferentiableComponentsAt (metricComponents (g n)) x := fun a b =>
    ((hc n a b).differentiableOn (by simp) x (hKU hx)).differentiableAt (hU.mem_nhds (hKU hx))
  have uniform := metricConnectionError_uniform_of_auxiliary_coordinate_bound U K hU hKU hK r g₀ g
    hrc (fun x hx => nondegenerate_of_posDef_components r x (hrp x (hKU hx)))
    (fun x hx => symmetric_of_posDef_components r x (hrp x (hKU hx)))
    hn₀ hn hs₀ hs hc₀ differentiable nonneg_C (Eventually.of_forall coordinate_bound) hconv
  exact ⟨uniform, ConnectionErrorLInfinity.metricConnectionError_exists_tendstoLp μ U K hU hKU hK
    g₀ g hn₀ hn (fun x hx => (hs₀ x hx).self_of_nhds)
    (fun n x hx => (hs n x hx).self_of_nhds) hc₀ hc uniform⟩

end AnalysisFormalization.Geometry.AuxiliaryPhysicalBound
