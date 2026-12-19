module

public import AnalysisFormalization.Geometry.ConnectionErrorSequence
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-! # The first perturbation jet for a computed auxiliary connection -/

noncomputable section

namespace AnalysisFormalization.Geometry.AuxiliaryConnection

open AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry.ConnectionDifference
open AnalysisFormalization.Geometry.BackgroundConnection
open AnalysisFormalization.Geometry.ConnectionError
open AnalysisFormalization.Geometry.ConnectionErrorSequence
open Filter
open scoped Topology

def auxiliaryPerturbationJet
    (r g₀ g₁ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (x : CoordinateSpace) : FirstJet :=
  covariantJet (computedConnection r x)
    (metricComponents g₁ x - metricComponents g₀ x)
    (coordinateJet (fun y => metricComponents g₁ y - metricComponents g₀ y) x)

theorem continuousOn_covariantJet {X : Type*} [TopologicalSpace X]
    (Γ : X → Connection) (h : X → Tensor2) (dh : X → FirstJet) (S : Set X)
    (hΓ : ContinuousOn Γ S) (hh : ContinuousOn h S) (hdh : ContinuousOn dh S) :
    ContinuousOn (fun x => covariantJet (Γ x) (h x) (dh x)) S := by
  have Γ_component (e b c : Index) :=
    continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_pi.mp hΓ e) b) c
  have component (b c : Index) := continuousOn_pi.mp (continuousOn_pi.mp hh b) c
  have derivative (b c d : Index) :=
    continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_pi.mp hdh b) c) d
  refine continuousOn_pi.mpr fun b => continuousOn_pi.mpr fun c =>
    continuousOn_pi.mpr fun d => ?_
  have left := continuousOn_finsetSum Finset.univ fun e _ => (Γ_component e b c).mul (component e d)
  have right := continuousOn_finsetSum Finset.univ fun e _ => (Γ_component e b d).mul (component c e)
  exact ((derivative b c d).sub left).sub right

theorem continuousOn_auxiliaryPerturbationJet
    (U S : Set CoordinateSpace) (hU : IsOpen U) (hSU : S ⊆ U)
    (r g₀ g₁ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hrc : ∀ a b, ContDiffOn ℝ 1 (fun y => metricComponents r y a b) U)
    (hrn : ∀ x ∈ S, (r x).Nondegenerate) (hrs : ∀ x ∈ S, (r x).IsSymm)
    (hc₀ : ∀ a b, ContDiffOn ℝ 1 (fun y => metricComponents g₀ y a b) U)
    (hc₁ : ∀ a b, ContDiffOn ℝ 1 (fun y => metricComponents g₁ y a b) U) :
    ContinuousOn (auxiliaryPerturbationJet r g₀ g₁) S := by
  let difference (y : CoordinateSpace) := metricComponents g₁ y - metricComponents g₀ y
  have regular (a b : Index) : ContDiffOn ℝ 1 (fun y => difference y a b) U :=
    (hc₁ a b).sub (hc₀ a b)
  exact continuousOn_covariantJet (computedConnection r) difference (coordinateJet difference) S
    (continuousOn_computedConnection r U S hU hSU hrc hrn hrs)
    ((continuousOn_components_of_contDiffOn difference U regular).mono hSU)
    ((continuousOn_coordinateJet difference U hU regular).mono hSU)

/-- A compact bound for the auxiliary connection converts the covariant-jet
bound into a coordinate-jet bound once the metric difference is small. -/
theorem exists_eventual_rawJet_bound_of_auxiliary_bound
    (U K : Set CoordinateSpace) (hU : IsOpen U) (hKU : K ⊆ U) (hK : IsCompact K)
    (r g₀ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (g : ℕ → CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hrc : ∀ a b, ContDiffOn ℝ 1 (fun y => metricComponents r y a b) U)
    (hrn : ∀ x ∈ K, (r x).Nondegenerate) (hrs : ∀ x ∈ K, (r x).IsSymm)
    {D : ℝ} (hD : 0 ≤ D)
    (hcov : ∀ᶠ n in atTop, ∀ x ∈ K, ‖auxiliaryPerturbationJet r g₀ (g n) x‖ ≤ D)
    (hconv : TendstoUniformlyOn (fun n => metricComponents (g n)) (metricComponents g₀) atTop K) :
    ∃ D' : ℝ, 0 ≤ D' ∧ ∀ᶠ n in atTop, ∀ x ∈ K,
      ‖coordinateJet (fun y => metricComponents (g n) y - metricComponents g₀ y) x‖ ≤ D' := by
  obtain ⟨G, positive_G, bounded⟩ := exists_pos_bound_metricConnection r U K hU hKU hK hrc hrn hrs
  refine ⟨D + 8 * G, by positivity, ?_⟩
  filter_upwards [hcov, Metric.tendstoUniformlyOn_iff.mp hconv 1 zero_lt_one] with n cov_bound small
  intro x hx
  let h (y : CoordinateSpace) := metricComponents (g n) y - metricComponents g₀ y
  have small_component : ‖h x‖ ≤ 1 := by
    simpa only [h, dist_comm (metricComponents g₀ x), dist_eq_norm] using (small x hx).le
  have connection_bound : ‖computedConnection r x‖ ≤ G := by
    rw [computedConnection_eq_metricConnection r x (hrn x hx) (hrs x hx)]
    exact bounded x hx
  have product_bound : ‖computedConnection r x‖ * ‖h x‖ ≤ G := by
    simpa only [mul_one] using mul_le_mul connection_bound small_component (norm_nonneg _) positive_G.le
  calc
    ‖coordinateJet h x‖ ≤
        ‖auxiliaryPerturbationJet r g₀ (g n) x‖ + 8 * ‖computedConnection r x‖ * ‖h x‖ :=
      norm_rawJet_le_covariantJet (computedConnection r x) (h x) (coordinateJet h x)
    _ ≤ D + 8 * G := by
      rw [mul_assoc]
      exact add_le_add (cov_bound x hx) (mul_le_mul_of_nonneg_left product_bound (by norm_num))

theorem metricConnectionError_uniform_of_auxiliary_coordinate_bound
    (U K : Set CoordinateSpace) (hU : IsOpen U) (hKU : K ⊆ U) (hK : IsCompact K)
    (r g₀ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (g : ℕ → CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hrc : ∀ a b, ContDiffOn ℝ 1 (fun y => metricComponents r y a b) U)
    (hrn : ∀ x ∈ K, (r x).Nondegenerate) (hrs : ∀ x ∈ K, (r x).IsSymm)
    (hn₀ : ∀ x ∈ K, (g₀ x).Nondegenerate)
    (hn : ∀ n x, x ∈ K → (g n x).Nondegenerate)
    (hs₀ : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, (g₀ y).IsSymm)
    (hs : ∀ n x, x ∈ K → ∀ᶠ y in 𝓝 x, (g n y).IsSymm)
    (hc₀ : ∀ a b, ContDiffOn ℝ 1 (fun y => metricComponents g₀ y a b) U)
    (hd : ∀ n x, x ∈ K → DifferentiableComponentsAt (metricComponents (g n)) x)
    {D : ℝ} (hD : 0 ≤ D)
    (hcov : ∀ᶠ n in atTop, ∀ x ∈ K, ‖auxiliaryPerturbationJet r g₀ (g n) x‖ ≤ D)
    (hconv : TendstoUniformlyOn (fun n => metricComponents (g n)) (metricComponents g₀) atTop K) :
    TendstoUniformlyOn (fun n => metricConnectionErrorOn K g₀ (g n) hn₀ (hn n))
      (fun _ => 0) atTop K := by
  obtain ⟨_, nonnegative, coordinate_bound⟩ := exists_eventual_rawJet_bound_of_auxiliary_bound
    U K hU hKU hK r g₀ g hrc hrn hrs hD hcov hconv
  exact metricConnectionError_uniform_of_coordinate_bounds U K hU hKU hK g₀ g
    hn₀ hn hs₀ hs hc₀ hd nonnegative coordinate_bound hconv

end AnalysisFormalization.Geometry.AuxiliaryConnection
