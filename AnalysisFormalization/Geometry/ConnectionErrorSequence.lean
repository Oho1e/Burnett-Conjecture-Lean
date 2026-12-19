module

public import AnalysisFormalization.Geometry.PerturbationJet
public import AnalysisFormalization.Geometry.InverseSequence
public import AnalysisFormalization.Geometry.BackgroundConnection

@[expose] public section

/-! # Uniform connection error from coordinate first-jet bounds -/

noncomputable section

namespace AnalysisFormalization.Geometry.ConnectionErrorSequence

open AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry.ConnectionDifference
open AnalysisFormalization.Geometry.ConnectionError
open AnalysisFormalization.Geometry.PerturbationJet
open Filter
open scoped Topology

theorem covariantJet_reverse (Γ : Connection) (h : Tensor2) (dh : FirstJet) :
    covariantJet (-Γ) h (covariantJet Γ h dh) = dh := by
  funext b c d
  simp only [covariantJet, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

theorem norm_rawJet_le_covariantJet (Γ : Connection) (h : Tensor2) (dh : FirstJet) :
    ‖dh‖ ≤ ‖covariantJet Γ h dh‖ + 8 * ‖Γ‖ * ‖h‖ := by
  simpa only [covariantJet_reverse, norm_neg] using norm_covariantJet_le (-Γ) h (covariantJet Γ h dh)

/-- Compact control of the inverse and the background connection follows from the
coordinate metric assumptions, giving uniform convergence of the connection error. -/
theorem metricConnectionError_uniform_of_coordinate_bounds
    (U K : Set CoordinateSpace) (hU : IsOpen U) (hKU : K ⊆ U) (hK : IsCompact K)
    (g₀ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (g : ℕ → CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hn₀ : ∀ x ∈ K, (g₀ x).Nondegenerate)
    (hn : ∀ n x, x ∈ K → (g n x).Nondegenerate)
    (hs₀ : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, (g₀ y).IsSymm)
    (hs : ∀ n x, x ∈ K → ∀ᶠ y in 𝓝 x, (g n y).IsSymm)
    (hc₀ : ∀ a b, ContDiffOn ℝ 1 (fun y => metricComponents g₀ y a b) U)
    (hd : ∀ n x, x ∈ K → DifferentiableComponentsAt (metricComponents (g n)) x)
    {D : ℝ} (hD : 0 ≤ D)
    (hraw : ∀ᶠ n in atTop, ∀ x ∈ K,
      ‖coordinateJet (fun y => metricComponents (g n) y - metricComponents g₀ y) x‖ ≤ D)
    (hconv : TendstoUniformlyOn (fun n => metricComponents (g n)) (metricComponents g₀) atTop K) :
    TendstoUniformlyOn (fun n => metricConnectionErrorOn K g₀ (g n) hn₀ (hn n))
      (fun _ => 0) atTop K := by
  have symmetric₀ (x : CoordinateSpace) (hx : x ∈ K) : (g₀ x).IsSymm := (hs₀ x hx).self_of_nhds
  have symmetric (n : ℕ) (x : CoordinateSpace) (hx : x ∈ K) : (g n x).IsSymm :=
    (hs n x hx).self_of_nhds
  have continuous_on_K : ContinuousOn (metricComponents g₀) K :=
    (BackgroundConnection.continuousOn_components_of_contDiffOn (metricComponents g₀) U hc₀).mono hKU
  have hd₀ : ∀ x ∈ K, DifferentiableComponentsAt (metricComponents g₀) x := by
    intro x hx a b
    exact ((hc₀ a b).differentiableOn (by simp) x (hKU hx)).differentiableAt (hU.mem_nhds (hKU hx))
  obtain ⟨B, _, inverse_bound, inverse_estimates, _⟩ := InverseSequence.compact_uniform_inverseMetric
    atTop g₀ g coordinateBasis K hK continuous_on_K hn₀ symmetric₀ hn symmetric hconv
  have base : ∀ x (hx : x ∈ K), ‖metricInverse (g₀ x) (hn₀ x hx)‖ ≤ B := inverse_bound
  have small : ∀ᶠ n in atTop, ∀ x (hx : x ∈ K),
      16 * ‖metricComponents (g n) x - metricComponents g₀ x‖ *
        ‖metricInverse (g₀ x) (hn₀ x hx)‖ ≤ 1/2 := by
    filter_upwards [inverse_estimates] with n estimate x hx
    exact (estimate x hx).1
  obtain ⟨G, positive, bound⟩ := BackgroundConnection.exists_pos_bound_metricConnection
    g₀ U K hU hKU hK hc₀ hn₀ symmetric₀
  have jet := eventually_bound_perturbationCovariantJet K g₀ g hn₀ positive.le bound hraw hconv
  exact metricConnectionError_tendstoUniformlyOn K g₀ g hn₀ hn hs₀ hs hd₀ hd
    (H := D + 8 * G) (by positivity) base jet small hconv

end AnalysisFormalization.Geometry.ConnectionErrorSequence
