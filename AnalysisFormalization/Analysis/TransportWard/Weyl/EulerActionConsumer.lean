module

public import AnalysisFormalization.Geometry.IntrinsicRicciTrace
public import AnalysisFormalization.Geometry.ManifoldLorentzSignature
public import AnalysisFormalization.Geometry.ManifoldMetricTransition
public import AnalysisFormalization.Geometry.ManifoldVolumeRegularity
public import AnalysisFormalization.Analysis.TransportWard.Weyl.EulerActionIntegral

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3800000

noncomputable section

namespace AnalysisFormalization.V03.Palatini

open Filter MeasureTheory Set AnalysisFormalization.RicciSymbol AnalysisFormalization.Geometry
open ConnectionDifference CurvatureDifference ManifoldMetric ManifoldMetricTransition ManifoldBilinear
open AnalysisFormalization.V02.EinsteinHilbert
open AnalysisFormalization.Analysis.TransportWardSymbol (Mat)
open scoped BigOperators ContDiff Manifold Topology

local notation "E" => CoordinateSpace

private theorem coordinateJet_eq_of_eventuallyEq {g k : E → Mat} {x : E}
    (h : k =ᶠ[𝓝 x] g) :
    coordinateJet k x = coordinateJet g x := by
  funext a b c
  have hc : (fun y => k y b c) =ᶠ[𝓝 x] (fun y => g y b c) := by
    filter_upwards [h] with y hy
    exact congrFun (congrFun hy b) c
  exact DFunLike.congr_fun hc.fderiv_eq (EuclideanSpace.single a 1)

private theorem coordinateRicci_eq_of_germ {Γ Δ : E → Connection} {x : E}
    (h : Γ =ᶠ[𝓝 x] Δ) : coordinateRicci Γ x = coordinateRicci Δ x := by
  have hJ : coordinateConnectionJet Γ x = coordinateConnectionJet Δ x := by
    funext d a b c
    have hc : (fun y => Γ y a b c) =ᶠ[𝓝 x] (fun y => Δ y a b c) := by
      filter_upwards [h] with y hy
      exact congrFun (congrFun (congrFun hy a) b) c
    exact DFunLike.congr_fun hc.fderiv_eq (EuclideanSpace.single d 1)
  change ricci (Γ x) (coordinateConnectionJet Γ x) = ricci (Δ x) (coordinateConnectionJet Δ x)
  rw [h.self_of_nhds, hJ]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold Model ∞ M] [T2Space M]

/-- The original ungauged intrinsic vacuum annihilates compact tests of
the existing coordinate Euler density in the true lower metric components. -/
theorem integral_coordinateDensityEuler_eq_zero_of_intrinsicVacuum
    {ι : Type*} [Fintype ι] (S : ι → Mat) (hS : ∀ i, IsSymmetricTensor (S i))
    (B : Field (M := M)) (hB : IsSmooth B) (hSig : HasLorentzSignature B)
    (hVac : IntrinsicRicciTrace.IsVacuum B) (c : M) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ (chartAt E c).target) (g h : E → ι → ℝ)
    (hg : ContDiffOn ℝ ∞ g (chartAt E c).target) (hh : ContDiffOn ℝ ∞ h (chartAt E c).target)
    (hMatch : EqOn (assembledCoordinateMetric S g) (metricComponents (coordinateBilinear B c))
      (chartAt E c).target)
    (hSupport : ∀ y ∈ (chartAt E c).target \ K, h y = 0) :
    (∫ y in K, ∑ i, h y i * coordinateDensityEuler S g y i) = 0 := by
  let U := (chartAt E c).target
  let G := assembledCoordinateMetric S g
  let G₀ := metricComponents (coordinateBilinear B c)
  have hU : IsOpen U := (chartAt E c).open_target
  have hND (y : E) (hy : y ∈ U) : Matrix.det (assembleMetricComponents S (g y)) ≠ 0 := by
    change Matrix.det (assembledCoordinateMetric S g y) ≠ 0
    rw [hMatch hy]
    exact ManifoldVolumeRegularity.coordinate_det_ne_zero B hSig.isNondegenerate c hy
  have hGerm (y : E) (hy : y ∈ U) : G =ᶠ[𝓝 y] G₀ := by
    filter_upwards [hU.mem_nhds hy] with x hx
    exact hMatch hx
  have hRic (y : E) (hy : y ∈ U) (b d : Index) :
      coordinateRicci (coordinateConnectionFromMetric G) y b d = 0 := by
    have hΓ : coordinateConnectionFromMetric G =ᶠ[𝓝 y] coordinateConnectionFromMetric G₀ := by
      filter_upwards [hU.mem_nhds hy] with x hx
      have hxG := hGerm x hx
      simp only [coordinateConnectionFromMetric, hxG.self_of_nhds, coordinateJet_eq_of_eventuallyEq hxG]
    rw [coordinateRicci_eq_of_germ hΓ]
    exact IntrinsicRicciTrace.coordinateVacuum_of_intrinsic B hB hSig.isSymmetric
      hSig.isNondegenerate hVac c y hy b d
  exact integral_coordinateDensityEuler_eq_zero_of_coordinateVacuum S hS g h hU hK hKU
    hg hh hND hSupport hRic

end AnalysisFormalization.V03.Palatini
