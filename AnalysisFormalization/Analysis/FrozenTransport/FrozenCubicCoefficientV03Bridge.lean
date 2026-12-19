module

public import AnalysisFormalization.Analysis.FrozenTransport.CompactReceivingCubicCoefficients
public import AnalysisFormalization.Analysis.FrozenTransport.FrozenDensityCubicVertex

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 7600000
noncomputable section

namespace AnalysisFormalization.C02

open AnalysisFormalization.A02.FrequencySplit (EnergyIndex)
open AnalysisFormalization.Analysis.TransportWardSymbol AnalysisFormalization.RicciSymbol AnalysisFormalization.V03 AnalysisFormalization.V04
open AnalysisFormalization.Microlocal.PhysicalDensity (OrderedPair)
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

def FrozenCubicCoefficientV03BridgeAux.orderedTensorBasis (k : OrderedPair) : Mat := Matrix.single k.1 k.2 1

open FrozenCubicCoefficientV03BridgeAux

private def coordinateDerivativeBasis (a : Index) : Cov := Pi.single a 1

/-- The ordered matrix basis identifies the same real coordinates throughout
the frozen energy and the V03/V04 coefficient and vertex. -/
def frozenActionOrderedBasis (k : OrderedPair) : Mat :=
  orderedTensorBasis k

namespace FrozenCoordinateJets

theorem frozenActionAxisJet_eq_plane (a : Index) (k : OrderedPair) :
    metricAxisJet frozenActionOrderedBasis (a,k) =
      planeJet (Pi.single a 1) (frozenActionOrderedBasis k) := by
  classical
  funext d b c
  by_cases h : d = a
  · subst d
    simp [metricAxisJet, planeJet]
  · simp [metricAxisJet, planeJet, h]

end FrozenCoordinateJets

open FrozenCoordinateJets (frozenActionAxisJet_eq_plane)

theorem frozenActionCubicLinear_eq_metricActionCoefficient_fderiv (G : Mat)
    (hG : G ∈ nonsingularMetricDomain) (a d : Index) (i j k : OrderedPair) :
    frozenActionCubicLinear G ((a,d),(i,j)) k =
      fderiv ℝ (metricActionCoefficient frozenActionOrderedBasis (a,i) (d,j)) G (frozenActionOrderedBasis k) := by
  let f := metricActionCoefficient frozenActionOrderedBasis (a,i) (d,j)
  let H := frozenActionOrderedBasis k
  have hC := (contDiffOn_metricActionCoefficient frozenActionOrderedBasis (a,i) (d,j)).contDiffAt
    (isOpen_nonsingularMetricDomain.mem_nhds hG)
  have hF : DifferentiableAt ℝ f G := hC.differentiableAt (by simp)
  have hPath : HasDerivAt (fun t : ℝ => G + t • H) H 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add G
    change HasDerivAt (fun t : ℝ => G + t • H) ((1 : ℝ) • H) 0 at h
    rw [one_smul] at h
    exact h
  have hBase : G = G + (0 : ℝ) • H := by rw [zero_smul, add_zero]
  have hDer := (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hPath hBase).deriv
  have hCubic : frozenActionCubicLinear G ((a,d),(i,j)) k =
      deriv (fun t : ℝ => metricKineticCoefficient (G + t • orderedTensorBasis k)
        (planeJet (coordinateDerivativeBasis a) (orderedTensorBasis i))
        (planeJet (coordinateDerivativeBasis d) (orderedTensorBasis j))) 0 :=
    frozenActionCubicLinear_derivative G hG ((a,d),(i,j)) k
  have hEq (t : ℝ) : f (G + t • H) = metricKineticCoefficient (G + t • orderedTensorBasis k)
      (planeJet (coordinateDerivativeBasis a) (orderedTensorBasis i))
      (planeJet (coordinateDerivativeBasis d) (orderedTensorBasis j)) := by
    unfold f metricActionCoefficient
    rw [frozenActionAxisJet_eq_plane, frozenActionAxisJet_eq_plane]
    rfl
  rw [← funext hEq] at hCubic
  exact hCubic.trans hDer

/-- The complex linear coefficient used in the V04 vertex is the same
component array as the real A02 coefficient of the second derivative. -/
theorem frozenDensityCubicDirection_eq_frozenActionCubicLinear (G : Mat)
    (hG : G ∈ nonsingularMetricDomain) (a d : Index) (i j : OrderedPair) (H : OrderedPair → ℂ) :
    densityCoefficientDirection frozenActionOrderedBasis G (a,i) (d,j) H =
      ∑ k, (frozenActionCubicLinear G ((a,d),(i,j)) k : ℂ) * H k := by
  unfold densityCoefficientDirection
  simp only [frozenActionCubicLinear_eq_metricActionCoefficient_fderiv G hG]

end AnalysisFormalization.C02
