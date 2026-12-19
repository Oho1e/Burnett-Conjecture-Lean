module

public import AnalysisFormalization.Analysis.TransportWard.Weyl.FrozenDensityPrincipalPhase
public import AnalysisFormalization.Analysis.TransportWard.Weyl.NormalizedHessianSymbol

@[expose] public section

/-! The phase of the frozen operator is the previously checked actual
coordinate Hessian in the orthonormal symmetric field slots. -/

set_option autoImplicit false

namespace AnalysisFormalization.V03.Palatini

open AnalysisFormalization.RicciSymbol
open AnalysisFormalization.V02
open AnalysisFormalization.Analysis.TransportWardSymbol (Mat principalHessianPairing)

theorem frozenDensityPrincipalPhase_eq_densityEulerPrincipalMatrix
    {ι : Type*} (S : ι → Mat) (G : Mat) :
    frozenDensityPrincipalPhase S G = densityEulerPrincipalMatrix S G := rfl

theorem frozenDensityPrincipalPhase_orthonormal_eq_fourierHessian
    (G : Mat) (p : Covector) (i j : SymmetricMetricSlot) :
    frozenDensityPrincipalPhase orthonormalMetricDirection G p i j =
      principalHessianPairing G p (orthonormalMetricDirection j) (orthonormalMetricDirection i) :=
  densityEulerPrincipalMatrix_eq_fourierHessian orthonormalMetricDirection G p i j

end AnalysisFormalization.V03.Palatini
