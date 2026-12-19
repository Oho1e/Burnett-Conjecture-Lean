module

public import AnalysisFormalization.Analysis.FrozenTransport.Ward.WardAllScaleTensorAssembly
public import AnalysisFormalization.Analysis.FrozenTransport.Ward.WardAllScaleRawTrilinear
public import AnalysisFormalization.Analysis.FrozenTransport.Ward.WardAllScaleLowGaugeTensor
public import AnalysisFormalization.Analysis.FrozenTransport.Ward.WardAllScaleLowLieTrilinear
public import Mathlib.LinearAlgebra.Multilinear.Curry

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 7800
set_option maxHeartbeats 22000000

noncomputable section

namespace AnalysisFormalization.C02

open Set Filter MeasureTheory AnalysisFormalization.Fourier AnalysisFormalization.RicciSymbol AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A05
open AnalysisFormalization.P01 (ComplexComponents ProjectionSchwartzMatrix)
open AnalysisFormalization.Microlocal.PhysicalDensity (OrderedPair)
open AnalysisFormalization.C03 (ProjectedPatchLpBounds)
open scoped ContDiff Topology

open AnalysisFormalization.C02.WardAllScaleLowGaugeTensorSupport (wardMiddleTrilinear wardMiddleTrilinear_eq_symbol)

def WardAllScaleUniformTensorPatchSupport.wardMiddleTensorTrilinear (ϑ : ℝ → ℝ) (κ : ℝ) (m : Tensor2) (w : ℝ) (a : E → ℝ)
    (x : Joint) : WardTensorTrilinear := by
  let one := (MultilinearMap.ofSubsingletonₗ ℂ (RingHom.id ℂ) ComplexComponents ℂ (0 : Fin 1)).toLinearMap
  let two : (ComplexComponents →ₗ[ℂ] ComplexComponents →ₗ[ℂ] ℂ) →ₗ[ℂ]
      (Fin 2 → ComplexComponents) →ₘₗ[ℂ] ℂ :=
    (multilinearCurryLeftEquiv (RingHom.id ℂ) (fun _ : Fin 2 => ComplexComponents) ℂ).symm.toLinearMap.comp
      (LinearMap.llcomp ℂ ComplexComponents (ComplexComponents →ₗ[ℂ] ℂ) _ one)
  exact (two.comp (wardMiddleTrilinear ϑ κ m w a x)).uncurryLeft

open WardAllScaleUniformTensorPatchSupport (wardMiddleTensorTrilinear)

theorem WardAllScaleUniformTensorPatchSupport.wardMiddleTensorTrilinear_apply (ϑ : ℝ → ℝ) (κ : ℝ) (m : Tensor2) (w : ℝ) (a : E → ℝ)
    (x : Joint) (H : Fin 3 → ComplexComponents) :
    wardMiddleTensorTrilinear ϑ κ m w a x H = wardLowGaugeMiddleSymbol ϑ κ m w a (H 0) (H 1) (H 2) x :=
  wardMiddleTrilinear_eq_symbol ϑ κ m w a x (H 0) (H 1) (H 2)

open WardAllScaleUniformTensorPatchSupport (wardMiddleTensorTrilinear_apply)

/-- Physical slots for the seven terms carrying a physical phase on the
first-low and comparable sectors of the original Ward formula. -/
def wardPhysicalPhaseSlots : Fin 7 → Fin 3 → Bool :=
  ![![false,true,true], ![false,true,true], ![true,true,false], ![true,false,false], ![false,true,false],
    ![true,true,false], ![true,false,false]]

def wardPhysicalPhaseTensorSymbol (ϑ : ℝ → ℝ) (κ : ℝ) (m : Tensor2) (w : ℝ) (a : E → ℝ) :
    Fin 7 → Joint → WardTensorTrilinear :=
  ![wardMiddleTensorTrilinear ϑ κ m w a,
    wardFirstLowTrilinear ϑ κ (wardOneLowGaugeLieRawTrilinear m w a),
    wardFirstLowTrilinear ϑ κ (wardOneHighGaugeRawTrilinear m w a),
    wardFirstLowTrilinear ϑ κ (wardTwoGaugePhysicalRawTrilinear m w a),
    wardFirstLowTrilinear ϑ κ (wardTwoGaugeGaugeRawTrilinear m w a),
    wardComparableTrilinear ϑ κ (wardOneHighGaugeRawTrilinear m w a),
    wardComparableTrilinear ϑ κ (wardTwoGaugePhysicalRawTrilinear m w a)]

end AnalysisFormalization.C02
