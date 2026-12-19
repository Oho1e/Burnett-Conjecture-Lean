module

public import AnalysisFormalization.Analysis.FrozenTransport.Ward.WardAllScaleTensorAssembly
public import AnalysisFormalization.Analysis.FrozenTransport.Ward.WardAllScaleLorentzScreenPairing
public import AnalysisFormalization.Analysis.FrozenTransport.Ward.WardAllScaleActualComparable
public import AnalysisFormalization.Analysis.FrozenTransport.Ward.WardAllScaleTwoGaugePowers
public import AnalysisFormalization.Analysis.FrozenTransport.Ward.WardAllScaleHighGaugePowers
public import AnalysisFormalization.Analysis.FrozenTransport.Ward.WardAllScaleLowGaugeLiePowers
public import AnalysisFormalization.Analysis.FrozenTransport.Ward.WardAllScaleLowGaugeTensor
public import AnalysisFormalization.Analysis.FrozenTransport.Ward.WardAllScaleComparableTransfer

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 16400000

noncomputable section

namespace AnalysisFormalization.C02

open Set Matrix AnalysisFormalization.RicciSymbol AnalysisFormalization.A05 AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.P01 (ComplexComponents)
open AnalysisFormalization.Analysis.ProjectiveNullCaps (quadratic lowSlotWeight comparableSlotWeight)
open AnalysisFormalization.V08 (signedCyclicPhase normalizedGaugePotential)
open scoped Matrix

open AnalysisFormalization.C02.WardAllScaleTwoGaugePowersSupport (wardGaugePotentialAt wardTwoGaugePair raisedScreenBilinear)
open AnalysisFormalization.C02.WardAllScaleHighGaugePowersSupport (raisedWardScreenEntry raisedWardGaugeComponent)
open AnalysisFormalization.C02.WardAllScaleLowGaugeLiePowersSupport (wardLieVector)
open AnalysisFormalization.C02.WardAllScaleLowGaugeTensorSupport (normalizedGaugePotentialLinear)
private def wardExtendedTriadSymbol (F : Joint → ℂ) : Joint → ℂ := by
  classical
  exact wardTriadDomain.piecewise F 0

private theorem wardComparableSymbol_eq (ϑ : ℝ → ℝ) (κ : ℝ) (F : Joint → ℂ) (x : Joint) :
    wardComparableSymbol ϑ κ F x = (comparableSlotWeight ϑ κ x.1 x.2 (wardSignedThird x) : ℂ) *
      wardExtendedTriadSymbol F x := rfl

abbrev WardAllScaleRawTrilinearAux.WardEntry := ComplexComponents →ₗ[ℂ] ℂ

open WardAllScaleRawTrilinearAux

def WardAllScaleRawTrilinearSupport.wardEntryLinear (a b : Index) : WardEntry where
  toFun H := H a b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open WardAllScaleRawTrilinearSupport (wardEntryLinear)

def WardAllScaleRawTrilinearSupport.wardRaisedEntryLinear (m : Tensor2) (a b : Index) : WardEntry :=
  ∑ i : Index, ∑ j : Index, ((m a i : ℂ) * (m b j : ℂ)) • wardEntryLinear i j

open WardAllScaleRawTrilinearSupport (wardRaisedEntryLinear)

theorem WardAllScaleRawTrilinearSupport.wardRaisedEntryLinear_apply (m : Tensor2) (a b : Index) (H : ComplexComponents) :
    wardRaisedEntryLinear m a b H = raisedWardScreenEntry m H a b := by
  simp only [wardRaisedEntryLinear, LinearMap.sum_apply, LinearMap.smul_apply, wardEntryLinear,
    LinearMap.coe_mk, smul_eq_mul, raisedWardScreenEntry]
  rfl

open WardAllScaleRawTrilinearSupport (wardRaisedEntryLinear_apply)

def WardAllScaleRawTrilinearAux.wardPotentialEntryLinear (p : E) (i : Index) : WardEntry :=
  ((‖p‖⁻¹ : ℝ) : ℂ) • (LinearMap.proj i).comp (normalizedGaugePotentialLinear (endpointDirection p))

private theorem wardPotentialEntryLinear_apply (p : E) (i : Index) (H : ComplexComponents) :
    wardPotentialEntryLinear p i H = wardGaugePotentialAt p H i := rfl

def WardAllScaleRawTrilinearSupport.wardRaisedGaugeLinear (m : Tensor2) (p : E) (i : Index) : WardEntry :=
  ∑ j : Index, (m i j : ℂ) • wardPotentialEntryLinear p j

open WardAllScaleRawTrilinearSupport (wardRaisedGaugeLinear)

theorem WardAllScaleRawTrilinearSupport.wardRaisedGaugeLinear_apply (m : Tensor2) (p : E) (i : Index) (H : ComplexComponents) :
    wardRaisedGaugeLinear m p i H = raisedWardGaugeComponent m (wardGaugePotentialAt p H) i := by
  simp only [wardRaisedGaugeLinear, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    wardPotentialEntryLinear_apply, raisedWardGaugeComponent]

open WardAllScaleRawTrilinearSupport (wardRaisedGaugeLinear_apply)

def WardAllScaleRawTrilinearAux.wardGaugeDotEntryLinear (m : Tensor2) (p q : E) : WardEntry :=
  ∑ i : Index, (q i : ℂ) • wardRaisedGaugeLinear m p i

private theorem wardGaugeDotEntryLinear_apply (m : Tensor2) (p q : E) (H : ComplexComponents) :
    wardGaugeDotEntryLinear m p q H = ∑ i, raisedWardGaugeComponent m (wardGaugePotentialAt p H) i * (q i : ℂ) := by
  simp only [wardGaugeDotEntryLinear, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    wardRaisedGaugeLinear_apply, mul_comm]

def WardAllScaleRawTrilinearAux.wardScreenQuadraticLinear (m : Tensor2) (p : E) : WardEntry :=
  ∑ a : Index, ∑ b : Index, ((p a : ℂ) * (p b : ℂ)) • wardRaisedEntryLinear m a b

private theorem wardScreenQuadraticLinear_apply (m : Tensor2) (p : E) (H : ComplexComponents) :
    wardScreenQuadraticLinear m p H = raisedScreenBilinear m H p p := by
  simp only [wardScreenQuadraticLinear, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    wardRaisedEntryLinear_apply, raisedScreenBilinear]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

def WardAllScaleRawTrilinearSupport.wardThreeProduct (A B C : WardEntry) : WardTensorTrilinear :=
  (MultilinearMap.mkPiAlgebra ℂ (Fin 3) ℂ).compLinearMap ![A,B,C]

open WardAllScaleRawTrilinearSupport (wardThreeProduct)

theorem WardAllScaleRawTrilinearSupport.wardThreeProduct_apply (A B C : WardEntry) (H : Fin 3 → ComplexComponents) :
    wardThreeProduct A B C H = A (H 0) * B (H 1) * C (H 2) := by
  simp only [wardThreeProduct, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

open WardAllScaleRawTrilinearSupport (wardThreeProduct_apply)

theorem WardAllScaleRawTrilinearSupport.wardEntryLinear_apply (a b : Index) (H : ComplexComponents) : wardEntryLinear a b H = H a b := rfl

open WardAllScaleRawTrilinearSupport (wardEntryLinear_apply)

/-- Tensor form of the original two-gauge symbol with the physical slot first. -/
def wardTwoGaugePhysicalRawTrilinear (m : Tensor2) (w : ℝ) (a : E → ℝ) (x : Joint) : WardTensorTrilinear :=
  let r := -(x.1 + x.2)
  ((signedCyclicPhase a x.1 x.2 : ℂ) * (w : ℂ) * (quadratic m x.1 : ℂ)) •
    ∑ c : Index, wardThreeProduct (wardScreenQuadraticLinear m x.2)
      (wardRaisedGaugeLinear m x.2 c) (wardPotentialEntryLinear r c)

theorem wardTwoGaugePhysicalRawTrilinear_apply (m : Tensor2) (w : ℝ) (a : E → ℝ) (x : Joint)
    (H : Fin 3 → ComplexComponents) :
    wardTwoGaugePhysicalRawTrilinear m w a x H = wardTwoGaugePhysicalLowRaw m w a (H 1) (H 2) (H 0) x := by
  simp only [wardTwoGaugePhysicalRawTrilinear, smul_apply, sum_apply, smul_eq_mul,
    wardThreeProduct_apply, wardScreenQuadraticLinear_apply, wardPotentialEntryLinear_apply, wardRaisedGaugeLinear_apply,
    wardTwoGaugePhysicalLowRaw, wardTwoGaugeBracket, wardTwoGaugePair, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- Tensor form of the original two-gauge symbol with the low gauge first. -/
def wardTwoGaugeGaugeRawTrilinear (m : Tensor2) (w : ℝ) (a : E → ℝ) (x : Joint) : WardTensorTrilinear :=
  let r := -(x.1 + x.2)
  ((signedCyclicPhase a x.1 x.2 : ℂ) * (w : ℂ) * (quadratic m x.2 : ℂ)) •
    ∑ c : Index, wardThreeProduct (wardRaisedGaugeLinear m x.1 c)
      (wardScreenQuadraticLinear m x.1) (wardPotentialEntryLinear r c)

theorem wardTwoGaugeGaugeRawTrilinear_apply (m : Tensor2) (w : ℝ) (a : E → ℝ) (x : Joint)
    (H : Fin 3 → ComplexComponents) :
    wardTwoGaugeGaugeRawTrilinear m w a x H = wardTwoGaugeGaugeLowRaw m w a (H 0) (H 2) (H 1) x := by
  simp only [wardTwoGaugeGaugeRawTrilinear, smul_apply, sum_apply, smul_eq_mul,
    wardThreeProduct_apply, wardScreenQuadraticLinear_apply, wardPotentialEntryLinear_apply, wardRaisedGaugeLinear_apply,
    wardTwoGaugeGaugeLowRaw, wardTwoGaugeBracket, wardTwoGaugePair, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

def WardAllScaleRawTrilinearAux.wardHighGaugeFirstTrilinear (m : Tensor2) (q r : E) : WardTensorTrilinear :=
  (-(1 / 2) : ℂ) • (∑ a : Index, ∑ b : Index, wardThreeProduct (wardRaisedEntryLinear m a b)
       (wardEntryLinear a b) (wardGaugeDotEntryLinear m r q)) +
    ∑ a : Index, ∑ b : Index, ∑ c : Index, (q a : ℂ) • wardThreeProduct (wardRaisedEntryLinear m a b)
      (wardEntryLinear b c) (wardRaisedGaugeLinear m r c)

def WardAllScaleRawTrilinearAux.wardHighGaugeSecondTrilinear (m : Tensor2) (p r : E) : WardTensorTrilinear :=
  (-(1 / 2) : ℂ) • (∑ a : Index, ∑ b : Index, wardThreeProduct (wardEntryLinear a b)
       (wardRaisedEntryLinear m a b) (wardGaugeDotEntryLinear m r p)) +
    ∑ a : Index, ∑ b : Index, ∑ c : Index, (p a : ℂ) • wardThreeProduct (wardEntryLinear b c)
      (wardRaisedEntryLinear m a b) (wardRaisedGaugeLinear m r c)

private theorem wardTransportPairFactor (F : Index → Index → ℂ) (d : ℂ) :
    -(1 / 2 : ℂ) * (∑ a, ∑ b, F a b * d) =
      (-2 * d) * ((1 / 4 : ℂ) * ∑ a, ∑ b, F a b) := by
  simp only [← Finset.sum_mul]
  ring

private theorem wardHighGaugeFirstTrilinear_apply (m : Tensor2) (q r : E) (H : Fin 3 → ComplexComponents) :
    wardHighGaugeFirstTrilinear m q r H =
      wardHighGaugeBracket m (frozenWardScreenPair m (H 0) (H 1)) (H 0) (H 1)
        (wardGaugePotentialAt r (H 2)) q := by
  let v := wardGaugePotentialAt r (H 2)
  let D : ℂ := ∑ i, raisedWardGaugeComponent m v i * (q i : ℂ)
  let T (a b : Index) := raisedWardScreenEntry m (H 0) a b
  let P (a b : Index) := H 1 a b * T a b
  have hPair : (1 / 4 : ℂ) * (∑ a, ∑ b, P a b) = frozenWardScreenPair m (H 0) (H 1) :=
    (wardFrozenScreenPair_eq_raised m (H 0) (H 1)).symm
  calc
    _ = -(1 / 2 : ℂ) * (∑ a, ∑ b, T a b * H 1 a b * D) +
        ∑ a, ∑ b, ∑ c, (q a : ℂ) * (T a b * H 1 b c * raisedWardGaugeComponent m v c) := by
      simp only [wardHighGaugeFirstTrilinear, add_apply, smul_apply, sum_apply, smul_eq_mul,
        wardThreeProduct_apply, wardRaisedEntryLinear_apply, wardEntryLinear_apply,
        wardGaugeDotEntryLinear_apply, wardRaisedGaugeLinear_apply, T, D, v]
    _ = (-2 * D) * ((1 / 4 : ℂ) * ∑ a, ∑ b, P a b) +
        ∑ a, ∑ b, ∑ c, T a b * (q a : ℂ) * H 1 b c * raisedWardGaugeComponent m v c := by
      apply congrArg₂ (fun a b : ℂ => a + b)
      · refine Eq.trans ?_ (wardTransportPairFactor P D)
        apply congrArg (fun z : ℂ => -(1 / 2 : ℂ) * z)
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          congrArg (fun z : ℂ => z * D) (mul_comm (T a b) (H 1 a b))
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => by ring
    _ = _ := by
      rw [hPair]
      rfl

private theorem wardHighGaugeSecondTrilinear_apply (m : Tensor2) (p r : E) (H : Fin 3 → ComplexComponents)
    (hm : IsSymmetricTensor m) :
    wardHighGaugeSecondTrilinear m p r H =
      wardHighGaugeBracket m (frozenWardScreenPair m (H 0) (H 1)) (H 1) (H 0)
        (wardGaugePotentialAt r (H 2)) p := by
  let v := wardGaugePotentialAt r (H 2)
  let D : ℂ := ∑ i, raisedWardGaugeComponent m v i * (p i : ℂ)
  let T (a b : Index) := raisedWardScreenEntry m (H 1) a b
  let P (a b : Index) := H 0 a b * T a b
  have hPair : (1 / 4 : ℂ) * (∑ a, ∑ b, P a b) = frozenWardScreenPair m (H 0) (H 1) :=
    (wardFrozenScreenPair_eq_raised m (H 1) (H 0)).symm.trans
      (wardFrozenScreenPair_comm m hm (H 1) (H 0))
  calc
    _ = -(1 / 2 : ℂ) * (∑ a, ∑ b, P a b * D) +
        ∑ a, ∑ b, ∑ c, (p a : ℂ) * (H 0 b c * T a b * raisedWardGaugeComponent m v c) := by
      simp only [wardHighGaugeSecondTrilinear, add_apply, smul_apply, sum_apply, smul_eq_mul,
        wardThreeProduct_apply, wardRaisedEntryLinear_apply, wardEntryLinear_apply,
        wardGaugeDotEntryLinear_apply, wardRaisedGaugeLinear_apply, T, P, D, v]
    _ = (-2 * D) * ((1 / 4 : ℂ) * ∑ a, ∑ b, P a b) +
        ∑ a, ∑ b, ∑ c, T a b * (p a : ℂ) * H 0 b c * raisedWardGaugeComponent m v c := by
      apply congrArg₂ (fun a b : ℂ => a + b)
      · exact wardTransportPairFactor P D
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => by ring
    _ = _ := by
      rw [hPair]
      rfl

/-- Tensor form of the original one-high-gauge branch, before either
the first-low or comparable triad cutoff. -/
def wardOneHighGaugeRawTrilinear (m : Tensor2) (w : ℝ) (a : E → ℝ) (x : Joint) : WardTensorTrilinear :=
  let r := -(x.1 + x.2)
  ((signedCyclicPhase a x.1 x.2 : ℂ) * (w : ℂ)) •
    ((quadratic m x.1 : ℂ) • wardHighGaugeFirstTrilinear m x.2 r +
      (quadratic m x.2 : ℂ) • wardHighGaugeSecondTrilinear m x.1 r)

theorem wardOneHighGaugeRawTrilinear_apply (m : Tensor2) (w : ℝ) (a : E → ℝ) (x : Joint)
    (H : Fin 3 → ComplexComponents) (hm : IsSymmetricTensor m) :
    wardOneHighGaugeRawTrilinear m w a x H = wardOneHighGaugeRaw m w a (H 2) (H 0) (H 1) x := by
  simp only [wardOneHighGaugeRawTrilinear, smul_apply, add_apply,
    smul_eq_mul, wardHighGaugeFirstTrilinear_apply, wardHighGaugeSecondTrilinear_apply _ _ _ _ hm,
    wardOneHighGaugeRaw]
  rfl

def wardFirstLowTrilinear (ϑ : ℝ → ℝ) (κ : ℝ) (A : Joint → WardTensorTrilinear)
    (x : Joint) : WardTensorTrilinear := by
  classical
  exact if x.1 ≠ 0 ∧ x.2 ≠ 0 then
    (lowSlotWeight ϑ κ x.1 x.2 (-(x.1+x.2)) : ℂ) • A x
  else 0

theorem wardFirstLowTrilinear_apply (ϑ : ℝ → ℝ) (κ : ℝ) (A : Joint → WardTensorTrilinear)
    (H : Fin 3 → ComplexComponents) (x : Joint) :
    wardFirstLowTrilinear ϑ κ A x H = wardActualLowCut ϑ κ (fun y => A y H) x := by
  classical
  by_cases h : x.1 ≠ 0 ∧ x.2 ≠ 0
  · simp only [wardFirstLowTrilinear, wardActualLowCut, ite_eq_left h, smul_apply, smul_eq_mul]
  · simp only [wardFirstLowTrilinear, wardActualLowCut, ite_eq_right h, zero_apply]

def wardComparableTrilinear (ϑ : ℝ → ℝ) (κ : ℝ) (A : Joint → WardTensorTrilinear)
    (x : Joint) : WardTensorTrilinear := by
  classical
  exact if x ∈ wardTriadDomain then
    (comparableSlotWeight ϑ κ x.1 x.2 (wardSignedThird x) : ℂ) • A x
  else 0

theorem wardComparableTrilinear_apply (ϑ : ℝ → ℝ) (κ : ℝ) (A : Joint → WardTensorTrilinear)
    (H : Fin 3 → ComplexComponents) (x : Joint) :
    wardComparableTrilinear ϑ κ A x H = wardComparableSymbol ϑ κ (fun y => A y H) x := by
  classical
  rw [wardComparableSymbol_eq]
  by_cases h : x ∈ wardTriadDomain
  · simp only [wardComparableTrilinear, ite_eq_left h, smul_apply, smul_eq_mul,
      wardExtendedTriadSymbol, piecewise_eq_of_mem _ _ _ h]
  · simp only [wardComparableTrilinear, ite_eq_right h, zero_apply, wardExtendedTriadSymbol,
      piecewise_eq_of_notMem _ _ _ h]
    change 0 = _ * 0
    rw [mul_zero]

end AnalysisFormalization.C02
