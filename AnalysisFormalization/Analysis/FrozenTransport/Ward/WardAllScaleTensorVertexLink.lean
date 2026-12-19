module

public import AnalysisFormalization.Analysis.FrozenTransport.Ward.WardAllScaleTensorBranchBounds
public import AnalysisFormalization.Analysis.FrozenTransport.Ward.WardAllScaleLorentzActualSlots
public import AnalysisFormalization.Analysis.FrozenTransport.Ward.WardAllScaleComparableTransfer

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 7400
set_option maxHeartbeats 18000000

noncomputable section

namespace AnalysisFormalization.C02

open Set Matrix AnalysisFormalization.RicciSymbol AnalysisFormalization.V06 AnalysisFormalization.A05 AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.Analysis.TransportWardSymbol
open AnalysisFormalization.Analysis.ProjectiveNullCaps (lowSlotWeight comparableSlotWeight)
open AnalysisFormalization.P01 (ComplexComponents ProjectionSchwartzMatrix)
open AnalysisFormalization.V08 (originalGaugeSpectrum signedCyclicPhase)
open scoped Matrix

private def wardExtendedTriadSymbol (F : Joint → ℂ) : Joint → ℂ := by
  classical
  exact wardTriadDomain.piecewise F 0

private theorem wardComparableSymbol_eq (ϑ : ℝ → ℝ) (κ : ℝ) (F : Joint → ℂ) (x : Joint) :
    wardComparableSymbol ϑ κ F x = (comparableSlotWeight ϑ κ x.1 x.2 (wardSignedThird x) : ℂ) *
      wardExtendedTriadSymbol F x := rfl

theorem WardAllScaleTensorVertexLinkSupport.wardActualTensorWeight_eq_originalSpectra (m : Tensor2) (physical : Fin 3 → Bool)
    (A : Joint → WardTensorTrilinear) (wi wo : ℝ) (hm : WideScreenFrequencySmooth wi wo m)
    {η : ℝ} (hη : 0 < η) (i o : ℝ) (z : ProjectionSchwartzMatrix) (x : Joint) :
    wardActualTensorWeight m physical A wi wo hm hη i o z x =
      A x (fun t => if physical t then wardActualThinSpectrum m wi wo hm hη i o z (wardPhaseCovector x t)
        else originalGaugeSpectrum z (wardPhaseCovector x t)) := by
  unfold wardActualTensorWeight
  congr 1
  funext t a b
  by_cases h : physical t = true
  · simp only [wardActualLowSlots, h, ite_true, wardActualThinSpectrum]
  · simp only [wardActualLowSlots, ite_eq_right h]
    rfl

open WardAllScaleTensorVertexLinkSupport (wardActualTensorWeight_eq_originalSpectra)

private theorem wardActualTensorWeight_cut_of_spectra (m : Tensor2) (physical : Fin 3 → Bool)
    (ϑ : ℝ → ℝ) (κ : ℝ) (A : Joint → WardTensorTrilinear) (wi wo : ℝ)
    (hm : WideScreenFrequencySmooth wi wo m) {η : ℝ} (hη : 0 < η) (i o : ℝ)
    (z : ProjectionSchwartzMatrix) (x : Joint) (hx : x ∈ wardTriadDomain)
    (u : Fin 3 → ComplexComponents) (Γ : ℂ)
    (hSlots : (fun t => if physical t then wardActualThinSpectrum m wi wo hm hη i o z (wardPhaseCovector x t)
      else originalGaugeSpectrum z (wardPhaseCovector x t)) = u) (hApply : A x u = Γ) :
    wardActualTensorWeight m physical (wardFirstLowTrilinear ϑ κ A) wi wo hm hη i o z x =
      (lowSlotWeight ϑ κ x.1 x.2 (wardSignedThird x) : ℂ) * Γ ∧
    wardActualTensorWeight m physical (wardComparableTrilinear ϑ κ A) wi wo hm hη i o z x =
      (comparableSlotWeight ϑ κ x.1 x.2 (wardSignedThird x) : ℂ) * Γ := by
  classical
  have hWeight (Q : Joint → WardTensorTrilinear) :
      wardActualTensorWeight m physical Q wi wo hm hη i o z x = Q x u :=
    (wardActualTensorWeight_eq_originalSpectra m physical Q wi wo hm hη i o z x).trans
      (congrArg (fun H : Fin 3 → ComplexComponents => Q x H) hSlots)
  have hAxes : x.1 ≠ 0 ∧ x.2 ≠ 0 := ⟨hx.1, hx.2.1⟩
  constructor
  · rw [hWeight, wardFirstLowTrilinear_apply]
    simp only [wardActualLowCut, ite_eq_left hAxes, hApply, wardSignedThird]
  · rw [hWeight, wardComparableTrilinear_apply]
    simp only [wardComparableSymbol_eq, wardExtendedTriadSymbol, piecewise_eq_of_mem _ _ _ hx, hApply]

private theorem wardHighGaugeSpectra_slots (m : Tensor2) (wi wo : ℝ)
    (hm : WideScreenFrequencySmooth wi wo m) {η : ℝ} (hη : 0 < η) (i o : ℝ)
    (z : ProjectionSchwartzMatrix) (p q : E) :
    let H := wardActualThinSpectrum m wi wo hm hη i o z
    (fun j : Fin 3 => if (![true,true,false] : Fin 3 → Bool) j then H (wardPhaseCovector (p,q) j)
        else originalGaugeSpectrum z (wardPhaseCovector (p,q) j)) =
      ![H p, H q, originalGaugeSpectrum z (-(p+q))] := by
  intro H
  funext j
  fin_cases j <;> rfl

/-- The exact high-gauge energy integrand is the bounded ordered tensor
form on both the first-low and the comparable sectors. -/
theorem wardActualHighGauge_cut_tensor_eq_vertex (G : Mat) (hG : IsUnit G) (hg : IsSymmetricTensor G)
    (f : TensorFrame.LorentzFrame (inverseMatrix G)) (a : E → ℝ) (ϑ : ℝ → ℝ) (κ : ℝ)
    (wi wo : ℝ) (hm : WideScreenFrequencySmooth wi wo (inverseMatrix G)) {η : ℝ} (hη : 0 < η)
    (i o ε : ℝ) (hi : 0 ≤ i) (hio : i < o) (hSmall : o * η ≤ ε)
    (hWindow : ∀ e : Covector, e ⬝ᵥ e = 1 → |symbolNorm (inverseMatrix G) e| < ε →
      screenSecondDirection (inverseMatrix G) e ≠ 0 ∧
      IsUnit (screenMetricExtension (inverseMatrix G) (screenDirectionProjection (inverseMatrix G) e)).det)
    (z : ProjectionSchwartzMatrix) (hz : ∀ a b, z a b = z b a) (p q : E) (hx : (p,q) ∈ wardTriadDomain) :
    let r := -(p+q)
    let B := inverseMatrix G
    let H := wardActualThinSpectrum B wi wo hm hη i o z
    let Γ := (signedCyclicPhase a p q : ℂ) * complexPrincipalVertex G (fun i => p i) (H p)
      (fun i => q i) (H q) (fun i => r i) (originalGaugeSpectrum z r)
    let A := wardOneHighGaugeRawTrilinear B (metricDensity G) a
    wardActualTensorWeight B ![true,true,false] (wardFirstLowTrilinear ϑ κ A) wi wo hm hη i o z (p,q) =
      (lowSlotWeight ϑ κ p q r : ℂ) * Γ ∧
    wardActualTensorWeight B ![true,true,false] (wardComparableTrilinear ϑ κ A) wi wo hm hη i o z (p,q) =
      (comparableSlotWeight ϑ κ p q r : ℂ) * Γ := by
  classical
  intro r B H Γ A
  have hSym : IsSymmetricTensor B := by
    change IsSymmetricTensor (inverseMatrix G)
    rw [← f.inverseMetric_eq]
    exact TensorFrame.inverseMetric_symmetric f.components
  have hx' : p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 := hx
  have hv := wardActualHighGaugeRaw_eq_vertex G hG hg f a wi wo hm hη i o ε hi hio hSmall hWindow z hz p q hx'.2.2
  let u : Fin 3 → ComplexComponents := ![H p, H q, originalGaugeSpectrum z r]
  have hApply : A (p,q) u = Γ :=
    (wardOneHighGaugeRawTrilinear_apply (B : Tensor2) (metricDensity G) a (p,q) u hSym).trans hv.symm
  exact wardActualTensorWeight_cut_of_spectra B ![true,true,false] ϑ κ A wi wo hm hη i o z (p,q) hx u Γ
    (wardHighGaugeSpectra_slots B wi wo hm hη i o z p q) hApply


section TwoGauge

variable (G : Mat) (hG : IsUnit G) (hg : IsSymmetricTensor G)
    (f : TensorFrame.LorentzFrame (inverseMatrix G)) (a : E → ℝ) (ϑ : ℝ → ℝ) (κ : ℝ)
    (wi wo : ℝ) (hm : WideScreenFrequencySmooth wi wo (inverseMatrix G)) {η : ℝ} (hη : 0 < η)
    (i o ε : ℝ) (hi : 0 ≤ i) (hio : i < o) (hSmall : o * η ≤ ε)
    (hWindow : ∀ e : Covector, e ⬝ᵥ e = 1 → |symbolNorm (inverseMatrix G) e| < ε →
      screenSecondDirection (inverseMatrix G) e ≠ 0 ∧
      IsUnit (screenMetricExtension (inverseMatrix G) (screenDirectionProjection (inverseMatrix G) e)).det)
    (z : ProjectionSchwartzMatrix) (hz : ∀ a b, z a b = z b a) (p q : E)

include hG hg f hi hio hSmall hWindow hz

theorem wardActualTwoGauge_physical_cut_tensor_eq_vertex (hx : (p,q) ∈ wardTriadDomain) :
    let r := -(p+q)
    let B := inverseMatrix G
    let H := wardActualThinSpectrum B wi wo hm hη i o z
    let Γ := (signedCyclicPhase a p q : ℂ) * complexPrincipalVertex G (fun i => p i) (H p)
      (fun i => q i) (originalGaugeSpectrum z q) (fun i => r i) (originalGaugeSpectrum z r)
    let A := wardTwoGaugePhysicalRawTrilinear B (metricDensity G) a
    wardActualTensorWeight B ![true,false,false] (wardFirstLowTrilinear ϑ κ A) wi wo hm hη i o z (p,q) =
      (lowSlotWeight ϑ κ p q r : ℂ) * Γ ∧
    wardActualTensorWeight B ![true,false,false] (wardComparableTrilinear ϑ κ A) wi wo hm hη i o z (p,q) =
      (comparableSlotWeight ϑ κ p q r : ℂ) * Γ := by
  classical
  intro r B H Γ A
  have hx' : p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 := hx
  let u : Fin 3 → ComplexComponents := ![H p, originalGaugeSpectrum z q, originalGaugeSpectrum z r]
  have hSlots : (fun j : Fin 3 => if (![true,false,false] : Fin 3 → Bool) j then H (wardPhaseCovector (p,q) j)
      else originalGaugeSpectrum z (wardPhaseCovector (p,q) j)) = u := by
    funext j
    fin_cases j <;> rfl
  have hv := wardActualTwoGaugePhysicalRaw_eq_vertex G hG hg f a wi wo hm hη i o ε hi hio hSmall hWindow z hz p q hx'.2.1 hx'.2.2
  have hApply : A (p,q) u = Γ :=
    (wardTwoGaugePhysicalRawTrilinear_apply (B : Tensor2) (metricDensity G) a (p,q) u).trans hv.symm
  exact wardActualTensorWeight_cut_of_spectra B ![true,false,false] ϑ κ A wi wo hm hη i o z (p,q) hx u Γ
    hSlots hApply

theorem wardActualTwoGauge_gauge_cut_tensor_eq_vertex (hx : (p,q) ∈ wardTriadDomain) :
    let r := -(p+q)
    let B := inverseMatrix G
    let H := wardActualThinSpectrum B wi wo hm hη i o z
    let Γ := (signedCyclicPhase a p q : ℂ) * complexPrincipalVertex G (fun i => p i) (originalGaugeSpectrum z p)
      (fun i => q i) (H q) (fun i => r i) (originalGaugeSpectrum z r)
    let A := wardTwoGaugeGaugeRawTrilinear B (metricDensity G) a
    wardActualTensorWeight B ![false,true,false] (wardFirstLowTrilinear ϑ κ A) wi wo hm hη i o z (p,q) =
      (lowSlotWeight ϑ κ p q r : ℂ) * Γ := by
  classical
  intro r B H Γ A
  have hx' : p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 := hx
  let u : Fin 3 → ComplexComponents := ![originalGaugeSpectrum z p, H q, originalGaugeSpectrum z r]
  have hSlots : (fun j : Fin 3 => if (![false,true,false] : Fin 3 → Bool) j then H (wardPhaseCovector (p,q) j)
      else originalGaugeSpectrum z (wardPhaseCovector (p,q) j)) = u := by
    funext j
    fin_cases j <;> rfl
  have hv := wardActualTwoGaugeGaugeRaw_eq_vertex G hG hg f a wi wo hm hη i o ε hi hio hSmall hWindow z hz p q hx'.1 hx'.2.2
  have hApply : A (p,q) u = Γ :=
    (wardTwoGaugeGaugeRawTrilinear_apply (B : Tensor2) (metricDensity G) a (p,q) u).trans hv.symm
  exact (wardActualTensorWeight_cut_of_spectra B ![false,true,false] ϑ κ A wi wo hm hη i o z (p,q)
    hx u Γ hSlots hApply).1

end TwoGauge

theorem wardActualLowLie_tensor_eq_raw (m : Tensor2) (w : ℝ) (a : E → ℝ) (ϑ : ℝ → ℝ) (κ : ℝ)
    (wi wo : ℝ) (hm : WideScreenFrequencySmooth wi wo m) {η : ℝ} (hη : 0 < η) (i o : ℝ)
    (z : ProjectionSchwartzMatrix) (p q : E) :
    let H := wardActualThinSpectrum m wi wo hm hη i o z
    wardActualTensorWeight m ![false,true,true] (wardFirstLowTrilinear ϑ κ (wardOneLowGaugeLieRawTrilinear m w a))
        wi wo hm hη i o z (p,q) =
      wardActualLowCut ϑ κ (wardOneLowGaugeLieRaw m w a (originalGaugeSpectrum z p) (H q) (H (-(p+q)))) (p,q) := by
  intro H
  let u : Fin 3 → ComplexComponents := ![originalGaugeSpectrum z p, H q, H (-(p+q))]
  have hSlots : (fun j : Fin 3 => if (![false,true,true] : Fin 3 → Bool) j then H (wardPhaseCovector (p,q) j)
      else originalGaugeSpectrum z (wardPhaseCovector (p,q) j)) = u := by
    funext j
    fin_cases j <;> rfl
  rw [wardActualTensorWeight_eq_originalSpectra, hSlots, wardFirstLowTrilinear_apply]
  simp only [wardOneLowGaugeLieRawTrilinear_apply]
  rfl

end AnalysisFormalization.C02
