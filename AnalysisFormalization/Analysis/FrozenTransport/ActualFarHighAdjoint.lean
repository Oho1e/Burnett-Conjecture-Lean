module

public import AnalysisFormalization.Analysis.FrozenTransport.ActualFarPhysicalQuotient

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 3800

noncomputable section

namespace AnalysisFormalization.V10.OriginalGaugeCompatibility

open Set AnalysisFormalization.P01 AnalysisFormalization.C02 AnalysisFormalization.V03 AnalysisFormalization.V06
open AnalysisFormalization.A02.FrequencySplit (E Joint)
open AnalysisFormalization.Analysis.ProjectiveNullCaps AnalysisFormalization.Analysis.TransportWardSymbol
open AnalysisFormalization.Microlocal.PhysicalDensity (OrderedPair)
open AnalysisFormalization.RicciSymbol.TensorFrame (LorentzFrame)
open scoped ContDiff ComplexConjugate Matrix.Norms.Elementwise
private def orderedBasis (j : OrderedPair) : ScreenMatrix :=
  fun i k => if i = j.1 ∧ k = j.2 then 1 else 0

private theorem actualThin_column_conj (m : Form) (i o : ℝ) (hm : WideScreenFrequencySmooth i o m)
    {η : ℝ} (hη : 0 < η) (inn out : ℝ) (v : Vec) (k j : OrderedPair) :
    (thinScreenAngular m i o hm hη inn out).complex (-v) k j =
      conj ((thinScreenAngular m i o hm hη inn out).complex v k j) := by
  have hthin : thinConeProfile m η inn out (-v) = thinConeProfile m η inn out v := by
    rw [← neg_one_smul ℝ v]
    exact thinConeProfile_degreeZero m η inn out (-1) (by norm_num) v
  have hwide : (wideScreenAngular i o m hm).matrix (-v) k j = (wideScreenAngular i o m hm).matrix v k j := by
    have hEven : globalAngularScreenSymbol i o m (orderedBasis j) (fun s => (-v) s) =
        globalAngularScreenSymbol i o m (orderedBasis j) (fun s => v s) :=
      globalAngularScreenSymbol_even i o m (orderedBasis j) (fun s => v s)
    exact congrFun (congrFun hEven k.1) k.2
  simp only [RealOrderedAngularMatrix.complex, thinScreenAngular, Matrix.smul_apply, hthin, hwide,
    Complex.conj_ofReal]

theorem actualThinFarWeightedNumerator_highAdjoint (g : Mat) (a : Vec → ℝ)
    (odd : ∀ v : Vec, v ≠ 0 → a (-v) = -a v) (ϑ : ℝ → ℝ) (κ δ i o : ℝ)
    (hm : WideScreenFrequencySmooth i o (inverseMatrix g)) {η : ℝ} (hη : 0 < η) (inn out : ℝ)
    (k j l : OrderedPair) {p q r : Vec} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    conj (actualThinFarWeightedNumerator g a ϑ κ δ i o hm hη inn out k l j (-p) (-r) (-q)) =
      actualThinFarWeightedNumerator g a ϑ κ δ i o hm hη inn out k j l p q r := by
  have mask : lowSlotWeight ϑ κ (-p) (-r) (-q) = lowSlotWeight ϑ κ p q r := by
    simp [lowSlotWeight, add_comm]
  have angles : angularNearWeight ϑ δ (-p) (-r) (-q) = angularNearWeight ϑ δ p q r := by
    simp [angularNearWeight, projectiveWedgeSq_neg_left, projectiveWedgeSq_neg_right, mul_comm]
  let column (v : Vec) (j : OrderedPair) : OrderedPair → ℂ :=
    fun t => (thinScreenAngular (inverseMatrix g) i o hm hη inn out).complex v t j
  have hColumn (v : Vec) (j : OrderedPair) : column (-v) j = fun t => conj (column v j t) :=
    funext fun t => actualThin_column_conj (inverseMatrix g) i o hm hη inn out v t j
  have hNum : conj (physicalCubicNumerator orderedMetricDirection g a (-p) (column (-p) k)
      (-r) (column (-r) l) (-q) (column (-q) j)) =
      physicalCubicNumerator orderedMetricDirection g a p (column p k) q (column q j) r (column r l) := by
    rw [hColumn p k, hColumn r l, hColumn q j]
    exact physicalCubicNumerator_highAdjoint orderedMetricDirection g a odd hp hq hr (column p k) (column q j) (column r l)
  let weight : ℝ := lowSlotWeight ϑ κ p q r * (1 - angularNearWeight ϑ δ p q r)
  have hWeight : lowSlotWeight ϑ κ (-p) (-r) (-q) * (1 - angularNearWeight ϑ δ (-p) (-r) (-q)) = weight := by
    rw [mask, angles]
  unfold actualThinFarWeightedNumerator
  rw [hWeight, map_mul, Complex.conj_ofReal]
  exact congrArg (fun z : ℂ => (weight : ℂ) * z) hNum

def actualFarRadianKernel (g : Mat) (a : Vec → ℝ) (ϑ : ℝ → ℝ) (κ δ b i o : ℝ)
    (hm : WideScreenFrequencySmooth i o (inverseMatrix g)) {η : ℝ} (hη : 0 < η) (inn out : ℝ)
    (k j l : OrderedPair) (x : Joint) : ℂ :=
  (gaugeProjectionInfrared (2 * ‖x.2‖) : ℂ) * (gaugeProjectionInfrared (2 * ‖x.1 + x.2‖) : ℂ) *
    ((‖x.2‖ : ℂ) * actualThinFarCubicCorrection g a ϑ κ δ b i o hm hη inn out k j l
      (physicalFarProfilePoint x.1 x.2))

namespace FarKernelOrderSupport

theorem actualThinFar_zero_low (g : Mat) (a : Vec → ℝ) (ϑ : ℝ → ℝ) (κ δ b i o : ℝ)
    (hm : WideScreenFrequencySmooth i o (inverseMatrix g)) {η : ℝ} (hη : 0 < η) (inn out : ℝ)
    (k j l : OrderedPair) (q : Vec) :
    actualThinFarCubicCorrection g a ϑ κ δ b i o hm hη inn out k j l (physicalFarProfilePoint 0 q) = 0 := by
  have hphase : normalizedFarPhase (inverseMatrix g) (physicalFarProfilePoint 0 q) = 0 := by
    simp [physicalFarProfilePoint, unitRep, normalizedFarPhase, pairing, rowValue]
  simp [actualThinFarCubicCorrection, farPhysicalCubicCorrection, cutoffGuardedFarProfile,
    guardedFarCorrectionProfile, hphase, guardedFarReciprocal]

end FarKernelOrderSupport

open FarKernelOrderSupport

/-- Both exact high windows and the guarded physical quotient preserve the
adjunction of the true high slots. The constants are chosen on the original
compact family of frozen inverse metrics. -/
theorem exists_actualFarRadianKernel_highAdjoint {K : Set Form} (hK : IsCompact K)
    (hFrame : ∀ m ∈ K, Nonempty (LorentzFrame m)) (D : ℝ) (hD : 0 ≤ D) :
    ∃ c₀ b : ℝ, 0 < c₀ ∧ 0 < b ∧
      ∀ (g : Mat), inverseMatrix g ∈ K →
      ∀ (a : Vec → ℝ), (∀ x : Vec, x ≠ 0 → a (-x) = -a x) →
        (∀ d : ℝ, 0 < d → ∀ x : Vec, x ≠ 0 → a (d • x) = d * a x) →
        ContDiffOn ℝ 1 a ({0}ᶜ : Set Vec) →
      ∀ (ϑ : ℝ → ℝ), (∀ t : ℝ, 1 ≤ t → ϑ t = 0) →
        (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 4 → ϑ t = 1) →
      ∀ κ : ℝ, 0 < κ → κ < 1 / 16 → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∀ (i o : ℝ) (hm : WideScreenFrequencySmooth i o (inverseMatrix g)),
      ∀ (inn out : ℝ), 0 ≤ inn → inn < out → out ≤ D →
      ∀ (k j l : OrderedPair) (p q : Vec), ∀ hη : 0 < c * κ * δ ^ 2,
        conj (actualFarRadianKernel g a ϑ κ δ b i o hm hη inn out k l j (-p, p + q)) =
          actualFarRadianKernel g a ϑ κ δ b i o hm hη inn out k j l (p, q) := by
  obtain ⟨c₀, b, hc₀, hb, exactness⟩ := exists_actualThinFar_exact_physicalQuotient hK hFrame D hD
  refine ⟨c₀, b, hc₀, hb, ?_⟩
  intro g hg a odd hom ha ϑ cut flat κ hκ hs δ hδ hd c hc hc' i o hm inn out hin hio hout k j l p q hη
  have hzero : gaugeProjectionInfrared 0 = 0 := gaugeProjectionInfrared_zero (by norm_num)
  have hswapQ : -p + (p + q) = q := by abel
  by_cases hp : p = 0
  · subst p
    simp only [neg_zero, zero_add, actualFarRadianKernel, actualThinFar_zero_low, mul_zero, map_zero]
  by_cases hq : q = 0
  · subst q
    simp [actualFarRadianKernel, hzero]
  by_cases hr : p + q = 0
  · simp only [actualFarRadianKernel, hr, norm_zero, mul_zero, hzero, Complex.ofReal_zero,
      zero_mul, map_zero]
  have hr' : -(p + q) ≠ 0 := neg_ne_zero.mpr hr
  have sum := add_neg_cancel (p + q)
  have swapSum : -p + (p + q) + -q = 0 := by rw [hswapQ, add_neg_cancel]
  have phys := exactness g hg a odd hom ha ϑ cut flat κ hκ hs δ hδ hd c hc hc' i o hm inn out hin hio hout
  have eq := (phys k j l p q (-(p + q)) hp hq hr' sum hη).1
  have eq' := (phys k l j (-p) (p + q) (-q) (neg_ne_zero.mpr hp) hr (neg_ne_zero.mpr hq) swapSum hη).1
  have hnum := actualThinFarWeightedNumerator_highAdjoint g a odd ϑ κ δ i o hm hη inn out k j l hp hq hr'
  simp only [neg_neg] at hnum
  have hPhase : signedQuadraticPhase (inverseMatrix g) (-p) (p + q) =
      -signedQuadraticPhase (inverseMatrix g) p q :=
    signedQuadraticPhase_highAdjoint (inverseMatrix g) p q
  rw [hPhase] at eq'
  simp only [actualFarRadianKernel, hswapQ, eq', eq, map_mul, map_div₀, Complex.conj_ofReal, hnum,
    Complex.conj_I, Complex.ofReal_neg, map_neg, neg_mul_neg]
  ring

end AnalysisFormalization.V10.OriginalGaugeCompatibility
