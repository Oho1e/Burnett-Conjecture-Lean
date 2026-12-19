module

public import AnalysisFormalization.Analysis.TransportWard.Weyl.FrozenScalarCommutator
public import AnalysisFormalization.Analysis.FrozenTransport.V03MetricActionCoefficient
public import AnalysisFormalization.Analysis.TransportWard.Weyl.WindowedWeylFullSymbol
public import AnalysisFormalization.Analysis.PrincipalEnergy.Energy.CompactActualFourier
public import AnalysisFormalization.Analysis.PrincipalEnergy.Localization.GlobalFiniteMatrixCoefficient

@[expose] public section

/-! The actual frozen differential principal field with the same scalar
Weyl test on each Hessian row and column. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 4500

noncomputable section

namespace AnalysisFormalization.V03.Palatini

open Function MeasureTheory Filter AnalysisFormalization.A03 AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.Analysis.CarlesonEmbedding AnalysisFormalization.Analysis.FirstOrderDyadic
open AnalysisFormalization.Analysis.TransportWardSymbol (Mat)
open AnalysisFormalization.Analysis.SymmetricEnergy (coordinateDirection)
open scoped BigOperators ComplexConjugate ContDiff

private theorem actualFirstOrderAction_smul {a : E → E → ℂ} (ha : FrequencyOrderOne a)
    (u : SchwartzMap E ℂ) (c : ℂ) (x : E) :
    firstOrderAction a (c • u : SchwartzMap E ℂ) x = c * firstOrderAction a u x := by
  have hZero : firstOrderAction a (0 : SchwartzMap E ℂ) x = 0 := by
    simpa only [smul_zero, sub_self, one_mul] using
      firstOrderAction_sub_smul a ha x (0 : SchwartzMap E ℂ) 0 1
  simpa only [neg_smul, sub_neg_eq_add, zero_add, neg_mul, hZero] using
    firstOrderAction_sub_smul a ha x (0 : SchwartzMap E ℂ) u (-c)

local notation "D" => frozenSchwartzCoordinatePartial
local notation "J" => Fin 4 × Fin 4

/-- The second-order part of the actual coordinate density Euler
linearization, with the background matrix frozen at `G`. -/
def frozenDensityPrincipalSchwartzField {ι : Type*} [Fintype ι] (S : ι → Mat) (G : Mat)
    (u : ι → SchwartzMap E ℂ) (i : ι) : SchwartzMap E ℂ :=
  ∑ d : J, ∑ j, (-(metricActionCoefficient S (d.1,i) (d.2,j) G : ℂ)) • D d.1 (D d.2 (u j))

/-- The frozen principal Euler expression on the actual smooth output
of the same scalar Fourier test. -/
def frozenDensityPrincipalField {ι : Type*} [Fintype ι] (S : ι → Mat) (G : Mat)
    (u : ι → E → ℂ) (i : ι) (x : E) : ℂ :=
  ∑ d : J, ∑ j, (-(metricActionCoefficient S (d.1,i) (d.2,j) G : ℂ)) *
    physicalCoordinatePartial d.1 (physicalCoordinatePartial d.2 (u j)) x

theorem frozenDensityPrincipalSchwartzField_apply {ι : Type*} [Fintype ι] (S : ι → Mat) (G : Mat)
    (u : ι → SchwartzMap E ℂ) (i : ι) (x : E) :
    frozenDensityPrincipalSchwartzField S G u i x =
      frozenDensityPrincipalField S G (fun j => (u j : E → ℂ)) i x := by
  simp only [frozenDensityPrincipalSchwartzField, frozenDensityPrincipalField, sum_apply,
    smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro j _
  simp only [frozenSchwartzCoordinatePartial, LineDeriv.lineDerivOpCLM_apply, physicalCoordinatePartial]
  rfl

/-- The frozen commutator of the scalar and matrix operators, with sign `i[L,B]`. -/
def frozenDensityWeylCommutator {ι : Type*} [Fintype ι] (S : ι → Mat) (G : Mat)
    (a : E → E → ℂ) (u : ι → SchwartzMap E ℂ) (i : ι) (x : E) : ℂ :=
  Complex.I * (frozenDensityPrincipalField S G (fun j => firstOrderAction a (u j)) i x -
    firstOrderAction a (frozenDensityPrincipalSchwartzField S G u i) x)

theorem frozenDensityWeylCommutator_eq_leftActions {ι : Type*} [Fintype ι]
    (S : ι → Mat) (G : Mat) {a : E → E → ℂ} (h : ScaledJointOrderOne a)
    (u : ι → SchwartzMap E ℂ) (i : ι) (x : E) :
    frozenDensityWeylCommutator S G a u i x =
      ∑ d : J, ∑ j, (metricActionCoefficient S (d.1,i) (d.2,j) G : ℂ) *
        firstOrderAction (frozenSecondCommutatorSymbol a d.1 d.2) (u j) x := by
  let ha := h.firstBaseFrequency.frequency
  simp only [frozenDensityWeylCommutator, frozenDensityPrincipalField, frozenDensityPrincipalSchwartzField,
    firstOrderAction_finset_sum ha, actualFirstOrderAction_smul ha, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro j _
  rw [← frozenSecondCommutator_eq_leftAction h d.1 d.2 (u j) x]
  ring

/-- The concrete double-cutoff Weyl test from the native A03–A01 replay.
Here the only frozen object is the matrix in the Hessian coefficient. -/
theorem frozenDensityCompactWeylCommutator_eq_leftActions
    {ι : Type*} [Fintype ι] (S : ι → Mat) (G : Mat) (θ : E → ℝ) (β : E → E → ℂ) (R : ℝ)
    (h : CompactRadianTwoPointOrderOne (windowedWeylAmplitude θ β) R R)
    (hAmp : RadianOrdinaryDirectionalAmplitudeBounds (windowedWeylAmplitude θ β))
    (hPlateau : ∀ x ξ, β x ξ ≠ 0 → θ x = 1) (hβ : ScaledJointOrderOne (normalizedWeylSymbol β))
    (u : ι → SchwartzMap E ℂ) (i : ι) (x : E) :
    let a := windowedWeylLeftSymbol θ β R h
    frozenDensityWeylCommutator S G a u i x =
      ∑ d : J, ∑ j, (metricActionCoefficient S (d.1,i) (d.2,j) G : ℂ) *
        firstOrderAction (frozenSecondCommutatorSymbol a d.1 d.2) (u j) x := by
  intro a
  exact frozenDensityWeylCommutator_eq_leftActions S G
    (windowedWeyl_leftSymbol_scaled_order_one θ β R h hAmp hPlateau hβ) u i x

end AnalysisFormalization.V03.Palatini
