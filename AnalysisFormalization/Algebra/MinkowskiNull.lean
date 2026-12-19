module

public import AnalysisFormalization.Algebra.HermitianScreen
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace AnalysisFormalization.RicciSymbol.MinkowskiNull

open scoped BigOperators
open NullScreen

theorem symbolNorm_eq_coordinates (ξ : Covector) :
    symbolNorm minkowskiInverse ξ =
      -(ξ 0)^2 + (ξ 1)^2 + (ξ 2)^2 + (ξ 3)^2 := by
  simp [symbolNorm, minkowskiInverse, Fin.sum_univ_succ, Fin.isValue, pow_two, add_assoc]

private theorem covector_eq_zero_of_sum_sq_eq_zero (v : Covector)
    (h : (∑ a, (v a)^2) = 0) : v = 0 := by
  have squareZero := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (v a))).mp h
  funext a
  exact sq_eq_zero_iff.mp (squareZero a (Finset.mem_univ a))

/-- Every nonzero Minkowski-null covector has a nonzero temporal component. -/
theorem temporal_component_ne_zero (ξ : Covector) (hξ : ξ ≠ 0)
    (hs : symbolNorm minkowskiInverse ξ = 0) : ξ 0 ≠ 0 := by
  intro h0
  apply hξ
  apply covector_eq_zero_of_sum_sq_eq_zero
  simpa [symbolNorm_eq_coordinates, Fin.sum_univ_succ, Fin.isValue, add_assoc, h0] using hs

/-- A concrete gauge vector that removes all temporal components. -/
def temporalGaugeVector (ξ : Covector) (k : Tensor2) : Covector := fun b =>
  (k 0 b - ξ b * k 0 0 / (2 * ξ 0)) / ξ 0

/-- The representative obtained by removing the temporal row. -/
def gaugeFixedRep (ξ : Covector) (k : Tensor2) : Tensor2 :=
  k + pureGauge ξ (-temporalGaugeVector ξ k)

theorem gaugeFixedRep_temporal_row (ξ : Covector) (k : Tensor2) (h0 : ξ 0 ≠ 0) :
    ∀ b, gaugeFixedRep ξ k 0 b = 0 := by
  intro b
  simp only [gaugeFixedRep, Pi.add_apply, pureGauge, Pi.neg_apply, temporalGaugeVector]
  field_simp [h0]
  ring

theorem gaugeFixedRep_symmetric (ξ : Covector) (k : Tensor2)
    (hkSymm : IsSymmetricTensor k) : IsSymmetricTensor (gaugeFixedRep ξ k) := by
  intro a b
  simp only [gaugeFixedRep, Pi.add_apply, pureGauge, Pi.neg_apply]
  rw [hkSymm a b]
  ring

theorem gaugeFixedRep_kernel (ξ : Covector) (k : Tensor2)
    (hk : ∀ a b, ricciSymbol minkowskiInverse ξ k a b = 0) :
    ∀ a b, ricciSymbol minkowskiInverse ξ (gaugeFixedRep ξ k) a b = 0 := by
  intro a b
  rw [gaugeFixedRep, ricciSymbol_add, hk a b,
    ricciSymbol_pureGauge_eq_zero minkowskiInverse ξ (-temporalGaugeVector ξ k)
      minkowskiInverse_symmetric a b, zero_add]

theorem gaugeFixedRep_trace_zero (ξ : Covector) (k : Tensor2)
    (hkSymm : IsSymmetricTensor k) (hξ : ξ ≠ 0)
    (hs : symbolNorm minkowskiInverse ξ = 0)
    (hk : ∀ a b, ricciSymbol minkowskiInverse ξ k a b = 0) :
    metricTrace minkowskiInverse (gaugeFixedRep ξ k) = 0 := by
  have h0 := temporal_component_ne_zero ξ hξ hs
  have hrow := gaugeFixedRep_temporal_row ξ k h0
  have hsymm := gaugeFixedRep_symmetric ξ k hkSymm
  have hcol (a : Index) : gaugeFixedRep ξ k a 0 = 0 := by
    rw [hsymm a 0, hrow a]
  have hq := (null_kernel_iff_contracted minkowskiInverse ξ (gaugeFixedRep ξ k)
    hξ hs).mp (gaugeFixedRep_kernel ξ k hk)
  have hcontract : contracted minkowskiInverse ξ (gaugeFixedRep ξ k) 0 = 0 := by
    unfold contracted
    apply Finset.sum_eq_zero
    intro a ha
    rw [hcol a, mul_zero]
  have hq0 := hq 0
  rw [hcontract] at hq0
  have hmul : metricTrace minkowskiInverse (gaugeFixedRep ξ k) * ξ 0 = 0 := by
    linarith
  exact (mul_eq_zero.mp hmul).resolve_right h0

/-- Temporal gauge preserves the physical pairing of the amplitude with itself. -/
theorem gaugeFixedRep_physicalPairing (ξ : Covector) (k : Tensor2)
    (hkSymm : IsSymmetricTensor k) (hξ : ξ ≠ 0)
    (hs : symbolNorm minkowskiInverse ξ = 0)
    (hk : ∀ a b, ricciSymbol minkowskiInverse ξ k a b = 0) :
    physicalPairing minkowskiInverse (gaugeFixedRep ξ k) (gaugeFixedRep ξ k) =
      physicalPairing minkowskiInverse k k :=
  physicalPairing_add_pureGauge_both minkowskiInverse ξ k k
    (-temporalGaugeVector ξ k) (-temporalGaugeVector ξ k)
    minkowskiInverse_symmetric hkSymm hkSymm hξ hs hk hk

theorem physicalPairing_eq_sum_squares_of_temporal_zero (k : Tensor2)
    (hkSymm : IsSymmetricTensor k) (hrow : ∀ b, k 0 b = 0)
    (htrace : metricTrace minkowskiInverse k = 0) :
    physicalPairing minkowskiInverse k k = ∑ a, ∑ b, (k a b)^2 := by
  have diagonal (a b : Index) :
      (∑ c, ∑ d, minkowskiInverse a c * minkowskiInverse b d * k a b * k c d) =
        minkowskiInverse a a * minkowskiInverse b b * (k a b)^2 := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · ring
      · intro d _ hd
        simp [minkowskiInverse, Ne.symm hd]
      · simp
    · intro c _ hc
      simp [minkowskiInverse, Ne.symm hc]
    · simp
  simp only [physicalPairing, tensorPairing, htrace, zero_mul, zero_div, sub_zero, diagonal]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases ha : a = 0
  · subst a
    simp [hrow]
  · by_cases hb : b = 0
    · subst b
      simp [hkSymm a 0, hrow]
    · simp [minkowskiInverse, ha, hb]

/-- The diagonal pairing is the sum of squares in temporal gauge. -/
theorem physicalPairing_eq_gaugeFixed_sum_squares (ξ : Covector) (k : Tensor2)
    (hkSymm : IsSymmetricTensor k) (hξ : ξ ≠ 0)
    (hs : symbolNorm minkowskiInverse ξ = 0)
    (hk : ∀ a b, ricciSymbol minkowskiInverse ξ k a b = 0) :
    physicalPairing minkowskiInverse k k =
      ∑ a, ∑ b, (gaugeFixedRep ξ k a b)^2 := by
  calc
    physicalPairing minkowskiInverse k k =
        physicalPairing minkowskiInverse (gaugeFixedRep ξ k) (gaugeFixedRep ξ k) :=
      (gaugeFixedRep_physicalPairing ξ k hkSymm hξ hs hk).symm
    _ = _ := physicalPairing_eq_sum_squares_of_temporal_zero _
      (gaugeFixedRep_symmetric ξ k hkSymm)
      (gaugeFixedRep_temporal_row ξ k (temporal_component_ne_zero ξ hξ hs))
      (gaugeFixedRep_trace_zero ξ k hkSymm hξ hs hk)

theorem physicalPairing_self_nonneg (ξ : Covector) (k : Tensor2)
    (hkSymm : IsSymmetricTensor k) (hξ : ξ ≠ 0)
    (hs : symbolNorm minkowskiInverse ξ = 0)
    (hk : ∀ a b, ricciSymbol minkowskiInverse ξ k a b = 0) :
    0 ≤ physicalPairing minkowskiInverse k k := by
  rw [physicalPairing_eq_gaugeFixed_sum_squares ξ k hkSymm hξ hs hk]
  exact Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => sq_nonneg _

theorem physicalPairing_self_eq_zero_iff_pureGauge (ξ : Covector) (k : Tensor2)
    (hkSymm : IsSymmetricTensor k) (hξ : ξ ≠ 0)
    (hs : symbolNorm minkowskiInverse ξ = 0)
    (hk : ∀ a b, ricciSymbol minkowskiInverse ξ k a b = 0) :
    physicalPairing minkowskiInverse k k = 0 ↔ ∃ v : Covector, k = pureGauge ξ v := by
  constructor
  · intro hz
    rw [physicalPairing_eq_gaugeFixed_sum_squares ξ k hkSymm hξ hs hk] at hz
    have hrows : ∀ a ∈ (Finset.univ : Finset Index),
        (∑ b, (gaugeFixedRep ξ k a b)^2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg (gaugeFixedRep ξ k a b))).mp hz
    have hrep : gaugeFixedRep ξ k = 0 := by
      funext a
      exact covector_eq_zero_of_sum_sq_eq_zero (gaugeFixedRep ξ k a) (hrows a (Finset.mem_univ a))
    have subtract : gaugeFixedRep ξ k = k - pureGauge ξ (temporalGaugeVector ξ k) := by
      funext a b
      simp only [gaugeFixedRep, pureGauge, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
      ring
    exact ⟨temporalGaugeVector ξ k, sub_eq_zero.mp (subtract.symm.trans hrep)⟩
  · rintro ⟨v, hv⟩
    calc
      physicalPairing minkowskiInverse k k =
          physicalPairing minkowskiInverse k (pureGauge ξ v) := by rw [← hv]
      _ = 0 := physicalPairing_pureGauge_eq_zero_of_null_kernel
        minkowskiInverse ξ k v minkowskiInverse_symmetric hkSymm hξ hs hk

end AnalysisFormalization.RicciSymbol.MinkowskiNull
