module

public import AnalysisFormalization.Algebra.QuadraticDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

noncomputable section

namespace AnalysisFormalization.RicciSymbol

open scoped BigOperators

/-- On the null cone the kernel condition makes the trace-adjusted contraction vanish. -/
theorem null_kernel_iff_contracted
    (gInv : Tensor2) (ξ : Covector) (k : Tensor2)
    (hξ : ξ ≠ 0) (hs : symbolNorm gInv ξ = 0) :
    (∀ a b, ricciSymbol gInv ξ k a b = 0) ↔
      ∀ b, contracted gInv ξ k b = metricTrace gInv k * ξ b / 2 := by
  let r : Covector := fun b => contracted gInv ξ k b - metricTrace gInv k * ξ b / 2
  have symbol (a b : Index) :
      ricciSymbol gInv ξ k a b = -(ξ a * r b + ξ b * r a) / 2 := by
    rw [ricciSymbol, hs]
    dsimp only [r]
    ring
  constructor
  · intro hk
    have nonzeroComponent : ∃ i, ξ i ≠ 0 := by
      by_contra! allZero
      exact hξ (funext allZero)
    obtain ⟨i, hi⟩ := nonzeroComponent
    have row (b : Index) : ξ i * r b + ξ b * r i = 0 := by
      have h := hk i b
      rw [symbol] at h
      linarith only [h]
    have ri : r i = 0 := by
      have h : ξ i * r i = 0 := by linarith only [row i]
      exact (mul_eq_zero.mp h).resolve_left hi
    intro b
    have h : ξ i * r b = 0 := by simpa only [ri, mul_zero, add_zero] using row b
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hi)
  · intro hq a b
    have vanish (i : Index) : r i = 0 := sub_eq_zero.mpr (hq i)
    simp only [symbol, vanish, mul_zero, add_zero, neg_zero, zero_div]

theorem tensorPairing_outerProduct (gInv k : Tensor2) (u v : Covector) :
    tensorPairing gInv k (fun c d => u c * v d) =
      ∑ a, ∑ b, raiseCovector gInv u a * raiseCovector gInv v b * k a b := by
  unfold tensorPairing
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold raiseCovector
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

private theorem outer_contraction (gInv k : Tensor2) (u v : Covector) :
    tensorPairing gInv k (fun c d => u c * v d) =
      ∑ b, contracted gInv u k b * raiseCovector gInv v b := by
  rw [tensorPairing_outerProduct, Finset.sum_comm]
  simp only [contracted, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem tensorPairing_pureGauge (gInv k : Tensor2) (ξ v : Covector)
    (hkSymm : IsSymmetricTensor k) :
    tensorPairing gInv k (pureGauge ξ v) =
      2 * ∑ b, contracted gInv ξ k b * raiseCovector gInv v b := by
  have transposePairing :
      tensorPairing gInv k (fun c d => v c * ξ d) =
        tensorPairing gInv k (fun c d => ξ c * v d) := by
    simp only [tensorPairing_outerProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hkSymm a b]
    ring
  calc
    _ = tensorPairing gInv k (fun c d => ξ c * v d) +
        tensorPairing gInv k (fun c d => v c * ξ d) := by
      simp only [tensorPairing, pureGauge, mul_add, Finset.sum_add_distrib]
    _ = _ := by
      rw [transposePairing, outer_contraction, two_mul]

theorem metricTrace_pureGauge (gInv : Tensor2) (ξ v : Covector)
    (hgSymm : IsSymmetricTensor gInv) :
    metricTrace gInv (pureGauge ξ v) =
      2 * ∑ a, ξ a * raiseCovector gInv v a := by
  have mixing :
      (∑ a, ∑ b, gInv a b * (ξ a * v b)) =
        ∑ a, ξ a * raiseCovector gInv v a := by
    simp only [raiseCovector, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have swapping :
      (∑ a, ∑ b, gInv a b * (v a * ξ b)) =
        ∑ a, ∑ b, gInv a b * (ξ a * v b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hgSymm a b]
    ring
  simp only [metricTrace, pureGauge, mul_add, Finset.sum_add_distrib]
  rw [swapping, mixing, two_mul]

theorem physicalPairing_pureGauge_eq_zero_of_null_kernel
    (gInv : Tensor2) (ξ : Covector) (k : Tensor2) (v : Covector)
    (hgSymm : IsSymmetricTensor gInv) (hkSymm : IsSymmetricTensor k)
    (hξ : ξ ≠ 0) (hs : symbolNorm gInv ξ = 0)
    (hk : ∀ a b, ricciSymbol gInv ξ k a b = 0) :
    physicalPairing gInv k (pureGauge ξ v) = 0 := by
  have contraction := (null_kernel_iff_contracted gInv ξ k hξ hs).mp hk
  let paired := ∑ b, ξ b * raiseCovector gInv v b
  have contractedPair :
      (∑ b, contracted gInv ξ k b * raiseCovector gInv v b) =
        metricTrace gInv k / 2 * paired := by
    dsimp only [paired]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [contraction b]
    ring
  unfold physicalPairing
  rw [tensorPairing_pureGauge gInv k ξ v hkSymm, metricTrace_pureGauge gInv ξ v hgSymm,
    contractedPair]
  change 2 * (metricTrace gInv k / 2 * paired) - metricTrace gInv k * (2 * paired) / 2 = 0
  ring

end AnalysisFormalization.RicciSymbol
