module

public import AnalysisFormalization.Algebra.NullQuadratic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

namespace AnalysisFormalization.RicciSymbol

open scoped BigOperators

/-- The ordered connection product of two amplitudes. -/
def connectionCrossSymbol (gInv : Tensor2) (ξ : Covector) (k l : Tensor2)
    (b c : Index) : ℝ :=
  ∑ a, ∑ e,
    (connectionSymbol gInv ξ k a c e * connectionSymbol gInv ξ l e b a -
      connectionSymbol gInv ξ k a a e * connectionSymbol gInv ξ l e b c)

/-- The average of the two orders of the connection product. -/
def mixedQuadraticSymbol (gInv : Tensor2) (ξ : Covector) (k l : Tensor2)
    (b c : Index) : ℝ :=
  (connectionCrossSymbol gInv ξ k l b c + connectionCrossSymbol gInv ξ l k b c) / 2

theorem metricTrace_add (gInv k l : Tensor2) :
    metricTrace gInv (k + l) = metricTrace gInv k + metricTrace gInv l := by
  simp only [metricTrace, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem metricTrace_smul (gInv : Tensor2) (r : ℝ) (k : Tensor2) :
    metricTrace gInv (r • k) = r * metricTrace gInv k := by
  simp only [metricTrace, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    mul_left_comm (gInv a b) r (k a b)

theorem contracted_add (gInv : Tensor2) (ξ : Covector) (k l : Tensor2) (b : Index) :
    contracted gInv ξ (k + l) b = contracted gInv ξ k b + contracted gInv ξ l b := by
  simp only [contracted, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem contracted_smul (gInv : Tensor2) (ξ : Covector) (r : ℝ)
    (k : Tensor2) (b : Index) :
    contracted gInv ξ (r • k) b = r * contracted gInv ξ k b := by
  simp only [contracted, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_left_comm (raiseCovector gInv ξ a) r (k a b)

private theorem raise_add (gInv k l : Tensor2) (i j : Index) :
    raiseSecond gInv (k + l) i j = raiseSecond gInv k i j + raiseSecond gInv l i j := by
  simp only [raiseSecond, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem raise_smul (gInv : Tensor2) (r : ℝ) (k : Tensor2) (i j : Index) :
    raiseSecond gInv (r • k) i j = r * raiseSecond gInv k i j := by
  simp only [raiseSecond, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => mul_left_comm (gInv j d) r (k i d)

theorem connectionSymbol_add (gInv : Tensor2) (ξ : Covector) (k l : Tensor2)
    (a b c : Index) :
    connectionSymbol gInv ξ (k + l) a b c =
      connectionSymbol gInv ξ k a b c + connectionSymbol gInv ξ l a b c := by
  simp only [connectionSymbol, raise_add, Pi.add_apply]
  ring

theorem connectionSymbol_smul (gInv : Tensor2) (ξ : Covector) (r : ℝ) (k : Tensor2)
    (a b c : Index) :
    connectionSymbol gInv ξ (r • k) a b c = r * connectionSymbol gInv ξ k a b c := by
  simp only [connectionSymbol, raise_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem connectionCrossSymbol_add_left (gInv : Tensor2) (ξ : Covector)
    (k l m : Tensor2) (b c : Index) :
    connectionCrossSymbol gInv ξ (k + l) m b c =
      connectionCrossSymbol gInv ξ k m b c + connectionCrossSymbol gInv ξ l m b c := by
  simp only [connectionCrossSymbol, connectionSymbol_add, add_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
  abel

theorem connectionCrossSymbol_add_right (gInv : Tensor2) (ξ : Covector)
    (k l m : Tensor2) (b c : Index) :
    connectionCrossSymbol gInv ξ k (l + m) b c =
      connectionCrossSymbol gInv ξ k l b c + connectionCrossSymbol gInv ξ k m b c := by
  simp only [connectionCrossSymbol, connectionSymbol_add, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
  abel

theorem connectionCrossSymbol_smul_left (gInv : Tensor2) (ξ : Covector)
    (r : ℝ) (k l : Tensor2) (b c : Index) :
    connectionCrossSymbol gInv ξ (r • k) l b c =
      r * connectionCrossSymbol gInv ξ k l b c := by
  simp only [connectionCrossSymbol, connectionSymbol_smul, Finset.mul_sum, mul_sub, mul_assoc]

theorem connectionCrossSymbol_smul_right (gInv : Tensor2) (ξ : Covector)
    (r : ℝ) (k l : Tensor2) (b c : Index) :
    connectionCrossSymbol gInv ξ k (r • l) b c =
      r * connectionCrossSymbol gInv ξ k l b c := by
  simp only [connectionCrossSymbol, connectionSymbol_smul, Finset.mul_sum, mul_sub,
    mul_left_comm _ r]

theorem mixedQuadraticSymbol_comm (gInv : Tensor2) (ξ : Covector)
    (k l : Tensor2) (b c : Index) :
    mixedQuadraticSymbol gInv ξ k l b c = mixedQuadraticSymbol gInv ξ l k b c := by
  unfold mixedQuadraticSymbol
  rw [add_comm]

theorem mixedQuadraticSymbol_add_left (gInv : Tensor2) (ξ : Covector)
    (k l m : Tensor2) (b c : Index) :
    mixedQuadraticSymbol gInv ξ (k + l) m b c =
      mixedQuadraticSymbol gInv ξ k m b c + mixedQuadraticSymbol gInv ξ l m b c := by
  simp only [mixedQuadraticSymbol, connectionCrossSymbol_add_left,
    connectionCrossSymbol_add_right, add_div]
  abel

theorem mixedQuadraticSymbol_add_right (gInv : Tensor2) (ξ : Covector)
    (k l m : Tensor2) (b c : Index) :
    mixedQuadraticSymbol gInv ξ k (l + m) b c =
      mixedQuadraticSymbol gInv ξ k l b c + mixedQuadraticSymbol gInv ξ k m b c := by
  rw [mixedQuadraticSymbol_comm gInv ξ k (l + m), mixedQuadraticSymbol_add_left,
    mixedQuadraticSymbol_comm gInv ξ l k, mixedQuadraticSymbol_comm gInv ξ m k]

theorem mixedQuadraticSymbol_smul_left (gInv : Tensor2) (ξ : Covector)
    (r : ℝ) (k l : Tensor2) (b c : Index) :
    mixedQuadraticSymbol gInv ξ (r • k) l b c =
      r * mixedQuadraticSymbol gInv ξ k l b c := by
  simp only [mixedQuadraticSymbol, connectionCrossSymbol_smul_left,
    connectionCrossSymbol_smul_right, ← mul_add, mul_div_assoc]

theorem mixedQuadraticSymbol_smul_right (gInv : Tensor2) (ξ : Covector)
    (r : ℝ) (k l : Tensor2) (b c : Index) :
    mixedQuadraticSymbol gInv ξ k (r • l) b c =
      r * mixedQuadraticSymbol gInv ξ k l b c := by
  rw [mixedQuadraticSymbol_comm gInv ξ k (r • l), mixedQuadraticSymbol_smul_left,
    mixedQuadraticSymbol_comm gInv ξ l k]

theorem mixedQuadraticSymbol_diag (gInv : Tensor2) (ξ : Covector)
    (k : Tensor2) (b c : Index) :
    mixedQuadraticSymbol gInv ξ k k b c = quadraticSymbol gInv ξ k b c := by
  change (quadraticSymbol gInv ξ k b c + quadraticSymbol gInv ξ k b c) / 2 = _
  exact add_self_div_two _

theorem mixedQuadraticSymbol_polarization (gInv : Tensor2) (ξ : Covector)
    (k l : Tensor2) (b c : Index) :
    mixedQuadraticSymbol gInv ξ k l b c =
      (quadraticSymbol gInv ξ (k + l) b c - quadraticSymbol gInv ξ k b c -
        quadraticSymbol gInv ξ l b c) / 2 := by
  simp only [← mixedQuadraticSymbol_diag, mixedQuadraticSymbol_add_left,
    mixedQuadraticSymbol_add_right, mixedQuadraticSymbol_comm gInv ξ l k b c]
  ring

theorem ricciSymbol_add (gInv : Tensor2) (ξ : Covector) (k l : Tensor2)
    (a b : Index) :
    ricciSymbol gInv ξ (k + l) a b =
      ricciSymbol gInv ξ k a b + ricciSymbol gInv ξ l a b := by
  simp only [ricciSymbol, Pi.add_apply, metricTrace_add, contracted_add]
  ring

theorem ricciSymbol_smul (gInv : Tensor2) (ξ : Covector) (r : ℝ) (k : Tensor2)
    (a b : Index) :
    ricciSymbol gInv ξ (r • k) a b = r * ricciSymbol gInv ξ k a b := by
  simp only [ricciSymbol, Pi.smul_apply, smul_eq_mul, metricTrace_smul, contracted_smul]
  ring

private theorem kernel_add (gInv : Tensor2) (ξ : Covector) (k l : Tensor2)
    (hk : ∀ a b, ricciSymbol gInv ξ k a b = 0) (hl : ∀ a b, ricciSymbol gInv ξ l a b = 0) :
    ∀ a b, ricciSymbol gInv ξ (k + l) a b = 0 := by
  intro a b
  simp only [ricciSymbol_add, hk, hl, add_zero]

theorem mixedQuadraticSymbol_eq_zero_of_noncharacteristic_kernel
    (gInv : Tensor2) (ξ : Covector) (k l : Tensor2)
    (hs : symbolNorm gInv ξ ≠ 0)
    (hk : ∀ a b, ricciSymbol gInv ξ k a b = 0)
    (hl : ∀ a b, ricciSymbol gInv ξ l a b = 0) (b c : Index) :
    mixedQuadraticSymbol gInv ξ k l b c = 0 := by
  rw [mixedQuadraticSymbol_polarization,
    quadraticSymbol_eq_zero_of_noncharacteristic_kernel gInv ξ (k + l) hs
      (kernel_add gInv ξ k l hk hl),
    quadraticSymbol_eq_zero_of_noncharacteristic_kernel gInv ξ k hs hk,
    quadraticSymbol_eq_zero_of_noncharacteristic_kernel gInv ξ l hs hl]
  simp

theorem tensorPairing_comm (gInv k l : Tensor2) (hg : IsSymmetricTensor gInv) :
    tensorPairing gInv k l = tensorPairing gInv l k := by
  let summand (u v : Tensor2) (p q : Index × Index) : ℝ :=
    gInv p.1 q.1 * gInv p.2 q.2 * u p.1 p.2 * v q.1 q.2
  have paired (u v : Tensor2) :
      tensorPairing gInv u v = ∑ p, ∑ q, summand u v p q := by
    simp only [Fintype.sum_prod_type, summand, tensorPairing]
  rw [paired k l, paired l k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  dsimp only [summand]
  rw [hg p.1 q.1, hg p.2 q.2]
  ring

theorem physicalPairing_comm (gInv k l : Tensor2) (hg : IsSymmetricTensor gInv) :
    physicalPairing gInv k l = physicalPairing gInv l k := by
  rw [physicalPairing, physicalPairing, tensorPairing_comm gInv k l hg,
    mul_comm (metricTrace gInv k)]

theorem physicalPairing_add_left (gInv k l m : Tensor2) :
    physicalPairing gInv (k + l) m =
      physicalPairing gInv k m + physicalPairing gInv l m := by
  simp only [physicalPairing, tensorPairing, metricTrace_add, Pi.add_apply,
    mul_add, add_mul, Finset.sum_add_distrib, add_div]
  abel

theorem physicalPairing_add_right (gInv k l m : Tensor2) :
    physicalPairing gInv k (l + m) =
      physicalPairing gInv k l + physicalPairing gInv k m := by
  simp only [physicalPairing, tensorPairing, metricTrace_add, Pi.add_apply,
    mul_add, Finset.sum_add_distrib, add_div]
  abel

theorem physicalPairing_smul_left (gInv : Tensor2) (r : ℝ) (k l : Tensor2) :
    physicalPairing gInv (r • k) l = r * physicalPairing gInv k l := by
  simp only [physicalPairing, tensorPairing, metricTrace_smul, Pi.smul_apply, smul_eq_mul,
    mul_sub, Finset.mul_sum, mul_div_assoc, mul_assoc, mul_left_comm _ r]

theorem physicalPairing_smul_right (gInv : Tensor2) (r : ℝ) (k l : Tensor2) :
    physicalPairing gInv k (r • l) = r * physicalPairing gInv k l := by
  simp only [physicalPairing, tensorPairing, metricTrace_smul, Pi.smul_apply, smul_eq_mul,
    mul_sub, Finset.mul_sum, mul_div_assoc, mul_left_comm _ r]

theorem mixedQuadraticSymbol_eq_physicalPairing_of_null_kernel
    (gInv : Tensor2) (ξ : Covector) (k l : Tensor2)
    (hg : IsSymmetricTensor gInv) (hkSymm : IsSymmetricTensor k)
    (hlSymm : IsSymmetricTensor l) (hξ : ξ ≠ 0) (hs : symbolNorm gInv ξ = 0)
    (hk : ∀ a b, ricciSymbol gInv ξ k a b = 0)
    (hl : ∀ a b, ricciSymbol gInv ξ l a b = 0) (b c : Index) :
    mixedQuadraticSymbol gInv ξ k l b c =
      ξ b * ξ c * physicalPairing gInv k l / 4 := by
  have sum_symmetric : IsSymmetricTensor (k + l) := fun a b =>
    congrArg₂ (· + ·) (hkSymm a b) (hlSymm a b)
  have diagonal (u : Tensor2) (hu : IsSymmetricTensor u) (kernel : ∀ i j, ricciSymbol gInv ξ u i j = 0) :=
    quadraticSymbol_eq_physicalPairing_of_null_kernel gInv ξ u hg hu hξ hs kernel b c
  rw [mixedQuadraticSymbol_polarization, diagonal (k + l) sum_symmetric (kernel_add gInv ξ k l hk hl),
    diagonal k hkSymm hk, diagonal l hlSymm hl, physicalPairing_add_left]
  simp only [physicalPairing_add_right, physicalPairing_comm gInv l k hg]
  ring

end AnalysisFormalization.RicciSymbol
