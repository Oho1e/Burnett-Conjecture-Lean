module

public import AnalysisFormalization.Algebra.QuadraticDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

noncomputable section

namespace AnalysisFormalization.RicciSymbol

open scoped BigOperators

private theorem frequency_contraction (gInv : Tensor2) (ξ : Covector) (k : Tensor2)
    (hg : IsSymmetricTensor gInv) (hk : IsSymmetricTensor k) (b : Index) :
    (∑ a, ξ a * raiseSecond gInv k b a) = contracted gInv ξ k b := by
  simp only [raiseSecond, contracted, raiseCovector, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
  rw [hg a d, hk b d]
  ring

private theorem frequency_norm (gInv : Tensor2) (ξ : Covector) :
    (∑ a, ξ a * raiseCovector gInv ξ a) = symbolNorm gInv ξ := by
  simp only [raiseCovector, symbolNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  ring

private theorem row_contraction (gInv : Tensor2) (ξ : Covector) (k : Tensor2)
    (hk : IsSymmetricTensor k) (b : Index) :
    (∑ a, raiseCovector gInv ξ a * k b a) = contracted gInv ξ k b := by
  unfold contracted
  exact Finset.sum_congr rfl fun a _ => congrArg (_ * ·) (hk b a)

private theorem square_row (gInv k : Tensor2) (hk : IsSymmetricTensor k) (b c : Index) :
    (∑ e, raiseSecond gInv k b e * k c e) = tensorSquare gInv k b c := by
  unfold tensorSquare
  exact Finset.sum_congr rfl fun e _ => congrArg (_ * ·) (hk c e)

private theorem square_other_row (gInv k : Tensor2)
    (hg : IsSymmetricTensor gInv) (hk : IsSymmetricTensor k) (b c : Index) :
    (∑ a, raiseSecond gInv k c a * k b a) = tensorSquare gInv k b c := by
  rw [← square_row gInv k hk]
  simp only [raiseSecond, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
  rw [hg a d]
  ring

private theorem raised_pairing (gInv k : Tensor2)
    (hg : IsSymmetricTensor gInv) (hk : IsSymmetricTensor k) :
    (∑ a, ∑ e, raiseSecond gInv k e a * raiseSecond gInv k a e) =
      tensorPairing gInv k k := by
  simp only [raiseSecond, tensorPairing, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ a, ∑ e, ∑ d, ∑ f, (gInv a d * k e d) * (gInv e f * k a f) := by
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ e, ∑ d, ∑ f, ∑ a, (gInv a d * k e d) * (gInv e f * k a f) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun a _ => ?_
      rw [hg a d, hk a f]
      ring

/-- The non-trace terms in the trace of the connection symbol cancel. -/
theorem connectionSymbol_trace (gInv : Tensor2) (ξ : Covector) (k : Tensor2)
    (hg : IsSymmetricTensor gInv) (hk : IsSymmetricTensor k) (e : Index) :
    (∑ a, connectionSymbol gInv ξ k a a e) =
      ξ e * metricTrace gInv k / 2 := by
  calc
    _ = ((∑ a, ξ a * raiseSecond gInv k e a) + ξ e * metricTrace gInv k -
        contracted gInv ξ k e) / 2 := by
      unfold connectionSymbol
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    _ = _ := by rw [frequency_contraction gInv ξ k hg hk]; ring

private theorem raised_column_contraction (gInv : Tensor2) (ξ : Covector) (k : Tensor2)
    (a : Index) :
    (∑ e, raiseSecond gInv k e a * raiseCovector gInv ξ e) =
      ∑ d, gInv a d * contracted gInv ξ k d := by
  simp only [raiseSecond, contracted, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  ring

/-- Contraction through a raised tensor can be evaluated on either side of the pairing. -/
private theorem mixed_balance (gInv : Tensor2) (ξ : Covector) (k : Tensor2)
    (hg : IsSymmetricTensor gInv) (hk : IsSymmetricTensor k) (b : Index) :
    (∑ a, ∑ e, ξ a * raiseSecond gInv k e a * raiseSecond gInv k b e) =
      ∑ a, ∑ e, raiseSecond gInv k e a * raiseCovector gInv ξ e * k b a := by
  calc
    _ = ∑ e, contracted gInv ξ k e * raiseSecond gInv k b e := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, frequency_contraction gInv ξ k hg hk]
    _ = ∑ e, ∑ a, gInv a e * contracted gInv ξ k e * k b a := by
      simp only [raiseSecond, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
      rw [hg a e]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, raised_column_contraction]

theorem four_connectionSymbol_first_product
    (gInv : Tensor2) (ξ : Covector) (k : Tensor2)
    (hg : IsSymmetricTensor gInv) (hk : IsSymmetricTensor k) (b c : Index) :
    4 * (∑ a, ∑ e, connectionSymbol gInv ξ k a c e *
      connectionSymbol gInv ξ k e b a) =
    ξ b * ξ c * tensorPairing gInv k k +
      2 * contracted gInv ξ k b * contracted gInv ξ k c -
      2 * symbolNorm gInv ξ * tensorSquare gInv k b c := by
  have mixed_transpose :
      (∑ a, ∑ e, ξ e * raiseSecond gInv k a e * raiseSecond gInv k c a) =
        ∑ a, ∑ e, raiseSecond gInv k a e * raiseCovector gInv ξ a * k c e := by
    rw [Finset.sum_comm]
    exact (mixed_balance gInv ξ k hg hk c).trans Finset.sum_comm
  calc
    _ = ξ b * ξ c * (∑ a, ∑ e, raiseSecond gInv k e a * raiseSecond gInv k a e) +
        ξ c * ((∑ a, ∑ e, ξ a * raiseSecond gInv k e a * raiseSecond gInv k b e) -
          ∑ a, ∑ e, raiseSecond gInv k e a * raiseCovector gInv ξ e * k b a) +
        ξ b * ((∑ a, ∑ e, ξ e * raiseSecond gInv k a e * raiseSecond gInv k c a) -
          ∑ a, ∑ e, raiseSecond gInv k a e * raiseCovector gInv ξ a * k c e) +
        (∑ e, ξ e * raiseSecond gInv k b e) * (∑ a, ξ a * raiseSecond gInv k c a) +
        (∑ e, raiseCovector gInv ξ e * k c e) * (∑ a, raiseCovector gInv ξ a * k b a) -
        (∑ e, ξ e * raiseCovector gInv ξ e) * (∑ a, raiseSecond gInv k c a * k b a) -
        (∑ e, raiseSecond gInv k b e * k c e) * (∑ a, ξ a * raiseCovector gInv ξ a) := by
      simp only [mul_sub, Finset.mul_sum, Finset.sum_mul]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
      unfold connectionSymbol
      ring
    _ = _ := by
      rw [mixed_balance gInv ξ k hg hk b, mixed_transpose, raised_pairing gInv k hg hk,
        frequency_contraction gInv ξ k hg hk b, frequency_contraction gInv ξ k hg hk c,
        row_contraction gInv ξ k hk c, row_contraction gInv ξ k hk b,
        frequency_norm, square_other_row gInv k hg hk, square_row gInv k hk]
      ring

private theorem weighted_connection (gInv : Tensor2) (ξ : Covector) (k : Tensor2)
    (hg : IsSymmetricTensor gInv) (hk : IsSymmetricTensor k) (b c : Index) :
    (∑ e, ξ e * connectionSymbol gInv ξ k e b c) =
      (ξ b * contracted gInv ξ k c + ξ c * contracted gInv ξ k b -
        symbolNorm gInv ξ * k b c) / 2 := by
  rw [← frequency_contraction gInv ξ k hg hk c, ← frequency_contraction gInv ξ k hg hk b,
    ← frequency_norm]
  simp only [connectionSymbol, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem four_connectionSymbol_second_product
    (gInv : Tensor2) (ξ : Covector) (k : Tensor2)
    (hg : IsSymmetricTensor gInv) (hk : IsSymmetricTensor k) (b c : Index) :
    4 * (∑ a, ∑ e, connectionSymbol gInv ξ k a a e *
      connectionSymbol gInv ξ k e b c) =
    metricTrace gInv k *
      (ξ b * contracted gInv ξ k c + ξ c * contracted gInv ξ k b -
        symbolNorm gInv ξ * k b c) := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, connectionSymbol_trace gInv ξ k hg hk]
  calc
    _ = 2 * metricTrace gInv k * (∑ e, ξ e * connectionSymbol gInv ξ k e b c) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    _ = _ := by rw [weighted_connection gInv ξ k hg hk]; ring

/-- The two connection products express the quadratic symbol in scalar contractions. -/
theorem four_quadraticSymbol_expansion
    (gInv : Tensor2) (ξ : Covector) (k : Tensor2)
    (hg : IsSymmetricTensor gInv) (hk : IsSymmetricTensor k) (b c : Index) :
    4 * quadraticSymbol gInv ξ k b c =
      ξ b * ξ c * tensorPairing gInv k k +
      2 * contracted gInv ξ k b * contracted gInv ξ k c -
      2 * symbolNorm gInv ξ * tensorSquare gInv k b c -
      metricTrace gInv k *
        (ξ b * contracted gInv ξ k c + ξ c * contracted gInv ξ k b -
          symbolNorm gInv ξ * k b c) := by
  simp only [quadraticSymbol, Finset.sum_sub_distrib, mul_sub]
  rw [four_connectionSymbol_first_product gInv ξ k hg hk,
    four_connectionSymbol_second_product gInv ξ k hg hk]
  ring

end AnalysisFormalization.RicciSymbol
