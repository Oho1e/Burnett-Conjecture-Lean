module

public import AnalysisFormalization.Analysis.DyadicSquare.SquareEnergy

@[expose] public section

/-! # Second and fourth moments of finite sums with signs -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.DyadicSquare hiding Space
open Finset MeasureTheory

/-- Average over sign words by splitting off the first sign. -/
def signAverage : (n : ℕ) → ((Fin n → Bool) → ℝ) → ℝ
  | 0, F => F Fin.elim0
  | n+1, F => (signAverage n (fun s => F (Fin.cons false s)) +
      signAverage n (fun s => F (Fin.cons true s)))/2

theorem signAverage_mono {n : ℕ} {F G : (Fin n → Bool) → ℝ} (h : ∀ s, F s ≤ G s) :
    signAverage n F ≤ signAverage n G := by
  induction n with
  | zero => exact h Fin.elim0
  | succ n ih =>
    rw [signAverage, signAverage]
    have left := ih (fun s => h (Fin.cons false s))
    have right := ih (fun s => h (Fin.cons true s))
    exact div_le_div_of_nonneg_right (add_le_add left right) (by norm_num)

theorem signAverage_const (n : ℕ) (c : ℝ) : signAverage n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [signAverage, ih]
    ring

theorem signAverage_add (n : ℕ) (F G : (Fin n → Bool) → ℝ) :
    signAverage n (fun s => F s+G s) = signAverage n F + signAverage n G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [signAverage, ih]
    ring

theorem signAverage_mul (n : ℕ) (c : ℝ) (F : (Fin n → Bool) → ℝ) :
    signAverage n (fun s => c*F s) = c*signAverage n F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [signAverage, ih]
    ring

def signValue (b : Bool) : ℂ := if b then 1 else -1

def signedVector {n : ℕ} (v : Fin n → ℂ) (s : Fin n → Bool) : ℂ := ∑ j, signValue (s j)*v j

def vectorEnergy {n : ℕ} (v : Fin n → ℂ) : ℝ := ∑ j, ‖v j‖^2

private theorem signedVector_cons {n : ℕ} (v : Fin (n+1) → ℂ) (b : Bool) (s : Fin n → Bool) :
    signedVector v (Fin.cons b s) = signValue b * v 0 + signedVector (fun j => v j.succ) s := by
  simp [signedVector, Fin.sum_univ_succ]

private theorem signAverage_pair {n : ℕ} (v : Fin (n+1) → ℂ) (F : ℂ → ℝ) :
    signAverage (n+1) (fun s => F (signedVector v s)) =
      signAverage n (fun s =>
        (F (-v 0 + signedVector (fun j => v j.succ) s) +
         F (v 0 + signedVector (fun j => v j.succ) s))/2) := by
  simp only [signAverage, signedVector_cons, signValue, Bool.false_eq_true, ↓reduceIte,
    neg_one_mul, one_mul, div_eq_inv_mul, signAverage_mul, signAverage_add]

private theorem paired_second_moment (z w : ℂ) : (‖-z+w‖^2+‖z+w‖^2)/2 = ‖z‖^2+‖w‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im]
  ring

private theorem paired_fourth_moment (z w : ℂ) : (‖-z+w‖^4+‖z+w‖^4)/2 ≤
    ‖z‖^4 + 6*‖z‖^2*‖w‖^2 + ‖w‖^4 := by
  simp only [show ∀ x : ℝ, x^4 = (x^2)^2 from fun x => by ring, Complex.sq_norm,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]
  nlinarith only [sq_nonneg (z.re*w.im-z.im*w.re)]

theorem sign_moments {n : ℕ} (v : Fin n → ℂ) :
    signAverage n (fun s => ‖signedVector v s‖^2) = vectorEnergy v ∧
    signAverage n (fun s => ‖signedVector v s‖^4) ≤ 3*(vectorEnergy v)^2 := by
  induction n with
  | zero => simp [signAverage, signedVector, vectorEnergy]
  | succ n ih =>
    let tail (j : Fin n) := v j.succ
    let z := v 0
    let w := signedVector tail
    have energy : vectorEnergy v = ‖z‖^2 + vectorEnergy tail := Fin.sum_univ_succ _
    obtain ⟨second, fourth⟩ := ih tail
    constructor
    · rw [signAverage_pair v (fun x : ℂ => ‖x‖^2), energy]
      change signAverage n (fun s => (‖-z + w s‖^2 + ‖z + w s‖^2)/2) = _
      simp only [paired_second_moment, signAverage_add, signAverage_const, w, second]
    · rw [signAverage_pair v (fun x : ℂ => ‖x‖^4), energy]
      change signAverage n (fun s => (‖-z + w s‖^4 + ‖z + w s‖^4)/2) ≤ _
      calc
        _ ≤ signAverage n (fun s => ‖z‖^4 + 6*‖z‖^2*‖w s‖^2 + ‖w s‖^4) :=
          signAverage_mono (fun s => paired_fourth_moment z (w s))
        _ = ‖z‖^4 + 6*‖z‖^2*vectorEnergy tail + signAverage n (fun s => ‖w s‖^4) := by
          simp only [signAverage_add, signAverage_const, signAverage_mul, w, second]
        _ ≤ 3*(‖z‖^2 + vectorEnergy tail)^2 := by
          change signAverage n (fun s => ‖w s‖^4) ≤ 3*(vectorEnergy tail)^2 at fourth
          nlinarith [fourth, sq_nonneg (‖z‖^2)]

end AnalysisFormalization.Analysis.SignedFourierWindow
