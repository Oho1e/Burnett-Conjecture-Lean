module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.MultilinearCoordinateBounds
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.WindowedHighFrequencyTail

@[expose] public section

/-! # Coordinate derivative bounds for the high-frequency diagonal tail

The spatial and frequency slots are evaluated on their own ordered lists of
unit axes. The numerical budget is supplied independently of the symbol.
-/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A03

open AnalysisFormalization.A02.FrequencySplit
open scoped NNReal

/-- One ordered spatial and frequency coordinate entry of a mixed derivative. -/
def HighFrequencyTailCoordinateBound (H : ℝ) (r : E → E → ℂ) (m n : ℕ)
    (c : Fin m → Fin 4) (d : Fin n → Fin 4) (M : ℝ≥0) : Prop :=
  ∀ x ξ : E, H < ‖ξ‖ →
    ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (r y) ξ) x
      (fun i => EuclideanSpace.single (c i) 1) (fun j => EuclideanSpace.single (d j) 1)‖ ≤
      (M : ℝ) / (1 + ‖ξ‖) ^ n

/-- Each order and each ordered coordinate entry may have its own constant. -/
def HighFrequencyTailCoordinateEstimates (H : ℝ) (r : E → E → ℂ) : Prop :=
  ∀ (m n : ℕ) (c : Fin m → Fin 4) (d : Fin n → Fin 4),
    ∃ C : ℝ≥0, HighFrequencyTailCoordinateBound H r m n c d C

/-- A numerical coordinate bound on all entries of total order at most `N`. -/
def FiniteHighFrequencyTailCoordinateBudget (H : ℝ) (r : E → E → ℂ) (N : ℕ) (M : ℝ≥0) : Prop :=
  ∀ m n : ℕ, m + n ≤ N → ∀ (c : Fin m → Fin 4) (d : Fin n → Fin 4),
    HighFrequencyTailCoordinateBound H r m n c d M

variable {H : ℝ} {r : E → E → ℂ} {m n N : ℕ} {M : ℝ≥0}

private theorem HighFrequencyTailCoordinateBound.mono {c : Fin m → Fin 4} {d : Fin n → Fin 4}
    {A B : ℝ≥0} (h : HighFrequencyTailCoordinateBound H r m n c d A) (hAB : A ≤ B) :
    HighFrequencyTailCoordinateBound H r m n c d B := fun x ξ hξ =>
  (h x ξ hξ).trans (div_le_div_of_nonneg_right (by exact_mod_cast hAB) (by positivity))

/-- Evaluation on unit axes pays factor one in the direction from a Fréchet
bound to a coordinate bound. -/
theorem HighFrequencyTailMixedBound.coordinate (h : HighFrequencyTailMixedBound H r m n M)
    (c : Fin m → Fin 4) (d : Fin n → Fin 4) : HighFrequencyTailCoordinateBound H r m n c d M := by
  intro x ξ hξ
  let T := iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (r y) ξ) x
  let v (i : Fin m) := EuclideanSpace.single (c i) (1 : ℝ)
  let w (i : Fin n) := EuclideanSpace.single (d i) (1 : ℝ)
  have hin : ‖T v w‖ ≤ ‖T v‖ := by simpa [w, EuclideanSpace.single, PiLp.norm_single] using (T v).le_opNorm w
  have hout : ‖T v‖ ≤ ‖T‖ := by simpa [v, EuclideanSpace.single, PiLp.norm_single] using T.le_opNorm v
  exact hin.trans (hout.trans (h x ξ hξ))

/-- Combining the four possible unit axes of each slot costs `4^(m+n)`. -/
theorem tail_mixed_bound_of_coordinates
    (h : ∀ (c : Fin m → Fin 4) (d : Fin n → Fin 4), HighFrequencyTailCoordinateBound H r m n c d M) :
    HighFrequencyTailMixedBound H r m n (4 ^ (m + n) * M) := by
  intro x ξ hξ
  apply (mixed_iteratedFDeriv_norm_le_of_axis_bounds r x ξ
    (fun c d => h c d x ξ hξ)).trans_eq
  push_cast
  ring

def HighFrequencyTailCoordinatesAux.maxCoordinateEntry {i j : ℕ} (C : (Fin i → Fin 4) → (Fin j → Fin 4) → ℝ≥0) : ℝ≥0 :=
  (Finset.univ : Finset ((Fin i → Fin 4) × (Fin j → Fin 4))).sup fun p => C p.1 p.2

open HighFrequencyTailCoordinatesAux

private theorem le_maxCoordinateEntry {i j : ℕ}
    (C : (Fin i → Fin 4) → (Fin j → Fin 4) → ℝ≥0) (c : Fin i → Fin 4) (d : Fin j → Fin 4) :
    C c d ≤ maxCoordinateEntry C :=
  Finset.le_sup (f := fun p => C p.1 p.2) (Finset.mem_univ (c, d))

/-- For each pair of orders take the finite maximum over both lists of axes. -/
theorem HighFrequencyTailCoordinateEstimates.toHighFrequencyTailEstimates (h : HighFrequencyTailCoordinateEstimates H r) :
    HighFrequencyTailEstimates H r := by
  intro m n
  choose C hC using h m n
  exact ⟨4 ^ (m+n) * maxCoordinateEntry C, tail_mixed_bound_of_coordinates
    (fun c d => (hC c d).mono (le_maxCoordinateEntry C c d))⟩

/-- The finite triangular coordinate budget converts before the window is
applied. Its factor depends only on the prescribed order. -/
theorem FiniteHighFrequencyTailCoordinateBudget.toFiniteHighFrequencyTailBudget
    (h : FiniteHighFrequencyTailCoordinateBudget H r N M) : FiniteHighFrequencyTailBudget H r N (4 ^ N * M) := by
  intro m n hmn x ξ hξ
  apply (tail_mixed_bound_of_coordinates (h m n hmn) x ξ hξ).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  push_cast
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hmn) M.coe_nonneg

/-- The maximum of supplied entry-wise numbers over exactly the finite
triangle of orders and its coordinate lists. -/
def highFrequencyTailCoordinateBudgetMax (N : ℕ)
    (C : ∀ i j : ℕ, (Fin i → Fin 4) → (Fin j → Fin 4) → ℝ≥0) : ℝ≥0 :=
  (Finset.range (N + 1)).sup fun i =>
    (Finset.range (N - i + 1)).sup fun j => maxCoordinateEntry (C i j)

/-- Entry-wise numerical budgets, possibly different for every multi-index,
give a common finite budget using only the numbers of total order at most `N`. -/
theorem finite_tail_coordinate_budget_of_entry_bounds
    (C : ∀ i j : ℕ, (Fin i → Fin 4) → (Fin j → Fin 4) → ℝ≥0)
    (h : ∀ i j : ℕ, i + j ≤ N → ∀ c d, HighFrequencyTailCoordinateBound H r i j c d (C i j c d)) :
    FiniteHighFrequencyTailCoordinateBudget H r N (highFrequencyTailCoordinateBudgetMax N C) := by
  intro i j hij c d
  apply (h i j hij c d).mono
  apply (le_maxCoordinateEntry (C i j) c d).trans
  have hj : j ∈ Finset.range (N - i + 1) := Finset.mem_range.mpr (by omega)
  have hi : i ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  exact (Finset.le_sup (f := fun t => maxCoordinateEntry (C i t)) hj).trans
    (Finset.le_sup (f := fun s => (Finset.range (N - s + 1)).sup
      (fun t => maxCoordinateEntry (C s t))) hi)

end AnalysisFormalization.A03
