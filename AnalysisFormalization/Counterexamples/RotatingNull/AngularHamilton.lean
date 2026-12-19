module

public import AnalysisFormalization.Algebra.MinkowskiNull
public import AnalysisFormalization.Analysis.Cubic.Explicit

@[expose] public section

/-! # A homogeneous angular test for the flat null Hamiltonian -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.RotatingNullMoments

open AnalysisFormalization.RicciSymbol
open CubicExplicit (D basis)
open scoped BigOperators ContDiff

def euclideanSquare (ξ : Covector) : ℝ := ∑ i, (ξ i)^2

def oddAngular (ξ : Covector) : ℝ := -2 * ξ 0 * ξ 1 * ξ 2 / euclideanSquare ξ

theorem euclideanSquare_nonneg (ξ : Covector) : 0 ≤ euclideanSquare ξ :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (ξ i))

theorem euclideanSquare_pos (ξ : Covector) (hξ : ξ ≠ 0) : 0 < euclideanSquare ξ := by
  by_contra! notPositive
  have zeroSquare : euclideanSquare ξ = 0 := le_antisymm notPositive (euclideanSquare_nonneg ξ)
  have vanish := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (ξ i))).mp zeroSquare
  apply hξ
  funext i
  exact sq_eq_zero_iff.mp (vanish i (Finset.mem_univ i))

theorem euclideanSquare_smul (r : ℝ) (ξ : Covector) :
    euclideanSquare (r • ξ) = r^2 * euclideanSquare ξ := by
  simp only [euclideanSquare, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem euclideanSquare_neg (ξ : Covector) : euclideanSquare (-ξ) = euclideanSquare ξ := by
  simp [euclideanSquare]

theorem oddAngular_neg (ξ : Covector) : oddAngular (-ξ) = -oddAngular ξ := by
  unfold oddAngular
  rw [euclideanSquare_neg]
  simp only [Pi.neg_apply]
  ring

theorem oddAngular_homogeneous (r : ℝ) (ξ : Covector) :
    oddAngular (r • ξ) = r * oddAngular ξ := by
  by_cases zero : ξ = 0
  · simp [zero, oddAngular, euclideanSquare]
  by_cases rZero : r = 0
  · simp [rZero, oddAngular, euclideanSquare]
  have squareNonzero := (euclideanSquare_pos ξ zero).ne'
  unfold oddAngular
  rw [euclideanSquare_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [rZero, squareNonzero]

theorem oddAngular_smooth : ContDiffOn ℝ ∞ oddAngular {ξ : Covector | ξ ≠ 0} := by
  have coordinate (i : Index) : ContDiff ℝ ∞ (fun ξ : Covector => ξ i) :=
    contDiff_apply ℝ (fun _ : Index => ℝ) i
  have numerator : ContDiff ℝ ∞ (fun ξ : Covector => -2 * ξ 0 * ξ 1 * ξ 2) :=
    ((contDiff_const.mul (coordinate 0)).mul (coordinate 1)).mul (coordinate 2)
  have denominator : ContDiff ℝ ∞ euclideanSquare :=
    ContDiff.sum (fun i _ => (coordinate i).pow 2)
  exact numerator.contDiffOn.div denominator.contDiffOn (fun ξ hξ => (euclideanSquare_pos ξ hξ).ne')

theorem euclideanSquare_on_null (ξ : Covector)
    (hn : symbolNorm NullScreen.minkowskiInverse ξ = 0) :
    euclideanSquare ξ = 2 * (ξ 0)^2 := by
  rw [MinkowskiNull.symbolNorm_eq_coordinates] at hn
  simp [euclideanSquare, Fin.sum_univ_succ, Fin.isValue]
  linarith only [hn]

theorem oddAngular_on_nonzero_null (ξ : Covector) (hξ : ξ ≠ 0)
    (hn : symbolNorm NullScreen.minkowskiInverse ξ = 0) :
    oddAngular ξ = ξ 1 * ξ 2 / (-ξ 0) := by
  have timeNonzero := MinkowskiNull.temporal_component_ne_zero ξ hξ hn
  unfold oddAngular
  rw [euclideanSquare_on_null ξ hn]
  field_simp [timeNonzero]

theorem null_component_abs_le_time (ξ : Covector)
    (hn : symbolNorm NullScreen.minkowskiInverse ξ = 0) (i : Index) :
    |ξ i| ≤ |ξ 0| := by
  apply sq_le_sq.mp
  rw [MinkowskiNull.symbolNorm_eq_coordinates] at hn
  fin_cases i
  · exact le_rfl
  · change (ξ 1)^2 ≤ (ξ 0)^2
    nlinarith only [hn, sq_nonneg (ξ 2), sq_nonneg (ξ 3)]
  · change (ξ 2)^2 ≤ (ξ 0)^2
    nlinarith only [hn, sq_nonneg (ξ 1), sq_nonneg (ξ 3)]
  · change (ξ 3)^2 ≤ (ξ 0)^2
    nlinarith only [hn, sq_nonneg (ξ 1), sq_nonneg (ξ 2)]

theorem time_mul_oddAngular_on_null (ξ : Covector) (hξ : ξ ≠ 0)
    (hn : symbolNorm NullScreen.minkowskiInverse ξ = 0) :
    (-ξ 0) * oddAngular ξ = ξ 1 * ξ 2 := by
  rw [oddAngular_on_nonzero_null ξ hξ hn]
  field_simp [MinkowskiNull.temporal_component_ne_zero ξ hξ hn]

theorem component_mul_oddAngular_abs_le (ξ : Covector) (hξ : ξ ≠ 0)
    (hn : symbolNorm NullScreen.minkowskiInverse ξ = 0) (i : Index) :
    |ξ i * oddAngular ξ| ≤ (ξ 0)^2 := by
  rw [oddAngular_on_nonzero_null ξ hξ hn]
  simp only [abs_mul, abs_div, abs_neg]
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (abs_pos.mpr (MinkowskiNull.temporal_component_ne_zero ξ hξ hn))).mpr
  have timeBound := null_component_abs_le_time ξ hn
  calc
    _ ≤ |ξ 0| * (|ξ 0| * |ξ 0|) := mul_le_mul (timeBound i)
      (mul_le_mul (timeBound 1) (timeBound 2) (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    _ = (ξ 0)^2 * |ξ 0| := by rw [← sq_abs (ξ 0)]; ring

def flatHamilton (a : CubicExplicit.Space → Covector → ℝ)
    (x : CubicExplicit.Space) (ξ : Covector) : ℝ :=
  ∑ i, raiseCovector NullScreen.minkowskiInverse ξ i * fderiv ℝ (fun y => a y ξ) x (basis i)

def separatedTest (φ : CubicExplicit.Space → ℝ) (x : CubicExplicit.Space) (ξ : Covector) : ℝ :=
  φ x * oddAngular ξ

theorem separatedTest_homogeneous (φ : CubicExplicit.Space → ℝ)
    (x : CubicExplicit.Space) (r : ℝ) (ξ : Covector) :
    separatedTest φ x (r • ξ) = r * separatedTest φ x ξ := by
  unfold separatedTest
  rw [oddAngular_homogeneous]
  ring

theorem separatedTest_smooth (φ : CubicExplicit.Space → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiffOn ℝ ∞ (fun p : CubicExplicit.Space × Covector => separatedTest φ p.1 p.2)
      {p | p.2 ≠ 0} :=
  (hφ.comp contDiff_fst).contDiffOn.mul (oddAngular_smooth.comp contDiffOn_snd (fun _ hx => hx))

theorem separatedTest_zero_outside_base_support (φ : CubicExplicit.Space → ℝ)
    (x : CubicExplicit.Space) (hx : x ∉ tsupport φ) (ξ : Covector) :
    separatedTest φ x ξ = 0 := by
  rw [separatedTest, image_eq_zero_of_notMem_tsupport hx, zero_mul]

theorem flatHamilton_separated (φ : CubicExplicit.Space → ℝ)
    (hf : Differentiable ℝ φ) (x : CubicExplicit.Space) (ξ : Covector) :
    flatHamilton (separatedTest φ) x ξ = oddAngular ξ *
      ∑ i, raiseCovector NullScreen.minkowskiInverse ξ i * D i φ x := by
  unfold flatHamilton separatedTest D
  rw [fderiv_mul_const (hf x)]
  simp only [smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem flatHamilton_separated_coordinates (φ : CubicExplicit.Space → ℝ)
    (hf : Differentiable ℝ φ) (x : CubicExplicit.Space) (ξ : Covector) :
    flatHamilton (separatedTest φ) x ξ = oddAngular ξ *
      (-ξ 0 * D 0 φ x + ξ 1 * D 1 φ x + ξ 2 * D 2 φ x + ξ 3 * D 3 φ x) := by
  rw [flatHamilton_separated φ hf]
  congr 1
  simp [raiseCovector, NullScreen.minkowskiInverse, Fin.sum_univ_succ]
  ring

theorem flatHamilton_separated_null (φ : CubicExplicit.Space → ℝ)
    (hf : Differentiable ℝ φ) (x : CubicExplicit.Space) (ξ : Covector)
    (hξ : ξ ≠ 0) (hn : symbolNorm NullScreen.minkowskiInverse ξ = 0) :
    flatHamilton (separatedTest φ) x ξ = ξ 1 * ξ 2 * D 0 φ x +
      ∑ j : Fin 3, ξ j.succ * oddAngular ξ * D j.succ φ x := by
  rw [flatHamilton_separated_coordinates φ hf]
  simp [Fin.sum_univ_succ]
  have time := time_mul_oddAngular_on_null ξ hξ hn
  nlinarith only [congrArg (fun z : ℝ => z * D 0 φ x) time]

theorem flatHamilton_spatial_error_bound (φ : CubicExplicit.Space → ℝ)
    (hf : Differentiable ℝ φ) (x : CubicExplicit.Space) (ξ : Covector)
    (hξ : ξ ≠ 0) (hn : symbolNorm NullScreen.minkowskiInverse ξ = 0) :
    |flatHamilton (separatedTest φ) x ξ - ξ 1 * ξ 2 * D 0 φ x| ≤
      (ξ 0)^2 * ∑ j : Fin 3, |D j.succ φ x| := by
  rw [flatHamilton_separated_null φ hf x ξ hξ hn]
  simp only [add_sub_cancel_left, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (component_mul_oddAngular_abs_le ξ hξ hn j.succ) (abs_nonneg _)

theorem flatHamilton_separated_antipodal (φ : CubicExplicit.Space → ℝ)
    (hf : Differentiable ℝ φ) (x : CubicExplicit.Space) (ξ : Covector) :
    flatHamilton (separatedTest φ) x (-ξ) = flatHamilton (separatedTest φ) x ξ := by
  rw [flatHamilton_separated_coordinates φ hf, flatHamilton_separated_coordinates φ hf, oddAngular_neg]
  simp only [Pi.neg_apply]
  ring

end AnalysisFormalization.RotatingNullMoments
