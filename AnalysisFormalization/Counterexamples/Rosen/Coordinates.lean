import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Coordinate change and contracted source of the Rosen metric -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.RosenMultiscale

open Matrix Filter Set
open scoped BigOperators Topology ContDiff

abbrev CoordinateMetric := Matrix (Fin 4) (Fin 4) ℝ

def pulledMetricAt (b d v s t : ℝ) : CoordinateMetric :=
  !![-2 * d * v, -b, 0, 0;
     -b,          0, 0, 0;
     0,           0, s, 0;
     0,           0, 0, t]

def inversePulledMetricAt (b d v s t : ℝ) : CoordinateMetric :=
  !![0,    -b⁻¹,          0,   0;
     -b⁻¹, 2 * d * v / b^2, 0,   0;
     0,    0,            s⁻¹, 0;
     0,    0,            0,   t⁻¹]

theorem pulledMetricAt_det (b d v s t : ℝ) :
    (pulledMetricAt b d v s t).det = -(b^2 * s * t) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ, pulledMetricAt, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove, Fin.succ, Fin.castSucc]
  ring

theorem pulledMetricAt_inv (b d v s t : ℝ) (hb : b ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    (pulledMetricAt b d v s t)⁻¹ = inversePulledMetricAt b d v s t := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [pulledMetricAt, inversePulledMetricAt, Matrix.mul_apply, Fin.sum_univ_succ, hb, hs, ht]
  field_simp [hb]
  ring

def screenX (b ψ : ℝ) : ℝ := b^2 * Real.exp (2 * ψ)

def screenZ (b ψ : ℝ) : ℝ := b^2 * Real.exp (-2 * ψ)

theorem screen_product (b ψ : ℝ) : screenX b ψ * screenZ b ψ = b^4 := by
  have exponentials : Real.exp (2 * ψ) * Real.exp (-2 * ψ) = 1 := by
    rw [← Real.exp_add, show 2 * ψ + -2 * ψ = 0 by ring, Real.exp_zero]
  calc
    _ = b^4 * (Real.exp (2 * ψ) * Real.exp (-2 * ψ)) := by
      unfold screenX screenZ
      ring
    _ = _ := by rw [exponentials, mul_one]

theorem pulledRosen_volume (b d v ψ : ℝ) (hb : 0 < b) :
    Real.sqrt |(pulledMetricAt b d v (screenX b ψ) (screenZ b ψ)).det| = b^3 := by
  rw [pulledMetricAt_det, abs_neg, mul_assoc, screen_product]
  have power : b^2 * b^4 = (b^3)^2 := by ring
  rw [power, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos (pow_pos hb 3)]

def pulledRosenField (B ψ : ℝ → ℝ) (point : Fin 4 → ℝ) : CoordinateMetric :=
  let u := point 0
  pulledMetricAt (B u) (deriv B u) (point 1) (screenX (B u) (ψ u)) (screenZ (B u) (ψ u))

def densitizedInverse (B ψ : ℝ → ℝ) (point : Fin 4 → ℝ) : CoordinateMetric :=
  let G := pulledRosenField B ψ point
  Real.sqrt |G.det| • G⁻¹

def contractedSource (B ψ : ℝ → ℝ) (point : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  ∑ j, deriv (fun t => densitizedInverse B ψ (Function.update point j t) i j) (point j)

def explicitFlux (B ψ : ℝ → ℝ) (point : Fin 4 → ℝ) : CoordinateMetric :=
  let u := point 0
  let b := B u
  !![0,    -(b^2),                     0,                    0;
     -(b^2), 2 * b * deriv B u * point 1, 0,                0;
     0,       0,                        b^3 / screenX b (ψ u), 0;
     0,       0,                        0,                    b^3 / screenZ b (ψ u)]

theorem densitizedInverse_eq_explicitFlux (B ψ : ℝ → ℝ) (point : Fin 4 → ℝ)
    (h : 0 < B (point 0)) : densitizedInverse B ψ point = explicitFlux B ψ point := by
  have xNonzero : screenX (B (point 0)) (ψ (point 0)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h.ne') (Real.exp_pos _).ne'
  have zNonzero : screenZ (B (point 0)) (ψ (point 0)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h.ne') (Real.exp_pos _).ne'
  simp only [densitizedInverse, pulledRosenField]
  rw [pulledRosen_volume _ _ _ _ h, pulledMetricAt_inv _ _ _ _ _ h.ne' xNonzero zNonzero]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [inversePulledMetricAt, explicitFlux, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
  all_goals field_simp [h.ne']

theorem deriv_densitizedInverse_update (B ψ : ℝ → ℝ) (point : Fin 4 → ℝ)
    (hB : ContinuousAt B (point 0)) (h : 0 < B (point 0)) (i j : Fin 4) :
    deriv (fun t => densitizedInverse B ψ (Function.update point j t) i j) (point j) =
      deriv (fun t => explicitFlux B ψ (Function.update point j t) i j) (point j) := by
  apply Filter.EventuallyEq.deriv_eq
  have valuesAgree (t : ℝ) (positive : 0 < B (Function.update point j t 0)) :
      densitizedInverse B ψ (Function.update point j t) i j =
        explicitFlux B ψ (Function.update point j t) i j :=
    congrArg (fun G : CoordinateMetric => G i j) (densitizedInverse_eq_explicitFlux B ψ _ positive)
  by_cases axis : j = 0
  · subst j
    have positive : ∀ᶠ t in 𝓝 (point 0), 0 < B t := hB (Ioi_mem_nhds h)
    filter_upwards [positive] with t ht
    exact valuesAgree t (by simpa using ht)
  · filter_upwards with t
    exact valuesAgree t (by simpa [Function.update_of_ne (Ne.symm axis)] using h)

theorem pulledRosen_contractedSource_zero (B ψ : ℝ → ℝ) (point : Fin 4 → ℝ)
    (hBd : DifferentiableAt ℝ B (point 0)) (h : 0 < B (point 0)) (i : Fin 4) :
    contractedSource B ψ point i = 0 := by
  have alongU : deriv (fun t => -(B t)^2) (point 0) = -(2 * B (point 0) * deriv B (point 0)) := by
    convert (hBd.hasDerivAt.pow 2).neg.deriv using 1
    ring
  have alongV : deriv (fun t => 2 * B (point 0) * deriv B (point 0) * t) (point 1) =
      2 * B (point 0) * deriv B (point 0) := by
    simpa using ((hasDerivAt_id (point 1)).const_mul (2 * B (point 0) * deriv B (point 0))).deriv
  unfold contractedSource
  simp_rw [deriv_densitizedInverse_update B ψ point hBd.continuousAt h]
  fin_cases i <;> simp [explicitFlux, Fin.sum_univ_succ, Function.update_of_ne, alongU, alongV]

def rosenCoordinates (B : ℝ → ℝ) (point : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![point 0, B (point 0) * point 1, point 2, point 3]

def coordinateJacobian (F : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (point : Fin 4 → ℝ) : CoordinateMetric := fun i j =>
  deriv (fun t => F (Function.update point j t) i) (point j)

def originalRosenField (B ψ : ℝ → ℝ) (point : Fin 4 → ℝ) : CoordinateMetric :=
  !![0, -1, 0, 0;
     -1, 0, 0, 0;
     0, 0, screenX (B (point 0)) (ψ (point 0)), 0;
     0, 0, 0, screenZ (B (point 0)) (ψ (point 0))]

theorem rosenCoordinates_jacobian (B : ℝ → ℝ) (point : Fin 4 → ℝ)
    (hB : DifferentiableAt ℝ B (point 0)) :
    coordinateJacobian (rosenCoordinates B) point =
      !![1,                          0,           0, 0;
         deriv B (point 0) * point 1, B (point 0), 0, 0;
         0,                          0,           1, 0;
         0,                          0,           0, 1] := by
  have alongU := (hB.hasDerivAt.mul_const (point 1)).deriv
  have alongV : deriv (fun t => B (point 0) * t) (point 1) = B (point 0) := by
    simpa using ((hasDerivAt_id (point 1)).const_mul (B (point 0))).deriv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coordinateJacobian, rosenCoordinates, Function.update_of_ne, alongU, alongV]

theorem pulledRosenField_eq_jacobian_pullback (B ψ : ℝ → ℝ) (point : Fin 4 → ℝ)
    (hB : DifferentiableAt ℝ B (point 0)) :
    let A := coordinateJacobian (rosenCoordinates B) point
    A.transpose * originalRosenField B ψ (rosenCoordinates B point) * A =
      pulledRosenField B ψ point := by
  dsimp only
  rw [rosenCoordinates_jacobian B point hB]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
      originalRosenField, rosenCoordinates, pulledRosenField, pulledMetricAt]
  ring

theorem rosen_coordinate_pullback_source_zero (B ψ : ℝ → ℝ) (point : Fin 4 → ℝ)
    (hB : DifferentiableAt ℝ B (point 0)) (hpos : 0 < B (point 0)) :
    (let A := coordinateJacobian (rosenCoordinates B) point
     A.transpose * originalRosenField B ψ (rosenCoordinates B point) * A =
        pulledRosenField B ψ point) ∧ ∀ i, contractedSource B ψ point i = 0 :=
  ⟨pulledRosenField_eq_jacobian_pullback B ψ point hB, pulledRosen_contractedSource_zero B ψ point hB hpos⟩

def inverseRosenCoordinates (B : ℝ → ℝ) (point : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![point 0, point 1 / B (point 0), point 2, point 3]

theorem rosenCoordinates_inverses_on_slab (B : ℝ → ℝ) (U : Set ℝ)
    (hb : ∀ u ∈ U, B u ≠ 0) :
    let slab : Set (Fin 4 → ℝ) := {point | point 0 ∈ U}
    MapsTo (rosenCoordinates B) slab slab ∧ MapsTo (inverseRosenCoordinates B) slab slab ∧
    InvOn (inverseRosenCoordinates B) (rosenCoordinates B) slab slab := by
  refine ⟨fun _ ht => ht, fun _ ht => ht, ⟨?_, ?_⟩⟩
  · intro point hp
    have denominator := hb (point 0) hp
    ext i
    fin_cases i <;> simp [rosenCoordinates, inverseRosenCoordinates, denominator]
  · intro point hp
    have denominator := hb (point 0) hp
    ext i
    fin_cases i <;> simp [rosenCoordinates, inverseRosenCoordinates]
    rw [mul_comm, div_mul_cancel₀ _ denominator]

private theorem contDiffOn_coordinate {K : Set (Fin 4 → ℝ)} (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : Fin 4 → ℝ => p i) K :=
  (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i).contDiffOn

theorem rosenCoordinates_smooth_on_slab (B : ℝ → ℝ) (U : Set ℝ)
    (hB : ContDiffOn ℝ ∞ B U) (hb : ∀ u ∈ U, B u ≠ 0) :
    let slab : Set (Fin 4 → ℝ) := {point | point 0 ∈ U}
    ContDiffOn ℝ ∞ (rosenCoordinates B) slab ∧ ContDiffOn ℝ ∞ (inverseRosenCoordinates B) slab := by
  let slab : Set (Fin 4 → ℝ) := {point | point 0 ∈ U}
  have smoothB : ContDiffOn ℝ ∞ (fun p : Fin 4 → ℝ => B (p 0)) slab :=
    hB.comp (contDiffOn_coordinate 0) (fun _ h => h)
  have product := smoothB.mul (contDiffOn_coordinate 1)
  have quotient := (contDiffOn_coordinate 1).div smoothB (fun p hp => hb (p 0) hp)
  constructor
  · refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiffOn_coordinate 0
    · exact product
    · exact contDiffOn_coordinate 2
    · exact contDiffOn_coordinate 3
  · refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiffOn_coordinate 0
    · exact quotient
    · exact contDiffOn_coordinate 2
    · exact contDiffOn_coordinate 3

def rosenStandardLorentz : CoordinateMetric :=
  Matrix.diagonal ![(-1 : ℝ), 1, 1, 1]

def rosenScreenOrthonormalFrame (s t : ℝ) : CoordinateMetric :=
  let k := (Real.sqrt 2)⁻¹
  !![k, k, 0, 0;
     k, -k, 0, 0;
     0, 0, (Real.sqrt s)⁻¹, 0;
     0, 0, 0, (Real.sqrt t)⁻¹]

theorem rosenStandardLorentz_det : rosenStandardLorentz.det = -1 := by
  simp [rosenStandardLorentz, Matrix.det_diagonal, Fin.prod_univ_succ]

theorem rosenScreenOrthonormalFrame_congr (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    let E := rosenScreenOrthonormalFrame s t
    E.transpose * pulledMetricAt 1 0 0 s t * E = rosenStandardLorentz := by
  have half : ((Real.sqrt 2)⁻¹)^2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  have normalize (r : ℝ) (positive : 0 < r) : (Real.sqrt r)⁻¹ * (r * (Real.sqrt r)⁻¹) = 1 := by
    calc
      _ = r * ((Real.sqrt r)⁻¹)^2 := by ring
      _ = 1 := by rw [inv_pow, Real.sq_sqrt positive.le, mul_inv_cancel₀ positive.ne']
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rosenScreenOrthonormalFrame, pulledMetricAt, rosenStandardLorentz, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.transpose_apply]
  all_goals nlinarith only [half, normalize s hs, normalize t ht]

theorem determinant_ne_zero_of_rosenLorentz_congr (E g : CoordinateMetric)
    (h : E.transpose * g * E = rosenStandardLorentz) : E.det ≠ 0 := by
  have determinant := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, rosenStandardLorentz_det] at determinant
  intro singular
  simp [singular] at determinant

theorem originalRosenField_lorentz (B ψ : ℝ → ℝ) (p : Fin 4 → ℝ) (hb : B (p 0) ≠ 0) :
    ∃ E : CoordinateMetric, E.det ≠ 0 ∧
      E.transpose * originalRosenField B ψ p * E = rosenStandardLorentz := by
  let s := screenX (B (p 0)) (ψ (p 0))
  let t := screenZ (B (p 0)) (ψ (p 0))
  have positiveS : 0 < s := mul_pos (sq_pos_of_ne_zero hb) (Real.exp_pos _)
  have positiveT : 0 < t := mul_pos (sq_pos_of_ne_zero hb) (Real.exp_pos _)
  have normalForm : originalRosenField B ψ p = pulledMetricAt 1 0 0 s t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [originalRosenField, pulledMetricAt, s, t]
  let E := rosenScreenOrthonormalFrame s t
  have congruence : E.transpose * originalRosenField B ψ p * E = rosenStandardLorentz := by
    rw [normalForm]
    exact rosenScreenOrthonormalFrame_congr s t positiveS positiveT
  exact ⟨E, determinant_ne_zero_of_rosenLorentz_congr _ _ congruence, congruence⟩

theorem rosenCoordinates_jacobian_det (B : ℝ → ℝ) (p : Fin 4 → ℝ) (hB : DifferentiableAt ℝ B (p 0)) :
    (coordinateJacobian (rosenCoordinates B) p).det = B (p 0) := by
  rw [rosenCoordinates_jacobian B p hB, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.succ, Fin.castSucc]

theorem pulledRosenField_lorentz (B ψ : ℝ → ℝ) (p : Fin 4 → ℝ)
    (hB : DifferentiableAt ℝ B (p 0)) (hb : B (p 0) ≠ 0) :
    ∃ E : CoordinateMetric, E.det ≠ 0 ∧
      E.transpose * pulledRosenField B ψ p * E = rosenStandardLorentz := by
  let J := coordinateJacobian (rosenCoordinates B) p
  let g := originalRosenField B ψ (rosenCoordinates B p)
  obtain ⟨E, _, congruence⟩ := originalRosenField_lorentz B ψ (rosenCoordinates B p) hb
  have pullback : J.transpose * g * J = pulledRosenField B ψ p :=
    pulledRosenField_eq_jacobian_pullback B ψ p hB
  have unit : IsUnit J.det := by
    change IsUnit (coordinateJacobian (rosenCoordinates B) p).det
    rw [rosenCoordinates_jacobian_det B p hB]
    exact isUnit_iff_ne_zero.mpr hb
  let L := J⁻¹ * E
  have transport : J * L = E := by
    dsimp only [L]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv J unit, one_mul]
  have pulledCongruence : L.transpose * pulledRosenField B ψ p * L = rosenStandardLorentz := by
    rw [← pullback]
    calc
      _ = (J * L).transpose * g * (J * L) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [transport, congruence]
  exact ⟨L, determinant_ne_zero_of_rosenLorentz_congr _ _ pulledCongruence, pulledCongruence⟩

def originalRosenTimeDirection : Fin 4 → ℝ := ![1, 1, 0, 0]

def pulledRosenTimeDirection (B : ℝ → ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![1, (1 - deriv B (p 0) * p 1) / B (p 0), 0, 0]

theorem originalRosenTimeDirection_norm (B ψ : ℝ → ℝ) (p : Fin 4 → ℝ) :
    dotProduct originalRosenTimeDirection ((originalRosenField B ψ p).mulVec originalRosenTimeDirection) = -2 := by
  norm_num [originalRosenTimeDirection, originalRosenField, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem pulledRosenTimeDirection_norm (B ψ : ℝ → ℝ) (p : Fin 4 → ℝ) (hb : B (p 0) ≠ 0) :
    dotProduct (pulledRosenTimeDirection B p) ((pulledRosenField B ψ p).mulVec (pulledRosenTimeDirection B p)) = -2 := by
  simp [pulledRosenTimeDirection, pulledRosenField, pulledMetricAt, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  field_simp [hb]
  ring

theorem pulledRosenTimeDirection_smooth (B : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U) (hb : ∀ u ∈ U, B u ≠ 0) :
    ContDiffOn ℝ ∞ (pulledRosenTimeDirection B) {p | p 0 ∈ U} := by
  let slab : Set (Fin 4 → ℝ) := {p | p 0 ∈ U}
  have smoothB : ContDiffOn ℝ ∞ (fun p : Fin 4 → ℝ => B (p 0)) slab :=
    hB.comp (contDiffOn_coordinate 0) (fun _ h => h)
  have smoothDerivative : ContDiffOn ℝ ∞ (fun p : Fin 4 → ℝ => deriv B (p 0)) slab :=
    (hB.deriv_of_isOpen hU (by simp)).comp (contDiffOn_coordinate 0) (fun _ h => h)
  have numerator : ContDiffOn ℝ ∞ (fun p : Fin 4 → ℝ => 1 - deriv B (p 0) * p 1) slab :=
    contDiffOn_const.sub (smoothDerivative.mul (contDiffOn_coordinate 1))
  have quotient := numerator.div smoothB (fun p hp => hb (p 0) hp)
  refine contDiffOn_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiffOn_const
  · exact quotient
  · exact contDiffOn_const
  · exact contDiffOn_const

theorem rosenMetricFields_smooth (B ψ : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U) (hψ : ContDiffOn ℝ ∞ ψ U) :
    let slab : Set (Fin 4 → ℝ) := {p | p 0 ∈ U}
    (∀ i j, ContDiffOn ℝ ∞ (fun p => originalRosenField B ψ p i j) slab) ∧
    ∀ i j, ContDiffOn ℝ ∞ (fun p => pulledRosenField B ψ p i j) slab := by
  let slab : Set (Fin 4 → ℝ) := {p | p 0 ∈ U}
  have smoothB : ContDiffOn ℝ ∞ (fun p : Fin 4 → ℝ => B (p 0)) slab :=
    hB.comp (contDiffOn_coordinate 0) (fun _ h => h)
  have smoothPsi : ContDiffOn ℝ ∞ (fun p : Fin 4 → ℝ => ψ (p 0)) slab :=
    hψ.comp (contDiffOn_coordinate 0) (fun _ h => h)
  have smoothDerivative : ContDiffOn ℝ ∞ (fun p : Fin 4 → ℝ => deriv B (p 0)) slab :=
    (hB.deriv_of_isOpen hU (by simp)).comp (contDiffOn_coordinate 0) (fun _ h => h)
  have xx : ContDiffOn ℝ ∞ (fun p : Fin 4 → ℝ => screenX (B (p 0)) (ψ (p 0))) slab :=
    (smoothB.pow 2).mul ((contDiffOn_const.mul smoothPsi).exp)
  have zz : ContDiffOn ℝ ∞ (fun p : Fin 4 → ℝ => screenZ (B (p 0)) (ψ (p 0))) slab :=
    (smoothB.pow 2).mul ((contDiffOn_const.mul smoothPsi).exp)
  have uu : ContDiffOn ℝ ∞ (fun p : Fin 4 → ℝ => -2 * deriv B (p 0) * p 1) slab :=
    (contDiffOn_const.mul smoothDerivative).mul (contDiffOn_coordinate 1)
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> first | exact contDiffOn_const | exact xx | exact zz
  · intro i j
    fin_cases i <;> fin_cases j <;> first | exact contDiffOn_const | exact smoothB.neg | exact uu | exact xx | exact zz

end AnalysisFormalization.RosenMultiscale
