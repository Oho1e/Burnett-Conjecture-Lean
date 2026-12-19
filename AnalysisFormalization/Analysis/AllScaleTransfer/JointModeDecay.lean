module

public import AnalysisFormalization.Analysis.AllScaleTransfer.JointCubeDecay
public import AnalysisFormalization.Analysis.AllScaleTransfer.EightDimensionalModeSummation
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Separated modes and coefficient decay in joint frequency space -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A05.BoxFourier

open Set AnalysisFormalization.A03
open scoped ContDiff RealInnerProductSpace

abbrev Frequency := EuclideanSpace ℝ (Fin 4)

def joinedInputs (ζ υ : Frequency) : BoxSpace := WithLp.toLp 2 (Sum.elim (fun i => ζ i) (fun i => υ i))

def firstInput (z : BoxSpace) : Frequency := WithLp.toLp 2 (fun i => z (Sum.inl i))

def secondInput (z : BoxSpace) : Frequency := WithLp.toLp 2 (fun i => z (Sum.inr i))

@[simp] theorem firstInput_joined (ζ υ : Frequency) : firstInput (joinedInputs ζ υ) = ζ := by
  ext i
  rfl

@[simp] theorem secondInput_joined (ζ υ : Frequency) : secondInput (joinedInputs ζ υ) = υ := by
  ext i
  rfl

theorem joinedInputs_split (z : BoxSpace) : joinedInputs (firstInput z) (secondInput z) = z := by
  ext i
  cases i <;> rfl

def modeIndex : FourierModePair ≃ (BoxIndex → ℤ) where
  toFun ab := Sum.elim ab.1 ab.2
  invFun k := (k ∘ Sum.inl, k ∘ Sum.inr)
  left_inv ab := Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
  right_inv k := funext fun i => by cases i <;> rfl

theorem boxLatticeVector_modeIndex (ab : FourierModePair) :
    boxLatticeVector (modeIndex ab) = modePairLatticeVector ab := by
  ext i
  cases i <;> rfl

theorem boxModePhase_joined (P : ℝ) (ab : FourierModePair) (ζ υ : Frequency) :
    boxModePhase P (modeIndex ab) (joinedInputs ζ υ) =
      spatialModePhase P ab.1 ζ + spatialModePhase P ab.2 υ := by
  have inner_split :
      inner ℝ (joinedInputs ζ υ) (boxLatticeVector (modeIndex ab)) =
        inner ℝ ζ (spatialLatticeVector ab.1) + inner ℝ υ (spatialLatticeVector ab.2) := by
    change (∑ i : BoxIndex, (modeIndex ab i : ℝ) * (joinedInputs ζ υ) i) =
      (∑ i : Fin 4, (ab.1 i : ℝ) * ζ i) + ∑ i : Fin 4, (ab.2 i : ℝ) * υ i
    rw [Fintype.sum_sum_type]
    rfl
  simp only [boxModePhase, spatialModePhase, boxModeFrequency, spatialModeFrequency, real_inner_smul_right, inner_split]
  ring

def separatedBoxMode (P : ℝ) (ab : FourierModePair) (z : BoxSpace) : ℂ :=
  Complex.exp ((spatialModePhase P ab.1 (firstInput z) : ℂ) * Complex.I) *
    Complex.exp ((spatialModePhase P ab.2 (secondInput z) : ℂ) * Complex.I)

theorem box_phase_exp_eq_separated (P : ℝ) (ab : FourierModePair) (z : BoxSpace) :
    Complex.exp ((boxModePhase P (modeIndex ab) z : ℂ) * Complex.I) = separatedBoxMode P ab z := by
  have phase := boxModePhase_joined P ab (firstInput z) (secondInput z)
  rw [joinedInputs_split] at phase
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add, separatedBoxMode]

theorem norm_separatedBoxMode (P : ℝ) (ab : FourierModePair) (z : BoxSpace) : ‖separatedBoxMode P ab z‖ = 1 := by
  simp only [separatedBoxMode, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem nonzero_lattice_norm_ge_one {k : BoxIndex → ℤ} (hk : boxLatticeVector k ≠ 0) :
    1 ≤ ‖boxLatticeVector k‖ := by
  have coordinate : ∃ i, k i ≠ 0 := by
    by_contra! zero
    apply hk
    ext i
    simp [boxLatticeVector, zero i]
  obtain ⟨i, hi⟩ := coordinate
  have integer_bound : (1 : ℤ) ≤ |k i| := by
    have positive := abs_pos.mpr hi
    omega
  have real_bound : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast integer_bound
  have component_bound := PiLp.norm_apply_le (boxLatticeVector k) i
  exact real_bound.trans (by simpa only [boxLatticeVector, PiLp.toLp_apply, Real.norm_eq_abs] using component_bound)

theorem joint_cube_coefficient_pair_decay (P : ℝ) (hP : 0 < P) (f : BoxSpace → ℂ)
    (hSmooth : ContDiff ℝ 40 f) (hCompact : HasCompactSupport f)
    (hs : tsupport f ⊆ boxFourierCube P) (M : ℝ) (hM : 0 ≤ M)
    (bound : ∀ n ≤ 40, ∀ z ∈ boxFourierCube P, ‖iteratedFDeriv ℝ n f z‖ ≤ M)
    (ab : FourierModePair) :
    ‖boxCubeFourierCoefficient P (modeIndex ab) f‖ ≤ boxDecayConstant P * M * modePairDecay ab := by
  let c := boxCubeFourierCoefficient P (modeIndex ab) f
  let x := ‖spatialLatticeVector ab.1‖
  let y := ‖spatialLatticeVector ab.2‖
  let z := ‖boxLatticeVector (modeIndex ab)‖
  have square : z ^ 2 = x ^ 2 + y ^ 2 := by
    dsimp only [z, x, y]
    rw [boxLatticeVector_modeIndex, modePairLatticeVector_norm_sq]
  change ‖c‖ ≤ boxDecayConstant P * M * (1 / (1 + x + y) ^ 40)
  by_cases mode_zero : boxLatticeVector (modeIndex ab) = 0
  · have zero_norm : z = 0 := by simp [z, mode_zero]
    have zero_x : x = 0 := by nlinarith only [square, zero_norm, sq_nonneg y, norm_nonneg (spatialLatticeVector ab.1)]
    have zero_y : y = 0 := by nlinarith only [square, zero_norm, sq_nonneg x, norm_nonneg (spatialLatticeVector ab.2)]
    have coefficient_bound : ‖c‖ ≤ M := box_cube_fourier_coefficient_norm_le P hP _ f M
      (fun w hw => by simpa only [norm_iteratedFDeriv_zero] using bound 0 (by decide) w hw)
    have constant_ge_one : 1 ≤ boxDecayConstant P := le_max_left _ _
    rw [zero_x, zero_y, add_zero, add_zero, one_pow, div_one, mul_one]
    exact coefficient_bound.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right constant_ge_one hM)
  · have z_ge_one : 1 ≤ z := nonzero_lattice_norm_ge_one mode_zero
    have first_le : x ≤ z := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [square]; exact le_add_of_nonneg_right (sq_nonneg _))
    have second_le : y ≤ z := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [square]; exact le_add_of_nonneg_left (sq_nonneg _))
    have radius_bound : 1 + x + y ≤ 3 * z := by linarith only [z_ge_one, first_le, second_le]
    have positive : 0 < 1 + x + y := by dsimp [x, y]; positivity
    rw [mul_one_div]
    apply (le_div_iff₀ (pow_pos positive _)).mpr
    calc
      _ ≤ ‖c‖ * (3 * z) ^ 40 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ positive.le radius_bound _) (norm_nonneg _)
      _ = (3 : ℝ) ^ 40 * (z ^ 40 * ‖c‖) := by rw [mul_pow]; ring
      _ ≤ (3 : ℝ) ^ 40 * (((2 * P) ^ 40 * (2 ^ 40 * 41)) * M) :=
        mul_le_mul_of_nonneg_left
          (joint_cube_coefficient_norm_pow_le P hP f hSmooth hCompact hs M bound _) (by positivity)
      _ ≤ boxDecayConstant P * M := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right 1 _) hM

end AnalysisFormalization.A05.BoxFourier
