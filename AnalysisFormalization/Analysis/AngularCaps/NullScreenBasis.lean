module

public import AnalysisFormalization.Analysis.AngularCaps.UniformScreenPositivity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! # A normalized basis for a null screen -/

set_option autoImplicit false
set_option maxHeartbeats 12500000

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Set AnalysisFormalization.RicciSymbol
open scoped BigOperators

def pairingLinearMap (m : Form) (x : Vec) : Vec →ₗ[ℝ] ℝ where
  toFun := pairing m x
  map_add' := pairing_add_right m x
  map_smul' := fun a y => pairing_smul_right m a x y

def screenLinearConditions (m : Form) (w n : Vec) : Vec →ₗ[ℝ] ℝ × ℝ :=
  (pairingLinearMap m w).prod (pairingLinearMap m n)

def nullScreenSubmodule (m : Form) (w n : Vec) : Submodule ℝ Vec :=
  LinearMap.ker (screenLinearConditions m w n)

theorem mem_nullScreenSubmodule {m : Form} {w n z : Vec} :
    z ∈ nullScreenSubmodule m w n ↔ screenOrthogonal m w n z := by
  change (pairing m w z, pairing m n z) = (0, 0) ↔ screenOrthogonal m w n z
  simp only [screenOrthogonal, Prod.mk.injEq]

theorem nullScreenSubmodule_finrank {m : Form} (hSym : Symmetric m) {w n : Vec}
    (hw : w ∈ unitNull m) (hn : complementaryNullAxis m w n) :
    Module.finrank ℝ (nullScreenSubmodule m w n) = 2 := by
  let F := screenLinearConditions m w n
  have pair_nw : pairing m n w = -1 / 2 := (pairing_symm hSym n w).trans hn.2
  have onto : Function.Surjective F := by
    rintro ⟨a, b⟩
    refine ⟨(-2 * b) • w + (-2 * a) • n, Prod.ext ?_ ?_⟩
    · change pairing m w ((-2 * b) • w + (-2 * a) • n) = a
      simp only [pairing_add_right, pairing_smul_right, show pairing m w w = 0 from hw.2, hn.2, mul_zero, zero_add]
      ring
    · change pairing m n ((-2 * b) • w + (-2 * a) • n) = b
      simp only [pairing_add_right, pairing_smul_right, pair_nw, show pairing m n n = 0 from hn.1, mul_zero, add_zero]
      ring
  have dimension := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_prod, Module.finrank_self,
    finrank_euclideanSpace_fin] at dimension
  change 1 + 1 + Module.finrank ℝ (nullScreenSubmodule m w n) = 4 at dimension
  omega

private theorem exists_positive_quadratic_normalization {m : Form} {z : Vec} (h : 0 < quadratic m z) :
    ∃ a : ℝ, 0 < a ∧ quadratic m (a • z) = 1 := by
  refine ⟨(Real.sqrt (quadratic m z))⁻¹, inv_pos.mpr (Real.sqrt_pos.2 h), ?_⟩
  rw [quadratic_smul, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

structure NullScreenAxes (m : Form) (w n : Vec) where
  first : Vec
  second : Vec
  first_orthogonal : screenOrthogonal m w n first
  second_orthogonal : screenOrthogonal m w n second
  first_quadratic : quadratic m first = 1
  second_quadratic : quadratic m second = 1
  mixed_zero : pairing m first second = 0

/-- Normalize two mutually orthogonal axes in the positive screen. -/
theorem exists_nullScreenAxes {m : Form} (f : TensorFrame.LorentzFrame m)
    {w n : Vec} (hw : w ∈ unitNull m) (hn : complementaryNullAxis m w n) :
    Nonempty (NullScreenAxes m w n) := by
  let S := nullScreenSubmodule m w n
  let b := Module.finBasisOfFinrankEq ℝ S (nullScreenSubmodule_finrank (lorentzFrame_symm f) hw hn)
  have first_ne : (b 0 : Vec) ≠ 0 := by
    intro zero_b
    exact b.ne_zero 0 (Subtype.ext (by simpa using zero_b))
  obtain ⟨a, _, first_unit⟩ := exists_positive_quadratic_normalization
    (screen_quadratic_pos f hw hn (mem_nullScreenSubmodule.mp (b 0).2) first_ne)
  let e : S := a • b 0
  have unit_e : quadratic m (e : Vec) = 1 := first_unit
  let coefficient := pairing m (e : Vec) (b 1 : Vec)
  let v : S := b 1 - coefficient • e
  have v_ne : (v : Vec) ≠ 0 := by
    intro zero_v
    have v_eq : v = 0 := Subtype.ext (by simpa using zero_v)
    have dependent : b 1 = coefficient • e := sub_eq_zero.mp v_eq
    have second_component := congrArg (fun z : S => b.repr z 1) dependent
    simp [e] at second_component
  have orthogonal : pairing m (e : Vec) (v : Vec) = 0 := by
    change pairing m (e : Vec) ((b 1 : Vec) - coefficient • (e : Vec)) = 0
    rw [pairing_sub_right, pairing_smul_right, show pairing m (e : Vec) (e : Vec) = 1 from unit_e,
      mul_one, sub_self]
  obtain ⟨r, _, second_unit⟩ := exists_positive_quadratic_normalization
    (screen_quadratic_pos f hw hn (mem_nullScreenSubmodule.mp v.2) v_ne)
  let e₂ : S := r • v
  refine ⟨⟨(e : Vec), (e₂ : Vec), mem_nullScreenSubmodule.mp e.2, mem_nullScreenSubmodule.mp e₂.2,
    unit_e, second_unit, ?_⟩⟩
  change pairing m (e : Vec) (r • (v : Vec)) = 0
  rw [pairing_smul_right, orthogonal, mul_zero]

theorem norm_le_of_screen_unit_quadratic {m : Form} {w n x : Vec} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hLower : ∀ x : Vec, ‖x‖ = 1 → screenOrthogonal m w n x → ℓ ≤ quadratic m x)
    (hScreen : screenOrthogonal m w n x) (hQ : quadratic m x = 1) :
    ‖x‖ ≤ 1 + 1 / ℓ := by
  have x_ne : x ≠ 0 := fun x_zero => by simp [x_zero, quadratic, pairing] at hQ
  have orthogonal_unit : screenOrthogonal m w n (unitRep x) := by
    constructor
    · rw [unitRep, pairing_smul_right, hScreen.1, mul_zero]
    · rw [unitRep, pairing_smul_right, hScreen.2, mul_zero]
  have bound := hLower (unitRep x) (norm_unitRep x x_ne) orthogonal_unit
  rw [unitRep, quadratic_smul, hQ, mul_one, inv_pow] at bound
  have scaled := mul_le_mul_of_nonneg_right bound (sq_nonneg ‖x‖)
  rw [inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr x_ne))] at scaled
  have sq_bound : ‖x‖ ^ 2 ≤ 1 / ℓ := (le_div_iff₀ hℓ).mpr (by rwa [mul_comm])
  nlinarith only [sq_bound, sq_nonneg (‖x‖ - 1 / 2)]

end AnalysisFormalization.Analysis.ProjectiveNullCaps
