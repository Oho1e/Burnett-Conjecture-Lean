module

public import AnalysisFormalization.Analysis.Microlocal.AngularCommutator.FrequencyKernel
public import AnalysisFormalization.Analysis.Sobolev.TestJet
public import AnalysisFormalization.Analysis.Fourier.Projection
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Algebra.MvPolynomial.Basic

@[expose] public section

/-! # A countable family of smooth angular multiplier symbols -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Microlocal.SmoothAngularTests

open AnalysisFormalization.Microlocal.AngularCommutator MvPolynomial
open scoped ContDiff

abbrev Space := AnalysisFormalization.X02.SobolevTestJet.Space
abbrev UnitSphere := ↥(Metric.sphere (0 : Space) 1)
abbrev RationalPolynomial := MvPolynomial (Fin 4) ℚ

def angularCoordinate (i : Fin 4) (ξ : Space) : ℝ := ξ i / ‖ξ‖

theorem angularCoordinate_contDiffOn (i : Fin 4) : ContDiffOn ℝ ∞ (angularCoordinate i) ({0}ᶜ : Set Space) := by
  have coordinate : ContDiff ℝ ∞ (fun y : Space => y i) :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i : Space →L[ℝ] ℝ).contDiff
  intro ξ hx
  have nonzero : ξ ≠ 0 := hx
  exact coordinate.contDiffWithinAt.div (contDiffAt_norm ℝ nonzero).contDiffWithinAt (norm_ne_zero_iff.mpr nonzero)

theorem angularCoordinate_pos_smul (i : Fin 4) (r : ℝ) (hr : 0 < r) (ξ : Space) :
    angularCoordinate i (r • ξ) = angularCoordinate i ξ := by
  simp only [angularCoordinate, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_div_mul_left _ _ hr.ne'

theorem norm_angularCoordinate_le_one (i : Fin 4) (ξ : Space) : ‖angularCoordinate i ξ‖ ≤ 1 := by
  by_cases hz : ξ=0
  · simp [angularCoordinate, hz]
  · rw [angularCoordinate, norm_div, norm_norm, div_le_iff₀ (norm_pos_iff.mpr hz), one_mul]
    exact PiLp.norm_apply_le ξ i

def rationalAngular (p : RationalPolynomial) (ξ : Space) : ℝ :=
  p.eval₂ (Rat.castHom ℝ) (fun i => angularCoordinate i ξ)

theorem rationalAngular_contDiffOn (p : RationalPolynomial) : ContDiffOn ℝ ∞ (rationalAngular p) ({0}ᶜ : Set Space) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      have constant : rationalAngular (C c) = fun _ : Space => (Rat.castHom ℝ) c := funext fun _ => eval₂_C _ _ _
      rw [constant]
      exact contDiffOn_const
  | add p q hp hq =>
      have sum : rationalAngular (p+q) = fun ξ => rationalAngular p ξ + rationalAngular q ξ :=
        funext fun _ => eval₂_add _ _
      rw [sum]
      exact hp.add hq
  | mul_X p i hp =>
      have product : rationalAngular (p*X i) = fun ξ => rationalAngular p ξ * angularCoordinate i ξ := by
        funext ξ
        simp only [rationalAngular, eval₂_mul, eval₂_X]
      rw [product]
      exact hp.mul (angularCoordinate_contDiffOn i)

theorem rationalAngular_pos_smul (p : RationalPolynomial) (r : ℝ) (hr : 0 < r) (ξ : Space) :
    rationalAngular p (r • ξ) = rationalAngular p ξ :=
  congrArg (p.eval₂ (Rat.castHom ℝ)) (funext fun i => angularCoordinate_pos_smul i r hr ξ)

theorem rationalAngular_uniform_bound (p : RationalPolynomial) : ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ, ‖rationalAngular p ξ‖ ≤ B := by
  have smooth : ContDiffOn ℝ ∞ (fun ξ => (rationalAngular p ξ : ℂ)) ({0}ᶜ : Set Space) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (rationalAngular_contDiffOn p)
  have homogeneous : DegreeZero (fun ξ => (rationalAngular p ξ : ℂ)) :=
    fun r hr ξ => congrArg Complex.ofReal (rationalAngular_pos_smul p r hr ξ)
  obtain ⟨B, nonnegative, bound⟩ := exists_global_bound_of_degreeZero _ smooth homogeneous
  exact ⟨B, nonnegative, fun ξ => by simpa only [Complex.norm_real] using bound ξ⟩

def complexRationalAngular (p : RationalPolynomial × RationalPolynomial) (ξ : Space) : ℂ :=
  (rationalAngular p.1 ξ : ℂ) + Complex.I * (rationalAngular p.2 ξ : ℂ)

theorem complexRationalAngular_contDiffOn (p : RationalPolynomial × RationalPolynomial) :
    ContDiffOn ℝ ∞ (complexRationalAngular p) ({0}ᶜ : Set Space) := by
  have smooth (q : RationalPolynomial) : ContDiffOn ℝ ∞ (fun ξ => (rationalAngular q ξ : ℂ)) ({0}ᶜ : Set Space) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (rationalAngular_contDiffOn q)
  exact (smooth p.1).add (contDiffOn_const.mul (smooth p.2))

theorem complexRationalAngular_degreeZero (p : RationalPolynomial × RationalPolynomial) : DegreeZero (complexRationalAngular p) := by
  intro r hr ξ
  simp only [complexRationalAngular, rationalAngular_pos_smul _ r hr ξ]

theorem complexRationalAngular_uniform_bound (p : RationalPolynomial × RationalPolynomial) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ, ‖complexRationalAngular p ξ‖ ≤ B :=
  exists_global_bound_of_degreeZero _ (complexRationalAngular_contDiffOn p) (complexRationalAngular_degreeZero p)

def complexRationalAngularSymbol (p : RationalPolynomial × RationalPolynomial) :
    AnalysisFormalization.Fourier.BoundedSymbol Space where
  toFun := complexRationalAngular p
  measurable := (measurable_of_angular_smooth _ (complexRationalAngular_contDiffOn p)).aestronglyMeasurable
  bound := (complexRationalAngular_uniform_bound p).choose
  bound_nonneg := (complexRationalAngular_uniform_bound p).choose_spec.1
  norm_le := (complexRationalAngular_uniform_bound p).choose_spec.2

private theorem countable_finsupp (α β : Type) [Countable α] [Countable β] [Zero β] : Countable (α →₀ β) := by
  classical
  let _ : Encodable (α × β) := Encodable.ofCountable _
  let _ : Countable (Finset (α × β)) := List.toFinset_surjective.countable
  exact (Finsupp.graph_injective α β).countable

theorem exists_rationalAngular_enumeration : ∃ e : ℕ → RationalPolynomial × RationalPolynomial, Function.Surjective e := by
  let _ : Countable (Fin 4 →₀ ℕ) := countable_finsupp _ _
  let _ : Countable ((Fin 4 →₀ ℕ) →₀ ℚ) := countable_finsupp (Fin 4 →₀ ℕ) ℚ
  let _ : Countable RationalPolynomial := AddMonoidAlgebra.coeff_injective.countable
  exact exists_surjective_nat _

end AnalysisFormalization.Microlocal.SmoothAngularTests
