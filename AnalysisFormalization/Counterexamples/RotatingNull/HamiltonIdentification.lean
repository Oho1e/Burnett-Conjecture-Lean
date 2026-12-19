module

public import AnalysisFormalization.Counterexamples.RotatingNull.AngularHamilton
public import Mathlib.Analysis.Calculus.FDeriv.Pow

@[expose] public section

/-! # Canonical partial derivatives of the flat quadratic Hamiltonian -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.RotatingNullMoments.CanonicalHamilton

open AnalysisFormalization.RicciSymbol
open CubicExplicit (D basis)
open scoped ContDiff BigOperators

abbrev Base := CubicExplicit.Space

def momentumBasis (i : Index) : Covector := Pi.single i 1

def P (_x : Base) (ξ : Covector) : ℝ := symbolNorm NullScreen.minkowskiInverse ξ / 2

def basePartial (i : Index) (a : Base → Covector → ℝ) (x : Base) (ξ : Covector) : ℝ :=
  fderiv ℝ (fun y => a y ξ) x (basis i)

def momentumPartial (i : Index) (a : Base → Covector → ℝ) (x : Base) (ξ : Covector) : ℝ :=
  fderiv ℝ (a x) ξ (momentumBasis i)

def canonicalHamilton (a : Base → Covector → ℝ) (x : Base) (ξ : Covector) : ℝ :=
  ∑ i, (momentumPartial i P x ξ * basePartial i a x ξ -
    basePartial i P x ξ * momentumPartial i a x ξ)

theorem P_eq_coordinates (x : Base) (ξ : Covector) :
    P x ξ = (-(ξ 0)^2 + (ξ 1)^2 + (ξ 2)^2 + (ξ 3)^2) / 2 := by
  rw [P, MinkowskiNull.symbolNorm_eq_coordinates]

theorem P_joint_smooth : ContDiff ℝ ∞ (fun p : Base × Covector => P p.1 p.2) := by
  have coordinate (i : Index) : ContDiff ℝ ∞ (fun p : Base × Covector => p.2 i) :=
    (contDiff_apply ℝ (fun _ : Index => ℝ) i).comp contDiff_snd
  simp_rw [P_eq_coordinates]
  exact (((((coordinate 0).pow 2).neg.add ((coordinate 1).pow 2)).add
    ((coordinate 2).pow 2)).add ((coordinate 3).pow 2)).div_const 2

theorem momentum_hasFDerivAt (x : Base) (ξ : Covector) :
    HasFDerivAt (P x)
      ((2 : ℝ)⁻¹ • (-(2 * ξ 0) • (ContinuousLinearMap.proj 0 : Covector →L[ℝ] ℝ) +
        (2 * ξ 1) • ContinuousLinearMap.proj 1 + (2 * ξ 2) • ContinuousLinearMap.proj 2 +
        (2 * ξ 3) • ContinuousLinearMap.proj 3)) ξ := by
  have derivative (i : Index) : HasFDerivAt (fun ζ : Covector => (ζ i)^2)
      ((2 * ξ i) • (ContinuousLinearMap.proj i : Covector →L[ℝ] ℝ)) ξ := by
    simpa using ((ContinuousLinearMap.proj i : Covector →L[ℝ] ℝ).hasFDerivAt (x := ξ)).pow 2
  have h := ((((derivative 0).neg.add (derivative 1)).add (derivative 2)).add (derivative 3)).const_mul
    ((2 : ℝ)⁻¹)
  convert h using 1
  · ext ζ
    rw [P_eq_coordinates]
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  · ext v
    simp only [smul_apply, add_apply,
      neg_apply, smul_eq_mul]
    ring

theorem momentumPartial_P (i : Index) (x : Base) (ξ : Covector) :
    momentumPartial i P x ξ = raiseCovector NullScreen.minkowskiInverse ξ i := by
  unfold momentumPartial
  rw [(momentum_hasFDerivAt x ξ).fderiv]
  fin_cases i <;> simp [momentumBasis, raiseCovector, NullScreen.minkowskiInverse,
    ContinuousLinearMap.proj_apply]

theorem basePartial_P (i : Index) (x : Base) (ξ : Covector) : basePartial i P x ξ = 0 := by
  simp [basePartial, P]

theorem canonicalHamilton_eq_flatHamilton (a : Base → Covector → ℝ) (x : Base) (ξ : Covector) :
    canonicalHamilton a x ξ = flatHamilton a x ξ := by
  unfold canonicalHamilton
  simp_rw [momentumPartial_P, basePartial_P, zero_mul, sub_zero]
  rfl

theorem separatedSymbol_joint_smooth (φ : Base → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiffOn ℝ ∞ (fun p : Base × Covector => separatedTest φ p.1 p.2) {p | p.2 ≠ 0} :=
  separatedTest_smooth φ hφ

theorem separatedSymbol_positive_one_homogeneous (φ : Base → ℝ) (x : Base)
    (r : ℝ) (_hr : 0 < r) (ξ : Covector) :
    separatedTest φ x (r • ξ) = r * separatedTest φ x ξ :=
  separatedTest_homogeneous φ x r ξ

theorem separatedSymbol_compact_base_support (φ : Base → ℝ) (hc : HasCompactSupport φ) :
    ∃ K : Set Base, IsCompact K ∧ ∀ x ∉ K, ∀ ξ : Covector, separatedTest φ x ξ = 0 :=
  ⟨tsupport φ, hc, fun x hx ξ => separatedTest_zero_outside_base_support φ x hx ξ⟩

theorem canonicalHamilton_separated_null (φ : Base → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (x : Base) (ξ : Covector) (hξ : ξ ≠ 0)
    (hn : symbolNorm NullScreen.minkowskiInverse ξ = 0) :
    canonicalHamilton (separatedTest φ) x ξ =
      ξ 1 * ξ 2 * D 0 φ x + ∑ j : Fin 3, ξ j.succ * oddAngular ξ * D j.succ φ x := by
  rw [canonicalHamilton_eq_flatHamilton]
  exact flatHamilton_separated_null φ (hφ.differentiable (by simp)) x ξ hξ hn

theorem canonicalHamilton_spatial_error_bound (φ : Base → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (x : Base) (ξ : Covector) (hξ : ξ ≠ 0)
    (hn : symbolNorm NullScreen.minkowskiInverse ξ = 0) :
    |canonicalHamilton (separatedTest φ) x ξ - ξ 1 * ξ 2 * D 0 φ x| ≤
      (ξ 0)^2 * ∑ j : Fin 3, |D j.succ φ x| := by
  rw [canonicalHamilton_eq_flatHamilton]
  exact flatHamilton_spatial_error_bound φ (hφ.differentiable (by simp)) x ξ hξ hn

end AnalysisFormalization.RotatingNullMoments.CanonicalHamilton
