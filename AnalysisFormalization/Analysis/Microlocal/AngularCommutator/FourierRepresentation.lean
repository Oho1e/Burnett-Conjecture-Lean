module

public import AnalysisFormalization.Analysis.Microlocal.AngularCommutator.FrequencyKernel
public import AnalysisFormalization.Analysis.Fourier.Projection
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

/-! # The integral representation of the L² angular commutator -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Microlocal.AngularCommutator

open MeasureTheory AnalysisFormalization.Fourier
open scoped FourierTransform ContDiff ComplexConjugate ENNReal RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private theorem real_test_pairing (q : V → ℝ) (ψ : SchwartzMap V ℂ) (hψ : ∀ x, ψ x = (q x : ℂ)) (g : ComplexL2 V) :
    (∫ x, q x • g x) = inner ℂ (ψ.toLp 2 volume) g := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ψ.coeFn_toLp 2 volume] with x hx
  rw [RCLike.inner_apply', hx, hψ, Complex.conj_ofReal, Complex.real_smul]

private theorem inner_integral_of_representatives (p : ComplexL2 V) (f ψ w : V → ℂ)
    (hf : MemLp f 2 (volume : Measure V)) (hp : (p : V → ℂ) =ᵐ[volume] w) (hw : ∀ x, conj (w x) = ψ x) :
    inner ℂ p (hf.toLp f) = ∫ x, f x * ψ x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hp, hf.coeFn_toLp] with x hx hy
  rw [RCLike.inner_apply, hx, hy, hw]

theorem fourierL2Equiv_eq_fourier_ae_of_integrable (f : V → ℂ)
    (h1 : Integrable f (volume : Measure V)) (h2 : MemLp f 2 (volume : Measure V)) :
    (fourierL2Equiv (h2.toLp f) : V → ℂ) =ᵐ[volume] 𝓕 f := by
  let T := fourierL2Equiv (V := V)
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous (L := innerₗ V)
    Real.continuous_fourierChar continuous_inner h1
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp (T (h2.toLp f))).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro q hqs hqc
  let ψ : SchwartzMap V ℂ := (hqc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hqs)
  have real_ψ (x : V) : ψ x = (q x : ℂ) := rfl
  have conjugate (x : V) : conj (𝓕⁻ (ψ : V → ℂ) x) = 𝓕 (ψ : V → ℂ) x := by
    have original := fourier_conj_eq_conj_inverse (ψ : V → ℂ) x
    have real : (fun y => conj (ψ y)) = (ψ : V → ℂ) := funext fun y => by rw [real_ψ, Complex.conj_ofReal]
    rwa [real, eq_comm] at original
  have isometry := T.inner_map_map (T.symm (ψ.toLp 2 volume)) (h2.toLp f)
  rw [T.apply_symm_apply] at isometry
  calc
    _ = inner ℂ (ψ.toLp 2 volume) (T (h2.toLp f)) := real_test_pairing q ψ real_ψ _
    _ = inner ℂ (T.symm (ψ.toLp 2 volume)) (h2.toLp f) := isometry
    _ = ∫ x, f x * 𝓕 (ψ : V → ℂ) x :=
      inner_integral_of_representatives _ f _ _ h2 (fourierL2Equiv_symm_schwartz_ae ψ) conjugate
    _ = ∫ x, 𝓕 f x * ψ x := (fourier_integral_pairing f (ψ : V → ℂ) h1 ψ.integrable).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x => by
      change 𝓕 f x * ψ x = q x • 𝓕 f x
      rw [real_ψ, Complex.real_smul, mul_comm])

theorem fourierL2Equiv_symm_eq_inverse_ae_of_integrable (f : V → ℂ)
    (h1 : Integrable f (volume : Measure V)) (h2 : MemLp f 2 (volume : Measure V)) :
    (fourierL2Equiv.symm (h2.toLp f) : V → ℂ) =ᵐ[volume] 𝓕⁻ f := by
  let T := fourierL2Equiv (V := V)
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous (L := innerₗ V)
    Real.continuous_fourierChar continuous_inner h1
  have continuous_inverse : Continuous (𝓕⁻ f) := by
    rw [show 𝓕⁻ f = (𝓕 f) ∘ (fun x : V => -x) from funext (Real.fourierInv_eq_fourier_neg f)]
    exact hc.comp continuous_neg
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp (T.symm (h2.toLp f))).locallyIntegrable (by norm_num))
    continuous_inverse.locallyIntegrable
  intro q hqs hqc
  let ψ : SchwartzMap V ℂ := (hqc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hqs)
  have real_ψ (x : V) : ψ x = (q x : ℂ) := rfl
  have conjugate_test (x : V) : conj (ψ x) = ψ x := by rw [real_ψ, Complex.conj_ofReal]
  have conjugate_fourier (x : V) : conj (𝓕 (ψ : V → ℂ) x) = 𝓕⁻ (ψ : V → ℂ) x := by
    have original := fourier_conj_eq_conj_inverse (ψ : V → ℂ) x
    simp only [conjugate_test] at original
    rw [original, Complex.conj_conj]
  have integrable_conj : Integrable (fun x => conj (f x)) (volume : Measure V) := by
    refine h1.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable h1.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Complex.norm_conj]
  have conjugate_input (x : V) : conj (𝓕 (fun y => conj (f y)) x) = 𝓕⁻ f x := by
    rw [fourier_conj_eq_conj_inverse, Complex.conj_conj]
  have inverse_pairing := congrArg conj (fourier_integral_pairing (fun x => conj (f x)) (ψ : V → ℂ) integrable_conj ψ.integrable)
  simp only [← integral_conj, map_mul, conjugate_input, conjugate_test, Complex.conj_conj, conjugate_fourier] at inverse_pairing
  have isometry := (T.inner_map_map (ψ.toLp 2 volume) (T.symm (h2.toLp f))).symm
  rw [T.apply_symm_apply] at isometry
  calc
    _ = inner ℂ (ψ.toLp 2 volume) (T.symm (h2.toLp f)) := real_test_pairing q ψ real_ψ _
    _ = inner ℂ (T (ψ.toLp 2 volume)) (h2.toLp f) := isometry
    _ = ∫ x, f x * 𝓕⁻ (ψ : V → ℂ) x :=
      inner_integral_of_representatives _ f _ _ h2 (fourierL2Equiv_schwartz_ae ψ) conjugate_fourier
    _ = ∫ x, 𝓕⁻ f x * ψ x := inverse_pairing.symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x => by
      change 𝓕⁻ f x * ψ x = q x • 𝓕⁻ f x
      rw [real_ψ, Complex.real_smul, mul_comm])

def cutoffCommutator (m χ : BoundedSymbol V) : ComplexL2 V →L[ℂ] ComplexL2 V :=
  (fourierMultiplier m).comp (symbolCLM χ) - (symbolCLM χ).comp (fourierMultiplier m)

private theorem fourierL2_cutoff_inverse_ae (χ : BoundedSymbol V) (hχ : Integrable (χ : V → ℂ) (volume : Measure V))
    (F : V → ℂ) (hF1 : Integrable F (volume : Measure V)) (hF2 : MemLp F 2 (volume : Measure V)) :
    (fourierL2Equiv (symbolL2 χ (fourierL2Equiv.symm (hF2.toLp F))) : V → ℂ)
      =ᵐ[volume] 𝓕 (fun x => χ x * (𝓕⁻ F) x) := by
  let u := fourierL2Equiv.symm (hF2.toLp F)
  let v := symbolL2 χ u
  have spectral : (u : V → ℂ) =ᵐ[volume] 𝓕⁻ F := fourierL2Equiv_symm_eq_inverse_ae_of_integrable F hF1 hF2
  have physical : (v : V → ℂ) =ᵐ[volume] (fun x => χ x * 𝓕⁻ F x) := by
    filter_upwards [symbolL2_ae χ u, spectral] with x hx hu
    rw [hx, hu]
  have mem := (Lp.memLp v).ae_eq physical
  have integrable : Integrable (fun x => χ x * 𝓕⁻ F x) (volume : Measure V) := by
    have bound (x : V) : ‖𝓕⁻ F x‖ ≤ ∫ y, ‖F y‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (-innerₗ V) F x
    exact hχ.mul_bdd ((Lp.aestronglyMeasurable u).congr spectral) (Filter.Eventually.of_forall bound)
  have same : v = mem.toLp (fun x => χ x * 𝓕⁻ F x) := Lp.ext (physical.trans mem.coeFn_toLp.symm)
  change (fourierL2Equiv v : V → ℂ) =ᵐ[volume] _
  rw [same]
  exact fourierL2Equiv_eq_fourier_ae_of_integrable _ integrable mem

theorem fourierL2_cutoffCommutator_eq_kernel_ae (m χ : BoundedSymbol V) (hsχ : ContDiff ℝ ∞ (χ : V → ℂ))
    (hcχ : HasCompactSupport (χ : V → ℂ)) (hm : Measurable (m : V → ℂ))
    (F : V → ℂ) (hF1 : Integrable F (volume : Measure V)) (hF2 : MemLp F 2 (volume : Measure V)) :
    (fourierL2Equiv (cutoffCommutator m χ (fourierL2Equiv.symm (hF2.toLp F))) : V → ℂ)
      =ᵐ[volume] (fun x => ∫ y, ((m x - m y) * (𝓕 (χ : V → ℂ)) (x - y)) * F y) := by
  let u := fourierL2Equiv.symm (hF2.toLp F)
  let v := symbolL2 m (hF2.toLp F)
  have mult : (v : V → ℂ) =ᵐ[volume] (fun x => m x * F x) := by
    filter_upwards [symbolL2_ae m (hF2.toLp F), hF2.coeFn_toLp] with x hx hy
    rw [hx, hy]
  have mem := (Lp.memLp v).ae_eq mult
  have integrable := hF1.bdd_mul m.measurable (Filter.Eventually.of_forall m.norm_le)
  have cutoff_integrable : Integrable (χ : V → ℂ) (volume : Measure V) := (hcχ.toSchwartzMap hsχ).integrable
  have multiplier_input : fourierMultiplier m u = fourierL2Equiv.symm (mem.toLp (fun x => m x * F x)) := by
    rw [fourierMultiplier_apply]
    change fourierL2Equiv.symm (symbolL2 m (fourierL2Equiv (fourierL2Equiv.symm (hF2.toLp F)))) = _
    rw [fourierL2Equiv.apply_symm_apply]
    exact congrArg fourierL2Equiv.symm (Lp.ext (mult.trans mem.coeFn_toLp.symm))
  change (fourierL2Equiv (fourierMultiplier m (symbolL2 χ u) - symbolL2 χ (fourierMultiplier m u)) : V → ℂ) =ᵐ[volume] _
  rw [map_sub, fourier_fourierMultiplier, multiplier_input]
  let a := symbolL2 m (fourierL2Equiv (symbolL2 χ u))
  let b := fourierL2Equiv (symbolL2 χ (fourierL2Equiv.symm (mem.toLp (fun x => m x * F x))))
  filter_upwards [Lp.coeFn_sub a b, symbolL2_ae m (fourierL2Equiv (symbolL2 χ u)),
    fourierL2_cutoff_inverse_ae χ cutoff_integrable F hF1 hF2,
    fourierL2_cutoff_inverse_ae χ cutoff_integrable (fun x => m x * F x) integrable mem] with x hsub ha hχF hχmF
  rw [hsub]
  change a x - b x = _
  rw [ha, hχF, hχmF]
  exact fourier_commutator_eq_kernel m χ F hm m.bound m.norm_le hsχ hcχ hF1 x

end AnalysisFormalization.Microlocal.AngularCommutator
