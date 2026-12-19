module

public import AnalysisFormalization.Analysis.Fourier.L2Extension

@[expose] public section

/-! # Bounded multipliers on complex L² -/

noncomputable section

namespace AnalysisFormalization.Fourier

open MeasureTheory Filter
open scoped FourierTransform Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- A bounded measurable frequency symbol and its pointwise bound. -/
structure BoundedSymbol (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] where
  toFun : V → ℂ
  measurable : AEStronglyMeasurable toFun volume
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  norm_le : ∀ ξ, ‖toFun ξ‖ ≤ bound

instance : CoeFun (BoundedSymbol V) (fun _ => V → ℂ) := ⟨BoundedSymbol.toFun⟩

private theorem symbol_mul_norm_le (m : BoundedSymbol V) (ξ : V) (z : ℂ) :
    ‖m ξ * z‖ ≤ m.bound * ‖z‖ := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (m.norm_le ξ) (norm_nonneg z)

theorem symbol_product_memLp (m : BoundedSymbol V) (u : ComplexL2 V) :
    MemLp (fun ξ => m ξ * u ξ) 2 (volume : Measure V) :=
  (Lp.memLp u).of_le_mul (c := m.bound) (m.measurable.mul (Lp.aestronglyMeasurable u))
    (Eventually.of_forall fun ξ => symbol_mul_norm_le m ξ (u ξ))

def symbolL2 (m : BoundedSymbol V) (u : ComplexL2 V) : ComplexL2 V :=
  (symbol_product_memLp m u).toLp (fun ξ => m ξ * u ξ)

theorem symbolL2_ae (m : BoundedSymbol V) (u : ComplexL2 V) :
    (symbolL2 m u : V → ℂ) =ᵐ[volume] (fun ξ => m ξ * u ξ) :=
  (symbol_product_memLp m u).coeFn_toLp

def symbolLinear (m : BoundedSymbol V) : ComplexL2 V →ₗ[ℂ] ComplexL2 V where
  toFun := symbolL2 m
  map_add' u v := by
    apply Lp.ext
    filter_upwards [symbolL2_ae m (u + v), symbolL2_ae m u, symbolL2_ae m v,
      Lp.coeFn_add u v, Lp.coeFn_add (symbolL2 m u) (symbolL2 m v)] with ξ ha hu hv huv hout
    simp only [ha, hout, Pi.add_apply, hu, hv, huv, mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [symbolL2_ae m (c • u), symbolL2_ae m u, Lp.coeFn_smul c u,
      Lp.coeFn_smul c (symbolL2 m u)] with ξ ha hu hcu hout
    simp only [RingHom.id_apply, ha, hout, Pi.smul_apply, hu, hcu, smul_eq_mul]
    ring

theorem symbolL2_norm_le (m : BoundedSymbol V) (u : ComplexL2 V) :
    ‖symbolL2 m u‖ ≤ m.bound * ‖u‖ := by
  simpa only [symbolL2, Lp.toLp_coeFn] using
    norm_toLp_le_of_norm_le (symbol_product_memLp m u) (Lp.memLp u)
      m.bound_nonneg (fun ξ => symbol_mul_norm_le m ξ (u ξ))

def symbolCLM (m : BoundedSymbol V) : ComplexL2 V →L[ℂ] ComplexL2 V :=
  (symbolLinear m).mkContinuous m.bound (symbolL2_norm_le m)

/-- Conjugate multiplication by the symbol with the L² Fourier isometry. -/
def fourierMultiplier (m : BoundedSymbol V) : ComplexL2 V →L[ℂ] ComplexL2 V :=
  fourierL2Equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((symbolCLM m).comp fourierL2Equiv.toContinuousLinearEquiv.toContinuousLinearMap)

theorem fourierMultiplier_apply (m : BoundedSymbol V) (u : ComplexL2 V) :
    fourierMultiplier m u = fourierL2Equiv.symm (symbolL2 m (fourierL2Equiv u)) := rfl

theorem fourier_fourierMultiplier (m : BoundedSymbol V) (u : ComplexL2 V) :
    fourierL2Equiv (fourierMultiplier m u) = symbolL2 m (fourierL2Equiv u) :=
  fourierL2Equiv.apply_symm_apply _

theorem fourierMultiplier_norm_le (m : BoundedSymbol V) (u : ComplexL2 V) :
    ‖fourierMultiplier m u‖ ≤ m.bound * ‖u‖ := by
  rw [fourierMultiplier_apply, LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using symbolL2_norm_le m (fourierL2Equiv u)

theorem l2_norm_sq_integral (u : ComplexL2 V) : ‖u‖^2 = ∫ ξ, ‖u ξ‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem symbolL2_norm_sq_le_restrict (m : BoundedSymbol V) {S : Set V}
    (hS : MeasurableSet S) (hmS : ∀ ξ, ξ ∉ S → m ξ = 0) (u : ComplexL2 V) :
    ‖symbolL2 m u‖^2 ≤ m.bound^2 * ∫ ξ in S, ‖u ξ‖^2 := by
  let product (ξ : V) := m ξ * u ξ
  have uEnergy : Integrable (fun ξ => ‖u ξ‖^2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have productEnergy : Integrable (fun ξ => ‖product ξ‖^2) volume :=
    (memLp_two_iff_integrable_sq_norm (symbol_product_memLp m u).aestronglyMeasurable).mp
      (symbol_product_memLp m u)
  have energy_eq : (∫ ξ, ‖symbolL2 m u ξ‖^2) = ∫ ξ, ‖product ξ‖^2 :=
    integral_congr_ae ((symbolL2_ae m u).fun_comp (fun z => ‖z‖^2))
  rw [l2_norm_sq_integral, energy_eq, ← integral_const_mul, ← integral_indicator hS]
  apply integral_mono productEnergy ((uEnergy.const_mul _).indicator hS)
  intro ξ
  by_cases hx : ξ ∈ S
  · rw [Set.indicator_of_mem hx]
    change ‖m ξ * u ξ‖^2 ≤ m.bound^2 * ‖u ξ‖^2
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg m.bound_nonneg (norm_nonneg _))).mpr
      (symbol_mul_norm_le m ξ (u ξ))
  · simp [Set.indicator_of_notMem hx, product, hmS ξ hx]

theorem fourierMultiplier_schwartz_norm_sq_le (m : BoundedSymbol V) {S : Set V}
    (hS : MeasurableSet S) (hmS : ∀ ξ, ξ ∉ S → m ξ = 0) (f : SchwartzMap V ℂ) :
    ‖fourierMultiplier m (f.toLp 2 volume)‖^2 ≤
      m.bound^2 * ∫ ξ in S, ‖𝓕 (f : V → ℂ) ξ‖^2 := by
  rw [fourierMultiplier_apply, LinearIsometryEquiv.norm_map]
  have energy_eq : (∫ ξ in S, ‖fourierL2Equiv (f.toLp 2 volume) ξ‖^2) =
      ∫ ξ in S, ‖𝓕 (f : V → ℂ) ξ‖^2 :=
    integral_congr_ae ((fourierL2Equiv_schwartz_ae f).restrict.fun_comp (fun z => ‖z‖^2))
  rw [← energy_eq]
  exact symbolL2_norm_sq_le_restrict m hS hmS (fourierL2Equiv (f.toLp 2 volume))

/-- A bounded symbol supported in a region of vanishing Fourier energy gives a vanishing multiplier. -/
theorem fourierMultiplier_schwartz_tendsto_zero (m : BoundedSymbol V) {S : Set V}
    (hS : MeasurableSet S) (hmS : ∀ ξ, ξ ∉ S → m ξ = 0)
    (f : ℕ → SchwartzMap V ℂ)
    (hf : Tendsto (fun n => ∫ ξ in S, ‖𝓕 (f n : V → ℂ) ξ‖^2) atTop (𝓝 0)) :
    Tendsto (fun n => fourierMultiplier m ((f n).toLp 2 volume)) atTop (𝓝 0) := by
  have boundLimit : Tendsto (fun n => m.bound^2 * ∫ ξ in S, ‖𝓕 (f n : V → ℂ) ξ‖^2)
      atTop (𝓝 0) := by simpa only [mul_zero] using hf.const_mul (m.bound^2)
  have squares := squeeze_zero (fun n => sq_nonneg ‖fourierMultiplier m ((f n).toLp 2 volume)‖)
    (fun n => fourierMultiplier_schwartz_norm_sq_le m hS hmS (f n)) boundLimit
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using squares.sqrt

end AnalysisFormalization.Fourier
