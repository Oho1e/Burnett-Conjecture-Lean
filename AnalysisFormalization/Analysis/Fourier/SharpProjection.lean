module

public import AnalysisFormalization.Analysis.Fourier.Projection

@[expose] public section

/-! # Orthogonal Fourier projections onto measurable frequency sets -/

noncomputable section

namespace AnalysisFormalization.Fourier

open MeasureTheory Filter Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def sharpSymbol (S : Set V) (hS : MeasurableSet S) : BoundedSymbol V where
  toFun := S.indicator (fun _ => 1)
  measurable := aestronglyMeasurable_const.indicator hS
  bound := 1
  bound_nonneg := zero_le_one
  norm_le ξ := by
    by_cases hx : ξ ∈ S <;> simp [hx]

theorem sharpSymbol_apply_mem {S : Set V} (hS : MeasurableSet S) {ξ : V} (hξ : ξ ∈ S) :
    sharpSymbol S hS ξ = 1 :=
  Set.indicator_of_mem hξ (fun _ => (1 : ℂ))

theorem sharpSymbol_apply_notMem {S : Set V} (hS : MeasurableSet S) {ξ : V} (hξ : ξ ∉ S) :
    sharpSymbol S hS ξ = 0 :=
  Set.indicator_of_notMem hξ (fun _ => (1 : ℂ))

private theorem sharp_spectral_ae {S : Set V} (hS : MeasurableSet S) (u : ComplexL2 V) :
    (symbolL2 (sharpSymbol S hS) u : V → ℂ) =ᵐ[volume] S.indicator (u : V → ℂ) := by
  filter_upwards [symbolL2_ae (sharpSymbol S hS) u] with ξ hξ
  by_cases inside : ξ ∈ S
  · rw [hξ, sharpSymbol_apply_mem hS inside, one_mul, Set.indicator_of_mem inside]
  · rw [hξ, sharpSymbol_apply_notMem hS inside, zero_mul, Set.indicator_of_notMem inside]

theorem sharp_spectral_idempotent {S : Set V} (hS : MeasurableSet S) (u : ComplexL2 V) :
    symbolL2 (sharpSymbol S hS) (symbolL2 (sharpSymbol S hS) u) =
      symbolL2 (sharpSymbol S hS) u := by
  apply Lp.ext
  filter_upwards [sharp_spectral_ae hS (symbolL2 (sharpSymbol S hS) u),
    sharp_spectral_ae hS u] with ξ outer inner
  rw [outer]
  by_cases inside : ξ ∈ S
  · rw [Set.indicator_of_mem inside]
  · rw [Set.indicator_of_notMem inside, inner, Set.indicator_of_notMem inside]

theorem sharp_spectral_orthogonal {S : Set V} (hS : MeasurableSet S) (u v : ComplexL2 V) :
    inner ℂ (u - symbolL2 (sharpSymbol S hS) u) (symbolL2 (sharpSymbol S hS) v) = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_sub u (symbolL2 (sharpSymbol S hS) u),
    sharp_spectral_ae hS u, sharp_spectral_ae hS v] with ξ hsub hu hv
  rw [hsub]
  simp only [Pi.sub_apply, Pi.zero_apply, hu, hv]
  by_cases inside : ξ ∈ S
  · simp [Set.indicator_of_mem inside]
  · simp [Set.indicator_of_notMem inside]

/-- The projection obtained by retaining a measurable frequency set. -/
def sharpFourierProjection (S : Set V) (hS : MeasurableSet S) :
    ComplexL2 V →L[ℂ] ComplexL2 V := fourierMultiplier (sharpSymbol S hS)

theorem sharpFourierProjection_idempotent {S : Set V} (hS : MeasurableSet S) (u : ComplexL2 V) :
    sharpFourierProjection S hS (sharpFourierProjection S hS u) = sharpFourierProjection S hS u := by
  apply (fourierL2Equiv (V := V)).injective
  simpa only [sharpFourierProjection, fourier_fourierMultiplier] using
    sharp_spectral_idempotent hS (fourierL2Equiv u)

theorem sharpFourierProjection_orthogonal {S : Set V} (hS : MeasurableSet S) (u v : ComplexL2 V) :
    inner ℂ (u - sharpFourierProjection S hS u) (sharpFourierProjection S hS v) = 0 := by
  rw [← fourierL2Equiv.inner_map_map]
  simpa only [map_sub, sharpFourierProjection, fourier_fourierMultiplier] using
    sharp_spectral_orthogonal hS (fourierL2Equiv u) (fourierL2Equiv v)

theorem symbolL2_congr_ae (m n : BoundedSymbol V) (h : (m : V → ℂ) =ᵐ[volume] n)
    (u : ComplexL2 V) : symbolL2 m u = symbolL2 n u := by
  apply Lp.ext
  exact (symbolL2_ae m u).trans ((h.mul Filter.EventuallyEq.rfl).trans (symbolL2_ae n u).symm)

theorem fourierMultiplier_congr_ae (m n : BoundedSymbol V)
    (h : (m : V → ℂ) =ᵐ[volume] n) : fourierMultiplier m = fourierMultiplier n := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [fourierMultiplier_apply, symbolL2_congr_ae m n h]

end AnalysisFormalization.Fourier
