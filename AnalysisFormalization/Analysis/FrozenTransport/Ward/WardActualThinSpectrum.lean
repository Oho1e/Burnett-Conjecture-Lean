module

public import AnalysisFormalization.Analysis.FrozenTransport.Ward.ActualWardPhaseSchwartz
public import AnalysisFormalization.Analysis.FrozenTransport.Ward.WardThinScreenAnnihilation

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 12500000
noncomputable section

namespace AnalysisFormalization.C02

open Matrix AnalysisFormalization.Fourier AnalysisFormalization.RicciSymbol AnalysisFormalization.V06 AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.P01 (ComplexComponents ProjectionSchwartzMatrix projectionFullSchwartz
  projectionFullSchwartz_radianFourier regularizedComplexGaugeProjection_apply regularizedGaugeProjectionSymbol
  principalGaugeProjectionMatrix gaugeProjectionSymbol_scale gaugeProjectionInfrared)
open AnalysisFormalization.Microlocal.PhysicalDensity (OrderedPair)
open scoped Matrix FourierTransform

private theorem matrixSchwartzOutput_fourier {J : Type*} (T : ClassicalMatrixMultiplier J)
    (hT : ∀ k i, Function.HasTemperateGrowth (T.full k i : E → ℂ))
    (z : ProjectionSchwartzMatrix) (k : J) (ξ : E) :
    𝓕 (T.schwartzOutput hT z k : E → ℂ) ξ =
      ∑ j : OrderedPair, T.full k j ξ * 𝓕 (z j.1 j.2 : E → ℂ) ξ := by
  let e : SchwartzMap E ℂ →+ ℂ :=
    { toFun := fun v => (SchwartzMap.fourierTransformCLM ℂ v) ξ
      map_zero' := by simp only [map_zero, zero_apply]
      map_add' := fun _ _ => by simp only [map_add, add_apply] }
  change e (∑ j : OrderedPair, transportSchwartzMultiplier (T.full k j) (hT k j) (z j.1 j.2)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact transportSchwartzMultiplier_fourier _ _ _ _

private theorem wardProjectedRadianSpectrum_eq_row (z : ProjectionSchwartzMatrix) (j : OrderedPair) (ξ : E) :
    radianFourier (projectionFullSchwartz z j.1 j.2) ξ = (gaugeProjectionInfrared ‖ξ‖ : ℂ) *
      ∑ i : OrderedPair, principalGaugeProjectionMatrix ξ j i * radianFourier (z i.1 i.2) ξ := by
  let H : ComplexComponents := fun a b => radianFourier (z a b) ξ
  have fourier : radianFourier (projectionFullSchwartz z j.1 j.2) ξ =
      P01.regularizedComplexGaugeProjection ξ H j.1 j.2 :=
    projectionFullSchwartz_radianFourier z j.1 j.2 ξ
  rw [fourier, regularizedComplexGaugeProjection_apply ξ H j.1 j.2]
  simp only [H, regularizedGaugeProjectionSymbol, Complex.ofReal_mul, principalGaugeProjectionMatrix,
    Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- The actual thin-screen Schwartz Fourier field, with both lower indices
retained in the original receiving coordinates. -/
def wardActualThinSpectrum (m : Tensor2) (wi wo : ℝ) (hm : WideScreenFrequencySmooth wi wo m)
    {η : ℝ} (hη : 0 < η) (i o : ℝ) (z : ProjectionSchwartzMatrix) (ξ : E) : ComplexComponents :=
  fun a b => radianFourier (actualThinSchwartzField m wi wo hm hη i o z (a,b)) ξ

/-- Exact column expansion of the actual thin screen composed with the
same full infrared-regularized projected Schwartz field. -/
theorem wardActualThinSpectrum_eq_sum (m : Tensor2) (wi wo : ℝ) (hm : WideScreenFrequencySmooth wi wo m)
    {η : ℝ} (hη : 0 < η) (i o : ℝ) (z : ProjectionSchwartzMatrix) (ξ : E) (k : OrderedPair) :
    let S := thinScreenAngular m wi wo hm hη i o
    wardActualThinSpectrum m wi wo hm hη i o z ξ k.1 k.2 = ∑ j : OrderedPair,
      (S.matrix ξ k j : ℂ) * radianFourier (projectionFullSchwartz z j.1 j.2) ξ := by
  intro S
  let T := S.afterOriginalProjection
  let ζ := tau⁻¹ • ξ
  let χ := (gaugeProjectionInfrared ‖ξ‖ : ℂ)
  let R := principalGaugeProjectionMatrix ξ
  let u (b : OrderedPair) := radianFourier (z b.1 b.2) ξ
  let a (b : OrderedPair) := (S.matrix ξ k b : ℂ)
  have ht : 0 < tau := mul_pos (by norm_num) Real.pi_pos
  have hζ : tau • ζ = ξ := by change tau • (tau⁻¹ • ξ) = ξ; rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hV : wardActualThinSpectrum m wi wo hm hη i o z ξ k.1 k.2 =
      ∑ b : OrderedPair, T.full k b ζ * u b := by
    change radianFourier (actualThinSchwartzField m wi wo hm hη i o z k) ξ = _
    have hToMathlib : radianFourier (actualThinSchwartzField m wi wo hm hη i o z k) ξ =
        𝓕 (actualThinSchwartzField m wi wo hm hη i o z k : E → ℂ) ζ := by
      rw [← hζ, radianFourier_scaled]
    rw [hToMathlib]
    have hT : ∀ m j, Function.HasTemperateGrowth (T.full m j : E → ℂ) :=
      S.afterOriginalProjection_full_hasTemperateGrowth (thinScreenAngular_even m wi wo hm hη i o)
    change 𝓕 (T.schwartzOutput hT z k : E → ℂ) ζ = _
    rw [matrixSchwartzOutput_fourier T hT z k ζ]
    apply Finset.sum_congr rfl
    intro b _
    have hu : 𝓕 (z b.1 b.2 : E → ℂ) ζ = u b := by
      change _ = radianFourier (z b.1 b.2) ξ
      rw [← hζ, radianFourier_scaled]
    rw [hu]
  have hS : S.complex ζ = S.complex ξ := by
    rw [← hζ]
    ext b c
    change (S.matrix ζ b c : ℂ) = (S.matrix (tau • ζ) b c : ℂ)
    rw [S.degree tau ht]
  have hR : principalGaugeProjectionMatrix ζ = R := by
    unfold R
    rw [← hζ]
    ext b c
    simp only [principalGaugeProjectionMatrix, gaugeProjectionSymbol_scale _ _ _ _ tau ht]
  have hFull (b : OrderedPair) : T.full k b ζ = χ * ∑ j : OrderedPair, a j * R j b := by
    change S.afterOriginalProjection.full k b ζ = _
    rw [S.afterOriginalProjection_full, hζ]
    change χ * (S.complex ζ * principalGaugeProjectionMatrix ζ) k b = _
    rw [hS, hR, Matrix.mul_apply]
    rfl
  rw [hV]
  simp only [hFull, wardProjectedRadianSpectrum_eq_row]
  change (∑ b, (χ * ∑ j, a j * R j b) * u b) = ∑ j, a j * (χ * ∑ b, R j b * u b)
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro b _
  ring

end AnalysisFormalization.C02
