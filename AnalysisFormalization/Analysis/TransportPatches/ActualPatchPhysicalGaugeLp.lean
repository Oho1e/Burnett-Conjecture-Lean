module

public import AnalysisFormalization.Analysis.GaugeProjection.ProjectedFiniteLp

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4400
set_option maxHeartbeats 5000000

noncomputable section

namespace AnalysisFormalization.C03

open Set MeasureTheory AnalysisFormalization.P01 AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry.ConnectionDifference
open AnalysisFormalization.A02.FrequencySplit (E tau radianFourier radianFourier_scaled)
open AnalysisFormalization.A07 (coordinateDerivative radianFourier_coordinateDerivative
  exists_fixedInfraredSchwartz_Lp_bound)
open scoped ENNReal BigOperators FourierTransform

private theorem tau_pos : 0 < tau := mul_pos (by norm_num) Real.pi_pos

private def radianEval (ξ : E) : SchwartzMap E ℂ →+ ℂ where
  toFun f := radianFourier f ξ
  map_zero' := by
    have h := radianFourier_scaled (0 : SchwartzMap E ℂ) (tau⁻¹ • ξ)
    rw [smul_smul, mul_inv_cancel₀ tau_pos.ne', one_smul] at h
    rw [h]
    change SchwartzMap.fourierTransformCLM ℂ 0 _ = _
    rw [map_zero, zero_apply]
  map_add' f g := by
    have h (u : SchwartzMap E ℂ) := radianFourier_scaled u (tau⁻¹ • ξ)
    simp only [smul_smul, mul_inv_cancel₀ tau_pos.ne', one_smul] at h
    simp only [h]
    change SchwartzMap.fourierTransformCLM ℂ (f + g) _ =
      SchwartzMap.fourierTransformCLM ℂ f _ + SchwartzMap.fourierTransformCLM ℂ g _
    rw [map_add, add_apply]

private theorem radianFourierSchwartz_injective :
    Function.Injective (fun f : SchwartzMap E ℂ => radianFourier f) := by
  intro f g h
  apply (FourierTransform.fourierCLE ℂ (SchwartzMap E ℂ)).injective
  ext ν
  change 𝓕 (f : E → ℂ) ν = 𝓕 (g : E → ℂ) ν
  rw [← radianFourier_scaled, ← radianFourier_scaled]
  exact congrFun h _

private theorem entry_eLpNorm_le_projectionMatrixLpNorm
    (p : ℝ) (w : ProjectionSchwartzMatrix) (i j : Fin 4) :
    eLpNorm (w i j : E → ℂ) (ENNReal.ofReal p) volume ≤ projectionMatrixLpNorm p w := by
  change eLpNorm (w i j : E → ℂ) (ENNReal.ofReal p) volume ≤
    eLpNorm (fun x : E => fun a b => w a b x) (ENNReal.ofReal p) volume
  refine eLpNorm_mono (w i j).continuous.aestronglyMeasurable (fun x => ?_)
  let H (a b : Fin 4) := w a b x
  exact (norm_le_pi_norm (H i) j).trans (norm_le_pi_norm H i)

/-- The actual complementary high-pass gauge field on the same original input. -/
def projectedGaugeComplement (z : ProjectionSchwartzMatrix) : ProjectionSchwartzMatrix :=
  fun i j => projectionInfraredAction (z i j) - projectionFullSchwartz z i j

theorem projectedGaugeComplement_radianFourier
    (z : ProjectionSchwartzMatrix) (i j : Index) (ξ : E) :
    radianFourier (projectedGaugeComplement z i j) ξ =
      (gaugeProjectionInfrared ‖ξ‖ : ℂ) *
        (radianFourier (z i j) ξ -
          ∑ a : Index, ∑ b : Index,
            (gaugeProjectionSymbol i j a b ξ : ℂ) * radianFourier (z a b) ξ) := by
  change radianEval ξ (projectionInfraredAction (z i j) - projectionFullSchwartz z i j) = _
  rw [map_sub]
  change radianFourier (projectionInfraredAction (z i j)) ξ -
    radianFourier (projectionFullSchwartz z i j) ξ = _
  rw [radianFourier_projectionInfraredAction, projectionFullSchwartz_radianFourier]
  change (gaugeProjectionInfrared ‖ξ‖ : ℂ) * radianFourier (z i j) ξ -
    regularizedComplexGaugeProjection ξ (Matrix.of fun a b => radianFourier (z a b) ξ) i j = _
  rw [regularizedComplexGaugeProjection_apply]
  simp only [regularizedGaugeProjectionSymbol, Complex.ofReal_mul, mul_sub, Finset.mul_sum, mul_assoc,
    Matrix.of_apply]

private theorem coordinateDerivative_projectionInfraredAction (a : Index) (f : SchwartzMap E ℂ) :
    coordinateDerivative a (projectionInfraredAction f) =
      projectionInfraredAction (coordinateDerivative a f) := by
  apply radianFourierSchwartz_injective
  funext ξ
  change radianFourier (coordinateDerivative a (projectionInfraredAction f)) ξ =
    radianFourier (projectionInfraredAction (coordinateDerivative a f)) ξ
  rw [radianFourier_coordinateDerivative, radianFourier_projectionInfraredAction,
    radianFourier_projectionInfraredAction, radianFourier_coordinateDerivative]
  ring

theorem projectionMatrixDerivative_projectedGaugeComplement
    (a : Index) (z : ProjectionSchwartzMatrix) :
    projectionMatrixDerivative a (projectedGaugeComplement z) =
      projectedGaugeComplement (projectionMatrixDerivative a z) := by
  funext i j
  change coordinateDerivative a (projectionInfraredAction (z i j) - projectionFullSchwartz z i j) = _
  rw [show coordinateDerivative a (projectionInfraredAction (z i j) - projectionFullSchwartz z i j) =
      coordinateDerivative a (projectionInfraredAction (z i j)) -
        coordinateDerivative a (projectionFullSchwartz z i j) from
    (LineDeriv.lineDerivOpCLM ℂ (SchwartzMap E ℂ) (EuclideanSpace.single a (1 : ℝ))).map_sub _ _,
    coordinateDerivative_projectionInfraredAction]
  change projectionInfraredAction (coordinateDerivative a (z i j)) -
    projectionMatrixDerivative a (projectionFullSchwartz z) i j = _
  rw [← projectionFullSchwartz_coordinateDerivative]
  rfl

/-- A common finite-exponent bound for each actual physical and gauge
entry and their coordinate derivatives. The operator preserves projection tails. -/
theorem exists_projectionPhysicalGauge_entryLp_bounds (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ z : ProjectionSchwartzMatrix, ∀ i j : Index,
        (eLpNorm (projectionFullSchwartz z i j : E → ℂ) (ENNReal.ofReal p) volume ≤
          C * projectionMatrixLpNorm p z ∧
        eLpNorm (projectedGaugeComplement z i j : E → ℂ) (ENNReal.ofReal p) volume ≤
          C * projectionMatrixLpNorm p z) ∧
        ∀ a : Index,
          eLpNorm (projectionMatrixDerivative a (projectionFullSchwartz z) i j : E → ℂ)
            (ENNReal.ofReal p) volume ≤ C * projectionMatrixLpNorm p (projectionMatrixDerivative a z) ∧
          eLpNorm (projectionMatrixDerivative a (projectedGaugeComplement z) i j : E → ℂ)
            (ENNReal.ofReal p) volume ≤ C * projectionMatrixLpNorm p (projectionMatrixDerivative a z) := by
  obtain ⟨H, hH, hHigh⟩ := exists_fixedInfraredSchwartz_Lp_bound gaugeProjectionInfrared
    gaugeProjectionInfrared_contDiff 1 2 zero_lt_one
    (fun _ hs => gaugeProjectionInfrared_zero hs) (fun _ hs => gaugeProjectionInfrared_one hs) p hp
  obtain ⟨P, hP, hPhysical⟩ := exists_projectionFullSchwartz_finiteLp_bounds p hp
  have hp₁ : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  have hPair (z : ProjectionSchwartzMatrix) (i j : Index) :
      eLpNorm (projectionFullSchwartz z i j : E → ℂ) (ENNReal.ofReal p) volume ≤
        (H + P) * projectionMatrixLpNorm p z ∧
      eLpNorm (projectedGaugeComplement z i j : E → ℂ) (ENNReal.ofReal p) volume ≤
        (H + P) * projectionMatrixLpNorm p z := by
    have hPhys := (entry_eLpNorm_le_projectionMatrixLpNorm p (projectionFullSchwartz z) i j).trans
      (hPhysical z).1
    have hHi := (hHigh (z i j)).trans <|
      mul_le_mul_of_nonneg_left (entry_eLpNorm_le_projectionMatrixLpNorm p z i j) (zero_le : 0 ≤ H)
    refine ⟨hPhys.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (zero_le : 0 ≤ H)) (by positivity)), ?_⟩
    change eLpNorm ((projectionInfraredAction (z i j) : E → ℂ) -
      (projectionFullSchwartz z i j : E → ℂ)) (ENNReal.ofReal p) volume ≤ _
    calc
      _ ≤ _ := eLpNorm_sub_le hp₁
      _ ≤ H * projectionMatrixLpNorm p z + P * projectionMatrixLpNorm p z := add_le_add hHi hPhys
      _ = _ := by rw [add_mul]
  refine ⟨H + P, ENNReal.add_lt_top.mpr ⟨hH, hP⟩, fun z i j => ⟨hPair z i j, ?_⟩⟩
  intro a
  rw [← projectionFullSchwartz_coordinateDerivative, projectionMatrixDerivative_projectedGaugeComplement]
  exact hPair (projectionMatrixDerivative a z) i j

end AnalysisFormalization.C03
