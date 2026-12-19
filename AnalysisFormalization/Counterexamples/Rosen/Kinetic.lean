module

public import AnalysisFormalization.Counterexamples.Rosen.Curvature
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! # The canonical Hamiltonian and the null momentum graph -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.RosenMultiscale.Transport

open AnalysisFormalization.RosenMultiscale
open Filter MeasureTheory Set
open scoped ContDiff BigOperators Topology ENNReal NNReal

abbrev Coordinate := Fin 4 → ℝ

def coordinateBasis (i : Fin 4) : Coordinate := Pi.single i 1

def du : Coordinate := coordinateBasis 0

def inverseMetric (G : CoordinateMetric) : CoordinateMetric :=
  @Inv.inv CoordinateMetric Matrix.inv G

theorem inverseMetric_eq_adjugate (G : CoordinateMetric) :
    inverseMetric G = Ring.inverse G.det • G.adjugate := rfl

def P (g : Coordinate → CoordinateMetric) (x ξ : Coordinate) : ℝ :=
  (∑ i, ∑ j, inverseMetric (g x) i j * ξ i * ξ j) / 2

def basePartial (i : Fin 4) (a : Coordinate → Coordinate → ℝ) (x ξ : Coordinate) : ℝ :=
  fderiv ℝ (fun y => a y ξ) x (coordinateBasis i)

def momentumPartial (i : Fin 4) (a : Coordinate → Coordinate → ℝ) (x ξ : Coordinate) : ℝ :=
  fderiv ℝ (a x) ξ (coordinateBasis i)

def canonicalHamilton (g : Coordinate → CoordinateMetric)
    (a : Coordinate → Coordinate → ℝ) (x ξ : Coordinate) : ℝ :=
  ∑ i, (momentumPartial i (P g) x ξ * basePartial i a x ξ -
    basePartial i (P g) x ξ * momentumPartial i a x ξ)

def blockQuadratic (b d v s t : ℝ) (ξ : Coordinate) : ℝ :=
  (∑ i, ∑ j, inversePulledMetricAt b d v s t i j * ξ i * ξ j) / 2

theorem blockQuadratic_eq_coordinates (b d v s t : ℝ) (ξ : Coordinate) :
    blockQuadratic b d v s t ξ =
      -(b⁻¹) * ξ 0 * ξ 1 + (d * v / b^2) * (ξ 1)^2 +
        (s⁻¹ * (ξ 2)^2 + t⁻¹ * (ξ 3)^2) / 2 := by
  simp [blockQuadratic, inversePulledMetricAt, Fin.sum_univ_succ]
  ring

theorem P_du_entry (g : Coordinate → CoordinateMetric) (x : Coordinate) :
    P g x du = inverseMetric (g x) 0 0 / 2 := by
  simp [P, du, coordinateBasis, Fin.sum_univ_succ]

theorem inverseMetric_pulledRosenField (B ψ : ℝ → ℝ) (x : Coordinate)
    (hB : B (x 0) ≠ 0) :
    inverseMetric (pulledRosenField B ψ x) =
      inversePulledMetricAt (B (x 0)) (deriv B (x 0)) (x 1)
        (screenX (B (x 0)) (ψ (x 0))) (screenZ (B (x 0)) (ψ (x 0))) := by
  exact pulledMetricAt_inv _ _ _ _ _ hB
    (mul_ne_zero (pow_ne_zero _ hB) (Real.exp_ne_zero _))
    (mul_ne_zero (pow_ne_zero _ hB) (Real.exp_ne_zero _))

theorem originalRosenField_eq_block (B ψ : ℝ → ℝ) (x : Coordinate) :
    originalRosenField B ψ x =
      pulledMetricAt 1 0 (x 1)
        (screenX (B (x 0)) (ψ (x 0))) (screenZ (B (x 0)) (ψ (x 0))) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [originalRosenField, pulledMetricAt]

theorem inverseMetric_originalRosenField (B ψ : ℝ → ℝ) (x : Coordinate)
    (hB : B (x 0) ≠ 0) :
    inverseMetric (originalRosenField B ψ x) =
      inversePulledMetricAt 1 0 (x 1)
        (screenX (B (x 0)) (ψ (x 0))) (screenZ (B (x 0)) (ψ (x 0))) := by
  rw [originalRosenField_eq_block]
  exact pulledMetricAt_inv _ _ _ _ _ one_ne_zero
    (mul_ne_zero (pow_ne_zero _ hB) (Real.exp_ne_zero _))
    (mul_ne_zero (pow_ne_zero _ hB) (Real.exp_ne_zero _))

theorem inverseMetric_pulledRosen_du_du (B ψ : ℝ → ℝ) (x : Coordinate) :
    inverseMetric (pulledRosenField B ψ x) 0 0 = 0 := by
  by_cases hB : B (x 0) = 0
  · have determinant : (pulledRosenField B ψ x).det = 0 := by
      simp [pulledRosenField, pulledMetricAt_det, hB]
    rw [inverseMetric_eq_adjugate, determinant]
    simp
  · rw [inverseMetric_pulledRosenField B ψ x hB]
    simp [inversePulledMetricAt]

theorem inverseMetric_originalRosen_du_du (B ψ : ℝ → ℝ) (x : Coordinate) :
    inverseMetric (originalRosenField B ψ x) 0 0 = 0 := by
  by_cases hB : B (x 0) = 0
  · have determinant : (originalRosenField B ψ x).det = 0 := by
      rw [originalRosenField_eq_block, pulledMetricAt_det]
      simp [screenX, screenZ, hB]
    rw [inverseMetric_eq_adjugate, determinant]
    simp
  · rw [inverseMetric_originalRosenField B ψ x hB]
    simp [inversePulledMetricAt]

theorem P_pulledRosen_du (B ψ : ℝ → ℝ) (x : Coordinate) :
    P (pulledRosenField B ψ) x du = 0 := by
  rw [P_du_entry, inverseMetric_pulledRosen_du_du, zero_div]

theorem P_originalRosen_du (B ψ : ℝ → ℝ) (x : Coordinate) :
    P (originalRosenField B ψ) x du = 0 := by
  rw [P_du_entry, inverseMetric_originalRosen_du_du, zero_div]

theorem P_pulledRosen_eq_blockQuadratic (B ψ : ℝ → ℝ) (x ξ : Coordinate)
    (hB : B (x 0) ≠ 0) :
    P (pulledRosenField B ψ) x ξ =
      blockQuadratic (B (x 0)) (deriv B (x 0)) (x 1)
        (screenX (B (x 0)) (ψ (x 0))) (screenZ (B (x 0)) (ψ (x 0))) ξ := by
  unfold P blockQuadratic
  rw [inverseMetric_pulledRosenField B ψ x hB]

theorem P_originalRosen_eq_blockQuadratic (B ψ : ℝ → ℝ) (x ξ : Coordinate)
    (hB : B (x 0) ≠ 0) :
    P (originalRosenField B ψ) x ξ =
      blockQuadratic 1 0 (x 1)
        (screenX (B (x 0)) (ψ (x 0))) (screenZ (B (x 0)) (ψ (x 0))) ξ := by
  unfold P blockQuadratic
  rw [inverseMetric_originalRosenField B ψ x hB]

theorem blockQuadratic_momentum_hasFDerivAt_du (b d v s t : ℝ) :
    HasFDerivAt (blockQuadratic b d v s t)
      (-(b⁻¹) • (ContinuousLinearMap.proj 1 : Coordinate →L[ℝ] ℝ)) du := by
  have coordinate (i : Fin 4) : HasFDerivAt (fun ξ : Coordinate => ξ i)
      (ContinuousLinearMap.proj i : Coordinate →L[ℝ] ℝ) du :=
    (ContinuousLinearMap.proj i : Coordinate →L[ℝ] ℝ).hasFDerivAt
  have mixed : HasFDerivAt (fun ξ : Coordinate => ξ 0 * ξ 1)
      (ContinuousLinearMap.proj 1 : Coordinate →L[ℝ] ℝ) du := by
    simpa [du, coordinateBasis] using (coordinate 0).fun_mul (coordinate 1)
  have square (i : Fin 4) (hi : i ≠ 0) :
      HasFDerivAt (fun ξ : Coordinate => (ξ i)^2) (0 : Coordinate →L[ℝ] ℝ) du := by
    simpa [du, coordinateBasis, hi] using (coordinate i).pow 2
  have derivative := ((mixed.const_mul (-(b⁻¹))).add ((square 1 (by decide)).const_mul (d * v / b^2))).add
    ((((square 2 (by decide)).const_mul s⁻¹).add ((square 3 (by decide)).const_mul t⁻¹)).const_mul ((2 : ℝ)⁻¹))
  rw [show blockQuadratic b d v s t = fun ξ =>
      -(b⁻¹) * ξ 0 * ξ 1 + (d * v / b^2) * (ξ 1)^2 +
        (s⁻¹ * (ξ 2)^2 + t⁻¹ * (ξ 3)^2) / 2 from
      funext (blockQuadratic_eq_coordinates b d v s t)]
  have negative : (-(b⁻¹) • (ContinuousLinearMap.proj 1 : Coordinate →L[ℝ] ℝ)) =
      -(b⁻¹ • (ContinuousLinearMap.proj 1 : Coordinate →L[ℝ] ℝ)) := by
    ext w
    change -(b⁻¹) * w 1 = -(b⁻¹ * w 1)
    ring
  rw [negative]
  simpa only [Pi.add_def, smul_zero, add_zero, zero_add, negative,
    div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using derivative

theorem P_pulledRosen_momentum_hasFDerivAt_du (B ψ : ℝ → ℝ) (x : Coordinate)
    (hB : B (x 0) ≠ 0) :
    HasFDerivAt (P (pulledRosenField B ψ) x)
      (-((B (x 0))⁻¹) • (ContinuousLinearMap.proj 1 : Coordinate →L[ℝ] ℝ)) du := by
  rw [funext (fun ξ => P_pulledRosen_eq_blockQuadratic B ψ x ξ hB)]
  exact blockQuadratic_momentum_hasFDerivAt_du _ _ _ _ _

theorem P_originalRosen_momentum_hasFDerivAt_du (B ψ : ℝ → ℝ) (x : Coordinate)
    (hB : B (x 0) ≠ 0) :
    HasFDerivAt (P (originalRosenField B ψ) x)
      (-(ContinuousLinearMap.proj 1 : Coordinate →L[ℝ] ℝ)) du := by
  rw [funext (fun ξ => P_originalRosen_eq_blockQuadratic B ψ x ξ hB)]
  convert blockQuadratic_momentum_hasFDerivAt_du 1 0 (x 1)
      (screenX (B (x 0)) (ψ (x 0))) (screenZ (B (x 0)) (ψ (x 0))) using 1
  ext w
  simp

theorem basePartial_P_pulledRosen_du (B ψ : ℝ → ℝ) (x : Coordinate) (i : Fin 4) :
    basePartial i (P (pulledRosenField B ψ)) x du = 0 := by
  simp [basePartial, P_pulledRosen_du]

theorem basePartial_P_originalRosen_du (B ψ : ℝ → ℝ) (x : Coordinate) (i : Fin 4) :
    basePartial i (P (originalRosenField B ψ)) x du = 0 := by
  simp [basePartial, P_originalRosen_du]

theorem momentumPartial_P_pulledRosen_du (B ψ : ℝ → ℝ) (x : Coordinate)
    (hB : B (x 0) ≠ 0) (i : Fin 4) :
    momentumPartial i (P (pulledRosenField B ψ)) x du = if i = 1 then -((B (x 0))⁻¹) else 0 := by
  unfold momentumPartial
  rw [(P_pulledRosen_momentum_hasFDerivAt_du B ψ x hB).fderiv]
  fin_cases i <;> simp [coordinateBasis]

theorem momentumPartial_P_originalRosen_du (B ψ : ℝ → ℝ) (x : Coordinate)
    (hB : B (x 0) ≠ 0) (i : Fin 4) :
    momentumPartial i (P (originalRosenField B ψ)) x du = if i = 1 then -1 else 0 := by
  unfold momentumPartial
  rw [(P_originalRosen_momentum_hasFDerivAt_du B ψ x hB).fderiv]
  fin_cases i <;> simp [coordinateBasis]

theorem canonicalHamilton_pulledRosen_du (B ψ : ℝ → ℝ)
    (a : Coordinate → Coordinate → ℝ) (x : Coordinate) (hB : B (x 0) ≠ 0) :
    canonicalHamilton (pulledRosenField B ψ) a x du = -((B (x 0))⁻¹) * basePartial 1 a x du := by
  unfold canonicalHamilton
  simp_rw [momentumPartial_P_pulledRosen_du B ψ x hB, basePartial_P_pulledRosen_du]
  simp

theorem canonicalHamilton_originalRosen_du (B ψ : ℝ → ℝ)
    (a : Coordinate → Coordinate → ℝ) (x : Coordinate) (hB : B (x 0) ≠ 0) :
    canonicalHamilton (originalRosenField B ψ) a x du = -basePartial 1 a x du := by
  unfold canonicalHamilton
  simp_rw [momentumPartial_P_originalRosen_du B ψ x hB, basePartial_P_originalRosen_du]
  simp

theorem du_ne_zero : du ≠ 0 := by
  intro zero
  have component := congrFun zero 0
  simp [du, coordinateBasis] at component

theorem cos_pos_on_original_interval (u : ℝ)
    (hu : u ∈ Set.Ioo (-(1 / 4) : ℝ) (1 / 4)) : 0 < Real.cos u := by
  exact Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.one_le_pi_div_two, hu.1], by linarith [Real.one_le_pi_div_two, hu.2]⟩

theorem canonicalHamilton_pulled_cos_du (a : Coordinate → Coordinate → ℝ)
    (x : Coordinate) (hx : x 0 ∈ Set.Ioo (-(1 / 4) : ℝ) (1 / 4)) :
    canonicalHamilton (pulledRosenField Real.cos (fun _ => 0)) a x du =
      -((Real.cos (x 0))⁻¹) * basePartial 1 a x du :=
  canonicalHamilton_pulledRosen_du _ _ a x (cos_pos_on_original_interval _ hx).ne'

theorem canonicalHamilton_original_cos_du (a : Coordinate → Coordinate → ℝ)
    (x : Coordinate) (hx : x 0 ∈ Set.Ioo (-(1 / 4) : ℝ) (1 / 4)) :
    canonicalHamilton (originalRosenField Real.cos (fun _ => 0)) a x du = -basePartial 1 a x du :=
  canonicalHamilton_originalRosen_du _ _ a x (cos_pos_on_original_interval _ hx).ne'

theorem P_pulled_cos_eq_coordinates (x ξ : Coordinate) (hB : Real.cos (x 0) ≠ 0) :
    P (pulledRosenField Real.cos (fun _ => 0)) x ξ =
      -((Real.cos (x 0))⁻¹) * ξ 0 * ξ 1 +
        (-Real.sin (x 0)) * x 1 * ((Real.cos (x 0))^2)⁻¹ * (ξ 1)^2 +
        (((Real.cos (x 0))^2)⁻¹ * (ξ 2)^2 +
          ((Real.cos (x 0))^2)⁻¹ * (ξ 3)^2) / 2 := by
  rw [P_pulledRosen_eq_blockQuadratic _ _ x ξ hB, blockQuadratic_eq_coordinates]
  simp only [screenX, screenZ, Real.deriv_cos, mul_zero, Real.exp_zero, mul_one, div_eq_mul_inv]

theorem P_original_cos_eq_coordinates (x ξ : Coordinate) (hB : Real.cos (x 0) ≠ 0) :
    P (originalRosenField Real.cos (fun _ => 0)) x ξ =
      -(ξ 0 * ξ 1) +
        (((Real.cos (x 0))^2)⁻¹ * (ξ 2)^2 +
          ((Real.cos (x 0))^2)⁻¹ * (ξ 3)^2) / 2 := by
  rw [P_originalRosen_eq_blockQuadratic _ _ x ξ hB, blockQuadratic_eq_coordinates]
  simp [screenX, screenZ]

theorem P_pulled_cos_joint_contDiffAt (z : Coordinate × Coordinate)
    (hB : Real.cos (z.1 0) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : Coordinate × Coordinate => P (pulledRosenField Real.cos (fun _ => 0)) y.1 y.2) z := by
  have base (i : Fin 4) : ContDiffAt ℝ ∞ (fun y : Coordinate × Coordinate => y.1 i) z := by fun_prop
  have momentum (i : Fin 4) : ContDiffAt ℝ ∞ (fun y : Coordinate × Coordinate => y.2 i) z := by fun_prop
  have cosine := (base 0).cos
  have inverse := cosine.inv hB
  have inverse_sq := (cosine.pow 2).inv (pow_ne_zero 2 hB)
  have mixed := (inverse.neg.mul (momentum 0)).mul (momentum 1)
  have second := (((base 0).sin.neg.mul (base 1)).mul inverse_sq).mul ((momentum 1).pow 2)
  have screen := ((inverse_sq.mul ((momentum 2).pow 2)).add (inverse_sq.mul ((momentum 3).pow 2))).div_const 2
  apply ((mixed.add second).add screen).congr_of_eventuallyEq
  filter_upwards [cosine.continuousAt.eventually_ne hB] with y hy
  simpa only [Pi.inv_apply] using P_pulled_cos_eq_coordinates y.1 y.2 hy

theorem P_original_cos_joint_contDiffAt (z : Coordinate × Coordinate)
    (hB : Real.cos (z.1 0) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : Coordinate × Coordinate => P (originalRosenField Real.cos (fun _ => 0)) y.1 y.2) z := by
  have base : ContDiffAt ℝ ∞ (fun y : Coordinate × Coordinate => y.1 0) z := by fun_prop
  have momentum (i : Fin 4) : ContDiffAt ℝ ∞ (fun y : Coordinate × Coordinate => y.2 i) z := by fun_prop
  have cosine := base.cos
  have inverse_sq := (cosine.pow 2).inv (pow_ne_zero 2 hB)
  have mixed := ((momentum 0).mul (momentum 1)).neg
  have screen := ((inverse_sq.mul ((momentum 2).pow 2)).add (inverse_sq.mul ((momentum 3).pow 2))).div_const 2
  apply (mixed.add screen).congr_of_eventuallyEq
  filter_upwards [cosine.continuousAt.eventually_ne hB] with y hy
  simpa only [Pi.inv_apply] using P_original_cos_eq_coordinates y.1 y.2 hy

theorem basePartial_eq_joint_fderiv (a : Coordinate → Coordinate → ℝ) (x ξ : Coordinate)
    (ha : DifferentiableAt ℝ (fun y : Coordinate × Coordinate => a y.1 y.2) (x, ξ))
    (i : Fin 4) :
    basePartial i a x ξ =
      fderiv ℝ (fun y : Coordinate × Coordinate => a y.1 y.2) (x, ξ) (coordinateBasis i, 0) := by
  have hconst : HasFDerivAt (fun _ : Coordinate => ξ) (0 : Coordinate →L[ℝ] Coordinate) x :=
    hasFDerivAt_const ξ x
  have pull := ha.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hconst)
  simp only [Function.comp_def, id_eq] at pull
  unfold basePartial
  rw [pull.fderiv]
  rfl

theorem canonicalHamilton_pulled_cos_du_joint_fderiv
    (a : Coordinate → Coordinate → ℝ) (x : Coordinate)
    (hx : x 0 ∈ Set.Ioo (-(1 / 4) : ℝ) (1 / 4))
    (ha : DifferentiableAt ℝ (fun y : Coordinate × Coordinate => a y.1 y.2) (x, du)) :
    canonicalHamilton (pulledRosenField Real.cos (fun _ => 0)) a x du =
      fderiv ℝ (fun y : Coordinate × Coordinate => a y.1 y.2)
        (x, du) (-((Real.cos (x 0))⁻¹) • coordinateBasis 1, 0) := by
  rw [canonicalHamilton_pulled_cos_du a x hx, basePartial_eq_joint_fderiv a x du ha]
  rw [show (-((Real.cos (x 0))⁻¹) • coordinateBasis 1, (0 : Coordinate)) =
      -((Real.cos (x 0))⁻¹) • (coordinateBasis 1, (0 : Coordinate)) by simp]
  rw [map_smul]
  rfl

theorem canonicalHamilton_original_cos_du_joint_fderiv
    (a : Coordinate → Coordinate → ℝ) (x : Coordinate)
    (hx : x 0 ∈ Set.Ioo (-(1 / 4) : ℝ) (1 / 4))
    (ha : DifferentiableAt ℝ (fun y : Coordinate × Coordinate => a y.1 y.2) (x, du)) :
    canonicalHamilton (originalRosenField Real.cos (fun _ => 0)) a x du =
      fderiv ℝ (fun y : Coordinate × Coordinate => a y.1 y.2)
        (x, du) (-coordinateBasis 1, 0) := by
  rw [canonicalHamilton_original_cos_du a x hx, basePartial_eq_joint_fderiv a x du ha]
  rw [show (-coordinateBasis 1, (0 : Coordinate)) = -(coordinateBasis 1, (0 : Coordinate)) by simp, map_neg]

def rosenInterval : Set ℝ := Ioo (-(1 / 4) : ℝ) (1 / 4)

def coordinateLebesgue : Measure Coordinate := volume.restrict {x | x 0 ∈ rosenInterval}

def pulledLimitDensity (x : Coordinate) : ℝ := 2 * (Real.cos (x 0))^3

def originalLimitDensity (x : Coordinate) : ℝ := 2 * (Real.cos (x 0))^2

def rosenKineticWeight (pulled : Bool) (x : Coordinate) : ℝ≥0 :=
  (if pulled then pulledLimitDensity x else originalLimitDensity x).toNNReal

def rosenKineticMeasure (pulled : Bool) : Measure (Coordinate × Coordinate) :=
  (coordinateLebesgue.withDensity fun x => (rosenKineticWeight pulled x : ℝ≥0∞)).map (fun x => (x, du))

theorem rosenInterval_cos_pos (u : ℝ) (hu : u ∈ rosenInterval) : 0 < Real.cos u :=
  cos_pos_on_original_interval u hu

theorem coordinateLebesgue_ae_mem : ∀ᵐ x ∂coordinateLebesgue, x 0 ∈ rosenInterval := by
  have interval : MeasurableSet rosenInterval := isOpen_Ioo.measurableSet
  exact ae_restrict_mem (interval.preimage (measurable_pi_apply 0))

theorem rosenKineticWeight_coe (pulled : Bool) (x : Coordinate) (hx : x 0 ∈ rosenInterval) :
    (rosenKineticWeight pulled x : ℝ) = if pulled then pulledLimitDensity x else originalLimitDensity x := by
  have positive := rosenInterval_cos_pos (x 0) hx
  cases pulled <;> simp [rosenKineticWeight, pulledLimitDensity, originalLimitDensity, positive.le]

theorem rosenKineticWeight_measurable (pulled : Bool) : Measurable (rosenKineticWeight pulled) := by
  cases pulled <;> unfold rosenKineticWeight pulledLimitDensity originalLimitDensity <;> fun_prop

private theorem measurable_du_graph : Measurable (fun x : Coordinate => (x, du)) :=
  measurable_id.prodMk measurable_const

theorem rosenKineticMeasure_ae_graph (pulled : Bool) :
    ∀ᵐ p ∂(rosenKineticMeasure pulled), p.1 0 ∈ rosenInterval ∧ p.2 = du := by
  have graph_set : MeasurableSet {p : Coordinate × Coordinate | p.1 0 ∈ rosenInterval ∧ p.2 = du} :=
    (isOpen_Ioo.measurableSet.preimage ((measurable_pi_apply 0).comp measurable_fst)).inter
      ((measurableSet_singleton du).preimage measurable_snd)
  unfold rosenKineticMeasure
  rw [ae_map_iff measurable_du_graph.aemeasurable graph_set]
  have restricted : ∀ᵐ x ∂(coordinateLebesgue.withDensity fun x => (rosenKineticWeight pulled x : ℝ≥0∞)),
      x 0 ∈ rosenInterval :=
    (withDensity_absolutelyContinuous coordinateLebesgue _).ae_le coordinateLebesgue_ae_mem
  exact restricted.mono fun _ hx => ⟨hx, rfl⟩

theorem rosenKineticMeasure_integral (pulled : Bool) (b : Coordinate × Coordinate → ℝ) (hb : Measurable b) :
    ∫ p, b p ∂rosenKineticMeasure pulled =
      ∫ x, (if pulled then pulledLimitDensity x else originalLimitDensity x) * b (x, du) ∂coordinateLebesgue := by
  unfold rosenKineticMeasure
  rw [integral_map measurable_du_graph.aemeasurable hb.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul (rosenKineticWeight_measurable pulled)]
  apply integral_congr_ae
  filter_upwards [coordinateLebesgue_ae_mem] with x hx
  change (rosenKineticWeight pulled x : ℝ) * b (x, du) = _
  rw [rosenKineticWeight_coe pulled x hx]

theorem rosenKineticMeasure_coordinate_moment (pulled : Bool) (a : Coordinate → ℝ) (ha : Measurable a)
    (i j : Fin 4) :
    ∫ p, a p.1 * p.2 i * p.2 j ∂rosenKineticMeasure pulled =
      ∫ x, if i = 0 ∧ j = 0 then
        (if pulled then pulledLimitDensity x else originalLimitDensity x) * a x else 0 ∂coordinateLebesgue := by
  have measurable : Measurable (fun p : Coordinate × Coordinate => a p.1 * p.2 i * p.2 j) := by fun_prop
  rw [rosenKineticMeasure_integral pulled _ measurable]
  congr 1
  funext x
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [du, coordinateBasis, hi, hj]

theorem rosen_du_norm : ‖du‖ = 1 := by
  rw [du, coordinateBasis, Pi.norm_single, norm_one]

theorem rosenKineticMeasure_compact_base (pulled : Bool) {K : Set Coordinate} (hK : IsCompact K) :
    rosenKineticMeasure pulled (Prod.fst ⁻¹' K) < ⊤ := by
  have weight_bound (x : Coordinate) : (rosenKineticWeight pulled x : ℝ≥0∞) ≤ 2 := by
    have power_bound (k : ℕ) : (Real.cos (x 0))^k ≤ 1 := by
      apply (le_abs_self _).trans
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
    change ENNReal.ofReal (if pulled then pulledLimitDensity x else originalLimitDensity x) ≤ 2
    calc
      _ ≤ ENNReal.ofReal 2 := by
        apply ENNReal.ofReal_le_ofReal
        cases pulled
        · change 2 * (Real.cos (x 0))^2 ≤ 2
          linarith only [power_bound 2]
        · change 2 * (Real.cos (x 0))^3 ≤ 2
          linarith only [power_bound 3]
      _ = _ := by norm_num
  have dominates := withDensity_mono (μ := coordinateLebesgue) (Eventually.of_forall weight_bound)
  rw [rosenKineticMeasure, Measure.map_apply measurable_du_graph (hK.isClosed.measurableSet.preimage measurable_fst)]
  change (coordinateLebesgue.withDensity fun x => (rosenKineticWeight pulled x : ℝ≥0∞)) K < ⊤
  apply (dominates K).trans_lt
  rw [withDensity_const, smul_apply, smul_eq_mul]
  have finite_volume : coordinateLebesgue K < ⊤ :=
    (Measure.restrict_apply_le _ _).trans_lt (hK.measure_lt_top (μ := volume))
  exact ENNReal.mul_lt_top (by norm_num) finite_volume

theorem rosenKineticMeasure_compact_second_moment (pulled : Bool) {K : Set Coordinate} (hK : IsCompact K) :
    ∫⁻ p in Prod.fst ⁻¹' K, ENNReal.ofReal (‖p.2‖^2) ∂rosenKineticMeasure pulled < ⊤ := by
  have mass : (fun p : Coordinate × Coordinate => ENNReal.ofReal (‖p.2‖^2))
      =ᵐ[(rosenKineticMeasure pulled).restrict (Prod.fst ⁻¹' K)] fun _ => 1 := by
    filter_upwards [ae_restrict_of_ae (rosenKineticMeasure_ae_graph pulled)] with p hp
    simp [hp.2, rosen_du_norm]
  rw [lintegral_congr_ae mass, lintegral_one, Measure.restrict_apply_univ]
  exact rosenKineticMeasure_compact_base pulled hK

theorem rosenLimitDensity_is_twice_metric_volume (pulled : Bool) (p : Coordinate)
    (hp : p 0 ∈ rosenInterval) :
    (if pulled then pulledLimitDensity p else originalLimitDensity p) =
      2 * Real.sqrt |((if pulled then pulledRosenField else originalRosenField)
        Real.cos (fun _ => 0) p).det| := by
  cases pulled
  · change originalLimitDensity p = 2 * Real.sqrt |(originalRosenField Real.cos (fun _ => 0) p).det|
    rw [originalRosenField_eq_block, pulledMetricAt_det]
    unfold originalLimitDensity
    rw [one_pow, one_mul, screen_product, abs_neg]
    have power : Real.cos (p 0)^4 = (Real.cos (p 0)^2)^2 := by ring
    rw [power, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg (sq_nonneg _)]
  · change pulledLimitDensity p = 2 * Real.sqrt |(pulledRosenField Real.cos (fun _ => 0) p).det|
    unfold pulledLimitDensity pulledRosenField
    rw [pulledRosen_volume _ _ _ _ (rosenInterval_cos_pos (p 0) hp)]

theorem rosenKineticMeasure_integrable_coordinate_moment (pulled : Bool) (a : Coordinate → ℝ)
    (ha : Continuous a) (hcompact : HasCompactSupport a) (i j : Fin 4) :
    Integrable (fun p : Coordinate × Coordinate => a p.1 * p.2 i * p.2 j) (rosenKineticMeasure pulled) := by
  let μ := coordinateLebesgue.withDensity fun x => (rosenKineticWeight pulled x : ℝ≥0∞)
  let F := fun x : Coordinate => (x, du)
  let _ : IsFiniteMeasureOnCompacts μ := ⟨fun K hK => by
    have finite := rosenKineticMeasure_compact_base pulled hK
    change μ.map F (Prod.fst ⁻¹' K) < ⊤ at finite
    rw [Measure.map_apply measurable_du_graph (hK.isClosed.measurableSet.preimage measurable_fst)] at finite
    exact finite⟩
  have integral : Integrable (fun x => a x * du i * du j) μ :=
    ((ha.integrable_of_hasCompactSupport hcompact).mul_const (du i)).mul_const (du j)
  have observable : Measurable (fun p : Coordinate × Coordinate => a p.1 * p.2 i * p.2 j) := by fun_prop
  exact (integrable_map_measure observable.aestronglyMeasurable measurable_du_graph.aemeasurable).mpr integral

theorem rosenKineticMeasure_ne_zero (pulled : Bool) : rosenKineticMeasure pulled ≠ 0 := by
  let slab : Set Coordinate := {x | x 0 ∈ rosenInterval}
  let w := fun x => (rosenKineticWeight pulled x : ℝ≥0∞)
  let F := fun x : Coordinate => (x, du)
  have measurable_w : Measurable w := (rosenKineticWeight_measurable pulled).coe_nnreal_ennreal
  have open_slab : IsOpen slab := isOpen_Ioo.preimage (continuous_apply 0)
  have positive (x : Coordinate) (hx : x ∈ slab) : w x ≠ 0 := by
    have cosine := rosenInterval_cos_pos (x 0) hx
    have positive_weight : 0 < (rosenKineticWeight pulled x : ℝ) := by
      rw [rosenKineticWeight_coe pulled x hx]
      cases pulled
      · exact mul_pos (by norm_num) (pow_pos cosine 2)
      · exact mul_pos (by norm_num) (pow_pos cosine 3)
    intro zero_weight
    have zero_nnreal : rosenKineticWeight pulled x = 0 := ENNReal.coe_eq_zero.mp zero_weight
    simp [zero_nnreal] at positive_weight
  intro zero_measure
  have zero_base : coordinateLebesgue.withDensity w univ = 0 := by
    have mass := congrArg (fun μ : Measure (Coordinate × Coordinate) => μ univ) zero_measure
    change (coordinateLebesgue.withDensity w).map F univ = _ at mass
    rw [Measure.map_apply measurable_du_graph MeasurableSet.univ] at mass
    simpa using mass
  have null := (withDensity_apply_eq_zero measurable_w).mp zero_base
  have inside : slab ⊆ {x | w x ≠ 0} ∩ (univ : Set Coordinate) := fun x hx => ⟨positive x hx, mem_univ x⟩
  have zero_slab : coordinateLebesgue slab = 0 := measure_mono_null inside null
  change volume.restrict slab slab = 0 at zero_slab
  rw [Measure.restrict_apply open_slab.measurableSet, inter_self] at zero_slab
  have nonempty : slab.Nonempty := ⟨fun _ => 0, by norm_num [slab, rosenInterval]⟩
  exact open_slab.measure_ne_zero (volume : Measure Coordinate) nonempty zero_slab

open AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry.ConnectionDifference AnalysisFormalization.Geometry.InverseField
open AnalysisFormalization.Geometry.BackgroundConnection AnalysisFormalization.Geometry.CurvatureDifference

theorem rosenKineticMeasure_moment_eq_limit_ricci (pulled : Bool) (a : Coordinate → ℝ)
    (ha : Continuous a) (hcompact : HasCompactSupport a) (i j : Index) :
    let g := if pulled then pulledScreenBilinear Real.cos
      (fun u => screenX (Real.cos u) 0) (fun u => screenZ (Real.cos u) 0)
      else originalRosenBilinear Real.cos (fun _ => 0)
    let G := (if pulled then pulledRosenField else originalRosenField) Real.cos (fun _ => 0)
    Integrable (fun p : Coordinate × Coordinate => a p.1 * p.2 i * p.2 j) (rosenKineticMeasure pulled) ∧
    (∫ p, a p.1 * p.2 i * p.2 j ∂rosenKineticMeasure pulled) =
      ∫ x, a x * coordinateRicci (computedConnection g) (WithLp.toLp 2 x) i j *
        Real.sqrt |(G x).det| ∂coordinateLebesgue := by
  dsimp only
  refine ⟨rosenKineticMeasure_integrable_coordinate_moment pulled a ha hcompact i j, ?_⟩
  rw [rosenKineticMeasure_coordinate_moment pulled a ha.measurable i j]
  apply integral_congr_ae
  filter_upwards [coordinateLebesgue_ae_mem] with x hx
  rw [rosenLimitDensity_is_twice_metric_volume pulled x hx]
  have ricci : coordinateRicci (computedConnection (if pulled then pulledScreenBilinear Real.cos
      (fun u => screenX (Real.cos u) 0) (fun u => screenZ (Real.cos u) 0)
      else originalRosenBilinear Real.cos (fun _ => 0))) (WithLp.toLp 2 x) i j =
      if i = 0 ∧ j = 0 then 2 else 0 := by
    cases pulled
    · exact coordinateRicci_originalRosen_cos rosenInterval isOpen_Ioo
        (fun u hu => (rosenInterval_cos_pos u hu).ne') (WithLp.toLp 2 x) hx i j
    · exact coordinateRicci_pulledRosen_cos (WithLp.toLp 2 x) hx i j
  rw [ricci]
  split_ifs <;> ring

def rosenLimitMetric (pulled : Bool) : Coordinate → CoordinateMetric :=
  (if pulled then pulledRosenField else originalRosenField) Real.cos (fun _ => 0)

theorem rosenKineticMeasure_ae_nonzero_null (pulled : Bool) :
    ∀ᵐ p ∂(rosenKineticMeasure pulled),
      p.1 0 ∈ rosenInterval ∧ p.2 ≠ 0 ∧ P (rosenLimitMetric pulled) p.1 p.2 = 0 := by
  filter_upwards [rosenKineticMeasure_ae_graph pulled] with p hp
  refine ⟨hp.1, hp.2.symm ▸ du_ne_zero, ?_⟩
  rw [hp.2]
  cases pulled
  · exact P_originalRosen_du Real.cos (fun _ => 0) p.1
  · exact P_pulledRosen_du Real.cos (fun _ => 0) p.1

theorem rosenKineticMeasure_transport_pairing (pulled : Bool) (a : Coordinate → Coordinate → ℝ) :
    let H := canonicalHamilton (rosenLimitMetric pulled) a
    let d := fun x => if pulled then pulledLimitDensity x else originalLimitDensity x
    (Integrable (fun p : Coordinate × Coordinate => H p.1 p.2) (rosenKineticMeasure pulled) ↔
      Integrable (fun x => d x * H x du) coordinateLebesgue) ∧
    (∫ p, H p.1 p.2 ∂rosenKineticMeasure pulled) = ∫ x, d x * H x du ∂coordinateLebesgue := by
  dsimp only
  let H := canonicalHamilton (rosenLimitMetric pulled) a
  let d := fun x => if pulled then pulledLimitDensity x else originalLimitDensity x
  let f := fun x : Coordinate => if pulled then -((Real.cos (x 0))⁻¹) * basePartial 1 a x du
    else -basePartial 1 a x du
  let μ := coordinateLebesgue.withDensity fun x => (rosenKineticWeight pulled x : ℝ≥0∞)
  have partial_measurable : Measurable (fun x : Coordinate => basePartial 1 a x du) :=
    measurable_fderiv_apply_const ℝ (fun x : Coordinate => a x du) (coordinateBasis 1)
  have measurable_f : Measurable f := by
    cases pulled
    · exact partial_measurable.neg
    · have cosine : Measurable (fun x : Coordinate => Real.cos (x 0)) :=
        Real.continuous_cos.measurable.comp (measurable_pi_apply 0)
      exact cosine.inv.neg.mul partial_measurable
  have restricted (x : Coordinate) (hx : x 0 ∈ rosenInterval) : H x du = f x := by
    cases pulled
    · exact canonicalHamilton_original_cos_du a x hx
    · exact canonicalHamilton_pulled_cos_du a x hx
  have graph : (fun p : Coordinate × Coordinate => H p.1 p.2) =ᵐ[rosenKineticMeasure pulled]
      (fun p => f p.1) := by
    filter_upwards [rosenKineticMeasure_ae_graph pulled] with p hp
    rw [hp.2, restricted p.1 hp.1]
  have weighted : (fun x => (rosenKineticWeight pulled x : ℝ) * f x) =ᵐ[coordinateLebesgue]
      (fun x => d x * H x du) := by
    filter_upwards [coordinateLebesgue_ae_mem] with x hx
    rw [rosenKineticWeight_coe pulled x hx, restricted x hx]
  have with_density : (fun x => d x * f x) =ᵐ[coordinateLebesgue] (fun x => d x * H x du) := by
    filter_upwards [coordinateLebesgue_ae_mem] with x hx
    rw [restricted x hx]
  constructor
  · calc
      _ ↔ Integrable (fun p : Coordinate × Coordinate => f p.1) (rosenKineticMeasure pulled) :=
        integrable_congr graph
      _ ↔ Integrable f μ := integrable_map_measure (measurable_f.comp measurable_fst).aestronglyMeasurable
        measurable_du_graph.aemeasurable
      _ ↔ Integrable (fun x => (rosenKineticWeight pulled x : ℝ) * f x) coordinateLebesgue :=
        integrable_withDensity_iff_integrable_smul (rosenKineticWeight_measurable pulled)
      _ ↔ _ := integrable_congr weighted
  · calc
      _ = ∫ p : Coordinate × Coordinate, f p.1 ∂rosenKineticMeasure pulled := integral_congr_ae graph
      _ = ∫ x, d x * f x ∂coordinateLebesgue := rosenKineticMeasure_integral pulled _ (measurable_f.comp measurable_fst)
      _ = _ := integral_congr_ae with_density

end AnalysisFormalization.RosenMultiscale.Transport
