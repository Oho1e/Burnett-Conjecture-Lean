module

public import AnalysisFormalization.Analysis.CubicEnergy.CompleteEnergy.QuasilinearCoefficient
public import AnalysisFormalization.Analysis.CubicEnergy.CompleteEnergy.QuasilinearUniformPolarized

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.Analysis.SignedFourierWindow
open MeasureTheory Metric AnalysisFormalization.RicciSymbol
open scoped BigOperators ComplexConjugate ContDiff ENNReal

private def schwartzEvaluation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    SchwartzMap E F →+ (E → F) where
  toFun f := f
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem linearEnergyCoefficient_symmetry {J : Type} [Fintype J]
    (c : EnergyIndex J → J → ℝ) (H : J → SchwartzMap E ℂ)
    (hc : ∀ a d i j l, c ((a,d),(i,j)) l = c ((d,a),(j,i)) l)
    (hH : ∀ j x, conj (H j x) = H j x) :
    ∀ a d i j x, conj (linearEnergyCoefficient c H ((a,d),(i,j)) x) =
      linearEnergyCoefficient c H ((d,a),(j,i)) x := by
  intro a d i j x
  unfold linearEnergyCoefficient
  change conj ((schwartzEvaluation (∑ l, c ((a,d),(i,j)) l • H l)) x) =
    (schwartzEvaluation (∑ l, c ((d,a),(j,i)) l • H l)) x
  simp only [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  change conj ((c ((a,d),(i,j)) l : ℂ) * H l x) =
    (c ((d,a),(j,i)) l : ℂ) * H l x
  rw [map_mul, Complex.conj_ofReal, hH, hc]

private theorem energyGradientNorm_smul (r : ℝ) (f : SchwartzMap E ℂ) :
    energyGradientNorm (r • f) = ‖r‖ₑ * energyGradientNorm f := by
  change eLpNorm (SchwartzMap.fderivCLM ℝ E ℂ (r • f) : E → E →L[ℝ] ℂ) (ENNReal.ofReal 3) volume = _
  rw [map_smul]
  exact eLpNorm_const_smul r (SchwartzMap.fderivCLM ℝ E ℂ f : E → E →L[ℝ] ℂ) _ _

set_option maxHeartbeats 800000 in
private theorem energyGradientNorm_sum_le {J : Type} [Fintype J] (f : J → SchwartzMap E ℂ) :
    energyGradientNorm (∑ j, f j) ≤ ∑ j, energyGradientNorm (f j) := by
  change eLpNorm (schwartzEvaluation (SchwartzMap.fderivCLM ℝ E ℂ (∑ j, f j)))
    (ENNReal.ofReal 3) volume ≤ _
  rw [map_sum, map_sum]
  let D (j : J) : E → E →L[ℝ] ℂ := SchwartzMap.fderivCLM ℝ E ℂ (f j)
  change eLpNorm (∑ j, D j) (ENNReal.ofReal 3) volume ≤ ∑ j, eLpNorm (D j) (ENNReal.ofReal 3) volume
  exact eLpNorm_sum_le (f := D) (by norm_num)

private theorem field_component_le_sum {J : Type} [Fintype J]
    (f : J → SchwartzMap E ℂ) (i : J) :
    energyGradientNorm (f i) ≤ fieldEnergyGradientNorm f := by
  classical
  exact Finset.single_le_sum (f := fun j : J => energyGradientNorm (f j)) (fun _ _ => zero_le)
    (Finset.mem_univ i)

private theorem linearEnergyCoefficient_norm {J : Type} [Fintype J] (c : EnergyIndex J → J → ℝ)
    (H : J → SchwartzMap E ℂ) :
    (∑ k, energyGradientNorm (linearEnergyCoefficient c H k)) ≤
      (∑ k, ∑ j, ‖c k j‖ₑ) * fieldEnergyGradientNorm H := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  unfold linearEnergyCoefficient
  apply (energyGradientNorm_sum_le _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [energyGradientNorm_smul]
  exact mul_le_mul_of_nonneg_left (field_component_le_sum H j) zero_le

/-- The real coefficient model preserves uniformity in the original symbol:
the finite constant depends only on the coefficient array and fixed exponents. -/
theorem quasilinear_linear_coefficient_sphere_bound
    {J : Type} [Fintype J] (c : EnergyIndex J → J → ℝ)
    (hc : ∀ a d i j l, c ((a,d),(i,j)) l = c ((d,a),(j,i)) l) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (b : E → ℝ), ContDiffOn ℝ ∞ b {x | x ≠ 0} →
      (∀ t : ℝ, 0 < t → ∀ x, b (t • x) = t * b x) → ∀ D : ℝ, 0 ≤ D →
      (∀ n : ℕ, n ≤ 16 → ∀ ξ ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ n b ξ‖ ≤ D) →
      ∀ H u v : J → SchwartzMap E ℂ, (∀ j x, conj (H j x) = H j x) →
      ENNReal.ofReal |quasilinearSymmetricEnergy b (linearEnergyCoefficient c H) u v| ≤
        C * ENNReal.ofReal D *
          (fieldEnergyGradientNorm H * (fieldEnergyGradientNorm u * fieldEnergyGradientNorm v)) := by
  obtain ⟨K, hK, est⟩ := quasilinear_polarized_sphere_bound
  let M := ∑ k, ∑ j, ‖c k j‖ₑ
  have hM : M < ⊤ := ENNReal.sum_lt_top.mpr fun _ _ =>
    ENNReal.sum_lt_top.mpr fun _ _ => eNorm_lt_top
  refine ⟨K * M, ENNReal.mul_lt_top hK hM, ?_⟩
  intro b hb hom D hD jet H u v hH
  have hbA := est b hb hom D hD jet (linearEnergyCoefficient c H) u v (linearEnergyCoefficient_symmetry c H hc hH)
  calc
    _ ≤ _ := hbA
    _ ≤ (K * ENNReal.ofReal D) * ((M * fieldEnergyGradientNorm H) * (fieldEnergyGradientNorm u * fieldEnergyGradientNorm v)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (linearEnergyCoefficient_norm c H) zero_le) zero_le
    _ = _ := by ring

end AnalysisFormalization.A02.FrequencySplit
