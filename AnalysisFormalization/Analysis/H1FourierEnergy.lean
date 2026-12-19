module

public import AnalysisFormalization.Analysis.Sobolev.Pairing
public import AnalysisFormalization.Analysis.Fourier.Projection

@[expose] public section

/-! # Fourier energy of the L² test jet -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.HminusWeightedDual

open MeasureTheory Filter LineDeriv
open AnalysisFormalization.X02.SobolevTestJet
open AnalysisFormalization.Fourier
open scoped Topology ContDiff FourierTransform RealInnerProductSpace

def frequencyWeight (ξ : Space) : ℝ := 1 + 4 * Real.pi^2 * ‖ξ‖^2

def complexTest (φ : D) : SchwartzMap Space ℂ :=
  ((test_compactSupport φ).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (test_smooth φ))

theorem fourier_pderiv (f : SchwartzMap Space ℂ) (v ξ : Space) :
    𝓕 ((∂_{v} f : SchwartzMap Space ℂ) : Space → ℂ) ξ =
      (2 * Real.pi * Complex.I) * (inner ℝ ξ v : ℂ) * 𝓕 (f : Space → ℂ) ξ := by
  change (𝓕 (∂_{v} f) : SchwartzMap Space ℂ) ξ = _
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  have growth : (fun x : Space => inner ℝ x v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  simp [growth, SchwartzMap.fourier_coe, Complex.real_smul, smul_eq_mul, mul_assoc]

theorem complexTest_pderiv (φ : D) (i : Fin 4) (x : Space) :
    (∂_{EuclideanSpace.single i (1:ℝ)} (complexTest φ) : SchwartzMap Space ℂ) x =
      (directional i (φ : Space → ℝ) x : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (fun y => ((φ : Space → ℝ) y : ℂ)) x (EuclideanSpace.single i 1) = _
  have derivative := Complex.ofRealCLM.hasFDerivAt.comp x (test_differentiable φ x).hasFDerivAt
  change HasFDerivAt (fun y => ((φ : Space → ℝ) y : ℂ))
    (Complex.ofRealCLM.comp (fderiv ℝ (φ : Space → ℝ) x)) x at derivative
  rw [derivative.fderiv]
  rfl

theorem fourier_coordinate_pderiv_norm_sq (φ : D) (i : Fin 4) (ξ : Space) :
    ‖𝓕 ((∂_{EuclideanSpace.single i (1:ℝ)} (complexTest φ) : SchwartzMap Space ℂ) : Space → ℂ) ξ‖^2 =
      (4 * Real.pi^2 * (ξ i)^2) * ‖𝓕 (complexTest φ : Space → ℂ) ξ‖^2 := by
  rw [fourier_pderiv]
  simp only [norm_mul, mul_pow, EuclideanSpace.inner_single_right, mul_one,
    Complex.norm_I, one_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  norm_num

theorem real_toLp_norm_sq {f : Space → ℝ} (hf : MemLp f 2 (volume : Measure Space)) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem value_fourier_energy (φ : D) : ‖valueLp φ‖^2 = ∫ ξ, ‖𝓕 (complexTest φ : Space → ℂ) ξ‖^2 := by
  rw [schwartz_parseval]
  change ‖valueLp φ‖^2 = ∫ x, ‖((φ : Space → ℝ) x : ℂ)‖^2
  simp only [Complex.norm_real]
  exact real_toLp_norm_sq (test_memLp φ)

theorem directional_fourier_energy (φ : D) (i : Fin 4) :
    ‖directionalLp i φ‖^2 = ∫ ξ, (4 * Real.pi^2 * (ξ i)^2) * ‖𝓕 (complexTest φ : Space → ℂ) ξ‖^2 := by
  let derivative : SchwartzMap Space ℂ := ∂_{EuclideanSpace.single i (1:ℝ)} (complexTest φ)
  calc
    _ = ∫ x, ‖directional i (φ : Space → ℝ) x‖^2 := real_toLp_norm_sq (directional_memLp i φ)
    _ = ∫ x, ‖derivative x‖^2 := by
      apply integral_congr_ae
      filter_upwards with x
      change _ = ‖(∂_{EuclideanSpace.single i (1:ℝ)} (complexTest φ) : SchwartzMap Space ℂ) x‖^2
      rw [complexTest_pderiv, Complex.norm_real]
    _ = ∫ ξ, ‖𝓕 (derivative : Space → ℂ) ξ‖^2 := (schwartz_parseval _).symm
    _ = _ := integral_congr_ae (Eventually.of_forall (fourier_coordinate_pderiv_norm_sq φ i))

theorem frequencyWeight_pos (ξ : Space) : 0 < frequencyWeight ξ := by
  unfold frequencyWeight
  positivity

theorem frequencyWeight_continuous : Continuous frequencyWeight := by
  unfold frequencyWeight
  fun_prop

theorem test_jet_fourier_energy (φ : D) :
    ‖J φ‖^2 = ∫ ξ, frequencyWeight ξ * ‖𝓕 (complexTest φ : Space → ℂ) ξ‖^2 := by
  have integrable_coordinate (i : Fin 4) : Integrable (fun ξ =>
      (4 * Real.pi^2 * (ξ i)^2) * ‖𝓕 (complexTest φ : Space → ℂ) ξ‖^2) :=
    (fourier_norm_sq_integrable (∂_{EuclideanSpace.single i (1:ℝ)} (complexTest φ))).congr
      (Eventually.of_forall (fourier_coordinate_pderiv_norm_sq φ i))
  have split : ‖J φ‖^2 = ‖valueLp φ‖^2 + ∑ i : Fin 4, ‖directionalLp i φ‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    rfl
  rw [split, value_fourier_energy]
  simp_rw [directional_fourier_energy]
  rw [← integral_finsetSum _ (fun i _ => integrable_coordinate i), ← integral_add
    (fourier_norm_sq_integrable (complexTest φ)) (integrable_finsetSum _ (fun i _ => integrable_coordinate i))]
  apply integral_congr_ae
  filter_upwards with ξ
  have norm_sq : ‖ξ‖^2 = ∑ i : Fin 4, (ξ i)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [frequencyWeight, norm_sq, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

end AnalysisFormalization.Analysis.HminusWeightedDual
