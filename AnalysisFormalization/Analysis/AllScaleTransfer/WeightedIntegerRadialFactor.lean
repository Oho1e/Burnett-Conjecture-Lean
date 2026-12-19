module

public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualIntegerRadialPartition
public import AnalysisFormalization.Analysis.SignedFourierWindow.SignedWindowAllLp

@[expose] public section

/-! # Schwartz factors for finite weighted integer radial windows -/

set_option autoImplicit false
set_option maxHeartbeats 3400000

noncomputable section

namespace AnalysisFormalization.A05

open AnalysisFormalization.Analysis.ShiftedFourierWindow
open AnalysisFormalization.Analysis.SignedFourierWindow
open AnalysisFormalization.A02.FrequencySplit
open FourierTransform MeasureTheory
open scoped ENNReal FourierTransform

private theorem tau_pos : 0 < tau := mul_pos (by norm_num) Real.pi_pos

def WeightedIntegerRadialFactorAux.windowScale (j : ℤ) : ℝ := tau * (2 : ℝ) ^ (-j)

open WeightedIntegerRadialFactorAux

private theorem windowScale_pos (j : ℤ) : 0 < windowScale j :=
  mul_pos tau_pos (by positivity)

/-- Apply a finite weighted family of integer radial windows to a Schwartz function. -/
def finiteIntegerRadialTruncation
    (J : Finset ℤ) (ε : ℤ → ℂ) (f : SchwartzMap E ℂ) : SchwartzMap E ℂ :=
  ∑ j ∈ J, ε j • windowTest endpointHighProfile f (windowScale j)

/-- The Fourier transform of the truncated factor is the given radial multiplier
times the input Fourier transform, in radian frequencies. -/
theorem finiteIntegerRadialTruncation_radianFourier
    (J : Finset ℤ) (ε : ℤ → ℂ) (f : SchwartzMap E ℂ) (ξ : E) :
    radianFourier (finiteIntegerRadialTruncation J ε f : E → ℂ) ξ =
      (∑ j ∈ J, ε j * (integerRadialWindow j ξ : ℂ)) * radianFourier (f : E → ℂ) ξ := by
  let F := fourierCLE ℂ (SchwartzMap E ℂ)
  have radian_to_fourier (g : SchwartzMap E ℂ) : radianFourier (g : E → ℂ) ξ = F g (tau⁻¹ • ξ) := by
    change radianFourier (g : E → ℂ) ξ = 𝓕 (g : E → ℂ) (tau⁻¹ • ξ)
    rw [← radianFourier_scaled, smul_smul, mul_inv_cancel₀ tau_pos.ne', one_smul]
  have rescale (j : ℤ) : windowScale j • (tau⁻¹ • ξ) = ((2 : ℝ) ^ (-j)) • ξ := by
    rw [windowScale, smul_smul, mul_comm tau, mul_assoc, mul_inv_cancel₀ tau_pos.ne', mul_one]
  rw [radian_to_fourier, radian_to_fourier f, finiteIntegerRadialTruncation,
    map_sum, sum_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul F (ε j), smul_apply, smul_eq_mul]
  change ε j * 𝓕 (windowTest endpointHighProfile f (windowScale j) : E → ℂ) (tau⁻¹ • ξ) =
    ε j * (integerRadialWindow j ξ : ℂ) * 𝓕 (f : E → ℂ) (tau⁻¹ • ξ)
  rw [windowTest_fourier, rescale, endpointHighProfile_eq_integerRadialWindow]
  ring

/-- The Schwartz truncation agrees pointwise with convolution by the
weighted sum of the individual kernels. -/
theorem finiteIntegerRadialTruncation_eq_kernel
    (J : Finset ℤ) (ε : ℤ → ℂ) (f : SchwartzMap E ℂ) (x : E) :
    finiteIntegerRadialTruncation J ε f x =
      kernelApply (fun z => ∑ j ∈ J, ε j *
        shiftedSpatialKernel ((fourierCLE ℂ (SchwartzMap E ℂ)).symm endpointHighProfile)
          (windowScale j) 0 z) f x := by
  let φ := (fourierCLE ℂ (SchwartzMap E ℂ)).symm endpointHighProfile
  let K (j : ℤ) := shiftedSpatialKernel φ (windowScale j) 0
  have integrable_term (j : ℤ) : Integrable (fun y : E => K j (x - y) * f y) := by
    let bound := |((windowScale j) ^ 4)⁻¹| * SchwartzMap.seminorm ℝ 0 0 φ
    have continuous_term : Continuous (fun y : E => K j (x - y) * f y) := by
      dsimp only [K, shiftedSpatialKernel]
      fun_prop
    refine (f.integrable.norm.const_mul bound).mono' continuous_term.aestronglyMeasurable ?_
    filter_upwards with y
    simp only [K, shiftedSpatialKernel, bound, norm_mul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (φ.norm_le_seminorm ℝ _) (abs_nonneg _)) (norm_nonneg _)
  have integral_term (j : ℤ) :
      ε j * windowTest endpointHighProfile f (windowScale j) x =
        ∫ y : E, ε j * (K j (x - y) * f y) := by
    have zero_shift : windowTest endpointHighProfile f (windowScale j) x =
        shiftedWindowOperator endpointHighProfile f (windowScale j) 0 x := by
      simpa only [zero_smul, sub_zero, smul_zero] using
        windowTest_translate endpointHighProfile f (windowScale j) 0 (windowScale_pos j) x (0 : E)
    rw [zero_shift, shifted_window_physical _ _ _ (windowScale_pos j), ← integral_const_mul]
    rfl
  rw [finiteIntegerRadialTruncation, sum_apply]
  simp only [smul_apply, smul_eq_mul]
  simp_rw [integral_term]
  rw [← integral_finsetSum J (fun j _ => (integrable_term j).const_mul (ε j))]
  unfold kernelApply
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [K, φ, Finset.sum_mul, mul_assoc]

/-- The truncations have a uniform L³ norm bound for all finite integer sets
and all complex coefficients of norm at most one. -/
theorem exists_finiteIntegerRadialTruncation_L3_bound :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (J : Finset ℤ) (ε : ℤ → ℂ), (∀ j ∈ J, ‖ε j‖ ≤ 1) →
        ∀ f : SchwartzMap E ℂ,
          eLpNorm (finiteIntegerRadialTruncation J ε f : E → ℂ) (ENNReal.ofReal 3) volume ≤
            C * eLpNorm (f : E → ℂ) (ENNReal.ofReal 3) volume := by
  obtain ⟨C, hC, signed_bound⟩ := signed_window_all_Lp endpointHighProfile
    endpointHighProfile_properties.2.1 endpointHighProfile_properties.2.2 3 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro J ε hε f
  classical
  let N : ℤ := if hJ : J.Nonempty then J.max' hJ else 0
  let index (j : ℤ) := (N - j).toNat
  have back (j : ℤ) (hj : j ∈ J) : (index j : ℤ) = N - j := by
    have upper : j ≤ N := by
      rw [show N = J.max' ⟨j, hj⟩ from dite_eq_left ⟨j, hj⟩]
      exact Finset.le_max' _ _ hj
    exact Int.toNat_of_nonneg (sub_nonneg.mpr upper)
  have injective_indices : Set.InjOn index (↑J : Set ℤ) := by
    intro i hi j hj eq
    have cast_eq := congrArg Int.ofNat eq
    change (index i : ℤ) = (index j : ℤ) at cast_eq
    rw [back i hi, back j hj] at cast_eq
    omega
  let base := windowScale N
  have scales (j : ℤ) (hj : j ∈ J) : (2 : ℝ) ^ (index j) * base = windowScale j := by
    calc
      _ = tau * ((2 : ℝ) ^ (index j) * (2 : ℝ) ^ (-N)) := by dsimp [base, windowScale]; ring
      _ = tau * (2 : ℝ) ^ ((index j : ℤ) + -N) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      _ = _ := by rw [back j hj, show N - j + -N = -j by omega]; rfl
  let c (k : ℕ) := if N - (k : ℤ) ∈ J then ε (N - (k : ℤ)) else 0
  have coefficient_bound (k : ℕ) : ‖c k‖ ≤ 1 := by
    dsimp only [c]
    split_ifs with member
    · exact hε _ member
    · simp
  let φ := (fourierCLE ℂ (SchwartzMap E ℂ)).symm endpointHighProfile
  have same_kernel : finiteWindowKernel φ base 0 (J.image index) c =
      fun z => ∑ j ∈ J, ε j * shiftedSpatialKernel φ (windowScale j) 0 z := by
    funext z
    rw [finiteWindowKernel, Finset.sum_image injective_indices]
    apply Finset.sum_congr rfl
    intro j hj
    have same_coefficient : c (index j) = ε j := by
      dsimp only [c]
      rw [back j hj, show N - (N - j) = j by omega, ite_eq_left hj]
    rw [same_coefficient, scales j hj]
  have estimate := signed_bound base (windowScale_pos N) (0 : E) (J.image index) c coefficient_bound
    (f : E → ℂ) (f.memLp (ENNReal.ofReal 3) volume)
  change eLpNorm (kernelApply (finiteWindowKernel φ base 0 (J.image index) c) f) _ _ ≤ _ at estimate
  rw [same_kernel, ← funext (finiteIntegerRadialTruncation_eq_kernel J ε f)] at estimate
  simpa only [norm_zero, add_zero, ENNReal.ofReal_one, mul_one] using estimate

end AnalysisFormalization.A05
