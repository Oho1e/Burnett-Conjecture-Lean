module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.JointTrilinearLimit
public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.SymbolSeminormJoint

@[expose] public section

/-! # A finite sphere jet controls the full trilinear pairing -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open AnalysisFormalization.Analysis.ShiftedFourierWindow
open AnalysisFormalization.Analysis.SignedFourierWindow
open MeasureTheory Metric AnalysisFormalization.RicciSymbol
open scoped ENNReal ContDiff

theorem kernelMoment_eq_ofReal (A : Joint → ℂ) (ha : HasCompactSupport A)
    (hs : ContDiff ℝ ∞ A) (j k : ℕ) :
    kernelMoment A j k =
      ENNReal.ofReal (∫ y : Joint, (1 + ‖y.1‖)^j * (1 + ‖y.2‖)^k * ‖blockKernel A y‖) :=
  (ofReal_integral_eq_lintegral_ofReal (blockKernel_mixed_moment A ha hs j k)
    (.of_forall fun _ => by positivity)).symm

theorem joint_trilinear_sphere_bound (p s z : ℝ) (hp : 1 < p) (hs : 1 < s) (hz : 1 < z)
    (bal : triBalance p s z) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ (m : Joint → ℝ), ContDiffOn ℝ ∞ m {y | y ≠ 0} →
      (∀ t : ℝ, 0 < t → ∀ y, m (t • y) = m y) → ∀ (D : ℝ), 0 ≤ D →
      (∀ i : ℕ, i ≤ 15 → ∀ ξ ∈ sphere (0 : Freq8) 1,
        ‖iteratedFDeriv ℝ i (fun u => m (splitFreq u)) ξ‖ ≤ D) →
      ∀ f g h : SchwartzMap E ℂ,
        ‖jointTrilinear m f g h‖ₑ ≤ K * ENNReal.ofReal D * triLpMass f g h p s z := by
  obtain ⟨B₁, B₂, B₃, finite₁, finite₂, finite₃, trilinear_bound⟩ := joint_trilinear_weighted p s z hp hs hz bal
  obtain ⟨C₁, nonneg₁, moment₁⟩ := symbol_joint_sphere_moment 1 1
  obtain ⟨C₂, nonneg₂, moment₂⟩ := symbol_joint_sphere_moment 5 1
  obtain ⟨C₃, nonneg₃, moment₃⟩ := symbol_joint_sphere_moment 1 5
  let K := B₁ * ENNReal.ofReal C₁ + B₂ * ENNReal.ofReal C₂ + B₃ * ENNReal.ofReal C₃
  have finite_K : K < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top finite₁ ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top finite₂ ENNReal.ofReal_lt_top⟩, ENNReal.mul_lt_top finite₃ ENNReal.ofReal_lt_top⟩
  refine ⟨K, finite_K, fun m hm homogeneous D nonneg_D derivatives f g h => ?_⟩
  obtain ⟨compact, smooth⟩ := symbolBlock_regular m hm
  have cast (j k : ℕ) (C : ℝ) (nonneg_C : 0 ≤ C)
      (bounded : (∫ y : Joint, (1 + ‖y.1‖)^j * (1 + ‖y.2‖)^k * ‖blockKernel (symbolBlock m) y‖) ≤ C * D) :
      kernelMoment (symbolBlock m) j k ≤ ENNReal.ofReal C * ENNReal.ofReal D := by
    rw [kernelMoment_eq_ofReal _ compact smooth, ← ENNReal.ofReal_mul nonneg_C]
    exact ENNReal.ofReal_le_ofReal bounded
  have estimate₁ := mul_le_mul' (le_refl B₁)
    (cast 1 1 C₁ nonneg₁ (moment₁ m hm homogeneous D nonneg_D (fun i hi => derivatives i (by omega))))
  have estimate₂ := mul_le_mul' (le_refl B₂)
    (cast 5 1 C₂ nonneg₂ (moment₂ m hm homogeneous D nonneg_D (fun i hi => derivatives i (by omega))))
  have estimate₃ := mul_le_mul' (le_refl B₃)
    (cast 1 5 C₃ nonneg₃ (moment₃ m hm homogeneous D nonneg_D (fun i hi => derivatives i (by omega))))
  refine (trilinear_bound m hm homogeneous f g h).trans (mul_le_mul' ?_ le_rfl)
  unfold K
  simp only [add_mul, mul_assoc]
  exact add_le_add (add_le_add estimate₁ estimate₂) estimate₃

end AnalysisFormalization.A02.FrequencySplit
