module

public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.CMBilinearDual
public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.CMBilinearDualFourier
public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.JointTrilinearSeminorm

@[expose] public section

/-! # Whole-space bounds for the joint bilinear multiplier -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open AnalysisFormalization.Analysis.SignedFourierWindow
open MeasureTheory Metric AnalysisFormalization.RicciSymbol
open scoped ContDiff ENNReal

private theorem triBalance_of_output_exponent {p s r : ℝ} (hp : 1 < p) (hs : 1 < s)
    (hr : 1 < r) (balance : r⁻¹ = p⁻¹ + s⁻¹) : triBalance p s (Real.conjExponent r) := by
  have holder : p.HolderTriple s r := ⟨balance.symm, zero_lt_one.trans hp, zero_lt_one.trans hs⟩
  let _ : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal s) (ENNReal.ofReal r) :=
    holder.ennrealOfReal
  rw [triBalance, ENNReal.HolderTriple.inv_add_inv_eq_inv
    (ENNReal.ofReal p) (ENNReal.ofReal s) (ENNReal.ofReal r)]
  exact (Real.HolderConjugate.conjExponent hr).inv_add_inv_ennreal

private theorem jointBilinear_schwartz_test_eq (m : Joint → ℝ) (hm : Measurable m)
    {D : ℝ} (bound : ∀ y, ‖m y‖ ≤ D) (f g h : SchwartzMap E ℂ) :
    (∫ x, jointBilinear m f g x * h x) = jointTrilinear m f g h := by
  rw [(jointBilinear_schwartz_pairing m hm bound f g h).2.2, jointTrilinear]
  apply integral_congr_ae
  filter_upwards with y
  simp only [bilinearFourierWeight, jointTestFactor, mul_assoc]

private theorem jointBilinear_of_trilinear_bound {p s r q : ℝ} (conjugate : r.HolderConjugate q)
    (m : Joint → ℝ) (hm : ContDiffOn ℝ ∞ m {y | y ≠ 0})
    (homogeneous : ∀ t : ℝ, 0 < t → ∀ y, m (t • y) = m y)
    (f g : SchwartzMap E ℂ) {C : ℝ≥0∞} (hC : C < ⊤)
    (tests : ∀ h : SchwartzMap E ℂ, ‖jointTrilinear m f g h‖ₑ ≤ C * triLpMass f g h p s q) :
    MemLp (jointBilinear m f g) (ENNReal.ofReal r) volume ∧
      eLpNorm (jointBilinear m f g) (ENNReal.ofReal r) volume ≤
        C * (eLpNorm (f : E → ℂ) (ENNReal.ofReal p) volume *
          eLpNorm (g : E → ℂ) (ENNReal.ofReal s) volume) := by
  obtain ⟨measurable_m, D, bounded_m⟩ := homogeneous_joint_symbol_measurable_bounded m hm homogeneous
  have finite : C * (eLpNorm (f : E → ℂ) (ENNReal.ofReal p) volume *
      eLpNorm (g : E → ℂ) (ENNReal.ofReal s) volume) ≠ ⊤ :=
    ENNReal.mul_ne_top hC.ne (ENNReal.mul_ne_top
      (f.memLp (ENNReal.ofReal p) volume).eLpNorm_lt_top.ne
      (g.memLp (ENNReal.ofReal s) volume).eLpNorm_lt_top.ne)
  apply CMBilinearDual.memLp_of_schwartz_pairing conjugate
    (jointBilinear_continuous_bounded m measurable_m bounded_m f g).1 finite
  intro h
  rw [jointBilinear_schwartz_test_eq m measurable_m bounded_m f g h]
  simpa only [triLpMass, mul_assoc] using tests h

theorem joint_bilinear_bound (p s r : ℝ) (hp : 1 < p) (hs : 1 < s) (hr : 1 < r)
    (he : r⁻¹ = p⁻¹ + s⁻¹)
    (m : Joint → ℝ) (hm : ContDiffOn ℝ ∞ m {y | y ≠ 0})
    (hh : ∀ t : ℝ, 0 < t → ∀ y, m (t • y) = m y) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f g : SchwartzMap E ℂ,
      MemLp (jointBilinear m f g) (ENNReal.ofReal r) volume ∧
        eLpNorm (jointBilinear m f g) (ENNReal.ofReal r) volume ≤
          C * (eLpNorm (f : E → ℂ) (ENNReal.ofReal p) volume *
            eLpNorm (g : E → ℂ) (ENNReal.ofReal s) volume) := by
  have conjugate := Real.HolderConjugate.conjExponent hr
  obtain ⟨C, hC, tests⟩ := joint_trilinear_bound p s (Real.conjExponent r)
    hp hs conjugate.symm.lt (triBalance_of_output_exponent hp hs hr he) m hm hh
  exact ⟨C, hC, fun f g => jointBilinear_of_trilinear_bound conjugate m hm hh f g hC (tests f g)⟩

theorem joint_bilinear_sphere_bound (p s r : ℝ) (hp : 1 < p) (hs : 1 < s) (hr : 1 < r)
    (he : r⁻¹ = p⁻¹ + s⁻¹) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ (m : Joint → ℝ), ContDiffOn ℝ ∞ m {y | y ≠ 0} →
      (∀ t : ℝ, 0 < t → ∀ y, m (t • y) = m y) → ∀ (D : ℝ), 0 ≤ D →
      (∀ i : ℕ, i ≤ 15 → ∀ ξ ∈ sphere (0 : Freq8) 1,
        ‖iteratedFDeriv ℝ i (fun u => m (splitFreq u)) ξ‖ ≤ D) →
      ∀ f g : SchwartzMap E ℂ,
        MemLp (jointBilinear m f g) (ENNReal.ofReal r) volume ∧
          eLpNorm (jointBilinear m f g) (ENNReal.ofReal r) volume ≤
            K * ENNReal.ofReal D *
              (eLpNorm (f : E → ℂ) (ENNReal.ofReal p) volume *
                eLpNorm (g : E → ℂ) (ENNReal.ofReal s) volume) := by
  have conjugate := Real.HolderConjugate.conjExponent hr
  obtain ⟨K, finite_K, tests⟩ := joint_trilinear_sphere_bound p s (Real.conjExponent r)
    hp hs conjugate.symm.lt (triBalance_of_output_exponent hp hs hr he)
  refine ⟨K, finite_K, fun m hm hh D hD derivatives f g => ?_⟩
  exact jointBilinear_of_trilinear_bound conjugate m hm hh f g
    (ENNReal.mul_lt_top finite_K ENNReal.ofReal_lt_top) (tests m hm hh D hD derivatives f g)

end AnalysisFormalization.A02.FrequencySplit
