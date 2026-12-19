module

public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualGapBoxSeries
public import AnalysisFormalization.Analysis.AllScaleTransfer.RadianTrilinearModeSeries
public import AnalysisFormalization.Analysis.AllScaleTransfer.RadianRadialSeries

@[expose] public section

/-! # Fourier expansion of a profile on a radian radial block -/

set_option autoImplicit false
set_option maxHeartbeats 4200000

noncomputable section

namespace AnalysisFormalization.A05

open Filter MeasureTheory
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A03 (spatialLatticeVector spatialModePhase spatialModeFrequency)
open AnalysisFormalization.A05.BoxFourier
open AnalysisFormalization.Analysis.CapFourier (radianTrilinearForm)
open scoped RealInnerProductSpace

/-- Evaluate the box profile on the first two scaled frequencies and
multiply by the three actual radial windows. -/
def radianBoxBlock (a b d : SchwartzMap E ℂ) (t u v : ℝ)
    (G : BoxSpace → ℂ) (p : Joint) : ℂ :=
  let ξ := tau⁻¹ • p.1
  let η := tau⁻¹ • p.2
  let ζ := t • ξ
  let υ := u • η
  G (joinedInputs ζ υ) * (a ζ * b υ * d (v • (-(ξ + η))))

private theorem spatialModePhase_eq_radian (P : ℝ) (hP : 0 < P) (k : FourierMode) (ζ : E) :
    tau * inner ℝ ζ ((1 / (2 * P)) • spatialLatticeVector k) = spatialModePhase P k ζ := by
  simp only [spatialModePhase, spatialModeFrequency, real_inner_smul_right, tau]
  field_simp [hP.ne']

/-- The two box phases are the translations of the first and second
windows, with an unchanged negative-sum slot for the third window. -/
theorem radianSeparatedWindowSymbol_eq_boxMode (P : ℝ) (hP : 0 < P)
    (a b d : SchwartzMap E ℂ) (t u v : ℝ) (k : FourierModePair) (p : Joint) :
    radianSeparatedWindowSymbol a b d t u v
      ((1 / (2 * P)) • spatialLatticeVector k.1) ((1 / (2 * P)) • spatialLatticeVector k.2) p =
      radianBoxBlock a b d t u v (separatedBoxMode P k) p := by
  let ξ := tau⁻¹ • p.1
  let η := tau⁻¹ • p.2
  let ζ := t • ξ
  let υ := u • η
  change (Complex.exp ((↑(tau * inner ℝ ζ ((1 / (2 * P)) • spatialLatticeVector k.1)) : ℂ) * Complex.I) *
      a ζ) *
    (Complex.exp ((↑(tau * inner ℝ υ ((1 / (2 * P)) • spatialLatticeVector k.2)) : ℂ) * Complex.I) *
      b υ) * d (v • (-(ξ + η))) =
    separatedBoxMode P k (joinedInputs ζ υ) * (a ζ * b υ * d (v • (-(ξ + η))))
  rw [spatialModePhase_eq_radian P hP, spatialModePhase_eq_radian P hP]
  simp only [separatedBoxMode, firstInput_joined, secondInput_joined]
  ring

theorem continuous_radianBoxBlock_mode (P : ℝ) (hP : 0 < P)
    (a b d : SchwartzMap E ℂ) (t u v : ℝ) (k : FourierModePair) :
    Continuous (radianSeparatedWindowSymbol a b d t u v
      ((1 / (2 * P)) • spatialLatticeVector k.1) ((1 / (2 * P)) • spatialLatticeVector k.2)) := by
  change Continuous (fun p : Joint => radianSeparatedWindowSymbol a b d t u v
    ((1 / (2 * P)) • spatialLatticeVector k.1) ((1 / (2 * P)) • spatialLatticeVector k.2) p)
  simp only [radianSeparatedWindowSymbol_eq_boxMode P hP, radianBoxBlock, separatedBoxMode,
    firstInput_joined, secondInput_joined, spatialModePhase]
  fun_prop

theorem norm_radianBoxBlock_mode_le (P : ℝ) (hP : 0 < P)
    (a b d : SchwartzMap E ℂ) (t u v : ℝ) (k : FourierModePair) (p : Joint) :
    ‖radianSeparatedWindowSymbol a b d t u v
      ((1 / (2 * P)) • spatialLatticeVector k.1) ((1 / (2 * P)) • spatialLatticeVector k.2) p‖ ≤
      SchwartzMap.seminorm ℝ 0 0 a * SchwartzMap.seminorm ℝ 0 0 b * SchwartzMap.seminorm ℝ 0 0 d := by
  simp only [radianSeparatedWindowSymbol_eq_boxMode P hP, radianBoxBlock, norm_mul,
    norm_separatedBoxMode, one_mul]
  have bound_a := a.norm_le_seminorm ℝ (t • (tau⁻¹ • p.1))
  have bound_b := b.norm_le_seminorm ℝ (u • (tau⁻¹ • p.2))
  have bound_d := d.norm_le_seminorm ℝ (v • (-((tau⁻¹ • p.1) + (tau⁻¹ • p.2))))
  exact mul_le_mul (mul_le_mul bound_a bound_b (norm_nonneg _) (by positivity)) bound_d
    (norm_nonneg _) (by positivity)

/-- Reconstruct each point of the block from the modes of its box profile.
The reconstruction hypothesis is restricted to the first two active windows. -/
theorem hasSum_radianBoxBlock_modes_at (P : ℝ) (hP : 0 < P)
    (a b d : SchwartzMap E ℂ) (t u v : ℝ) (G : BoxSpace → ℂ) (c : FourierModePair → ℂ)
    (hSeries : ∀ ζ υ : E, a ζ ≠ 0 → b υ ≠ 0 →
      HasSum (fun k => c k * separatedBoxMode P k (joinedInputs ζ υ)) (G (joinedInputs ζ υ)))
    (p : Joint) :
    HasSum (fun k => c k * radianSeparatedWindowSymbol a b d t u v
      ((1 / (2 * P)) • spatialLatticeVector k.1) ((1 / (2 * P)) • spatialLatticeVector k.2) p)
      (radianBoxBlock a b d t u v G p) := by
  simp only [radianSeparatedWindowSymbol_eq_boxMode P hP, radianBoxBlock]
  let ζ := t • (tau⁻¹ • p.1)
  let υ := u • (tau⁻¹ • p.2)
  let W := a ζ * b υ * d (v • (-((tau⁻¹ • p.1) + (tau⁻¹ • p.2))))
  change HasSum (fun k => c k * (separatedBoxMode P k (joinedInputs ζ υ) * W))
    (G (joinedInputs ζ υ) * W)
  by_cases W_zero : W = 0
  · simp only [W_zero, mul_zero]
    exact hasSum_zero
  · have active : a ζ ≠ 0 ∧ b υ ≠ 0 := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp W_zero).1
    simpa only [mul_assoc] using (hSeries ζ υ active.1 active.2).mul_right W

/-- The summable mode coefficients justify integrating the exact block series. -/
theorem radianTrilinearForm_hasSum_boxBlock_modes (P : ℝ) (hP : 0 < P)
    (a b d f g h : SchwartzMap E ℂ) (t u v : ℝ) (G : BoxSpace → ℂ)
    (c : FourierModePair → ℂ) (hc : Summable fun k => ‖c k‖)
    (hSeries : ∀ ζ υ : E, a ζ ≠ 0 → b υ ≠ 0 →
      HasSum (fun k => c k * separatedBoxMode P k (joinedInputs ζ υ)) (G (joinedInputs ζ υ))) :
    HasSum
      (fun k => radianTrilinearForm
        (fun p => c k * radianSeparatedWindowSymbol a b d t u v
          ((1 / (2 * P)) • spatialLatticeVector k.1) ((1 / (2 * P)) • spatialLatticeVector k.2) p) f g h)
      (radianTrilinearForm (radianBoxBlock a b d t u v G) f g h) := by
  let mode (k : FourierModePair) := radianSeparatedWindowSymbol a b d t u v
    ((1 / (2 * P)) • spatialLatticeVector k.1) ((1 / (2 * P)) • spatialLatticeVector k.2)
  let F (k : FourierModePair) (p : Joint) := c k * mode k p
  let B := SchwartzMap.seminorm ℝ 0 0 a * SchwartzMap.seminorm ℝ 0 0 b * SchwartzMap.seminorm ℝ 0 0 d
  apply radianTrilinearForm_hasSum_of_symbol_expansion F _ (fun k => ‖c k‖ * B)
  · exact fun k => (continuous_const.mul (continuous_radianBoxBlock_mode P hP a b d t u v k)).aestronglyMeasurable
  · exact hc.mul_right B
  · intro k p
    change ‖c k * mode k p‖ ≤ ‖c k‖ * B
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_radianBoxBlock_mode_le P hP a b d t u v k p) (norm_nonneg _)
  · exact Eventually.of_forall (hasSum_radianBoxBlock_modes_at P hP a b d t u v G c hSeries)

end AnalysisFormalization.A05
