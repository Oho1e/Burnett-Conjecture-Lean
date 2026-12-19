module

public import AnalysisFormalization.Analysis.ShiftedFourierWindow.KernelMaximal

@[expose] public section

/-! # The maximal estimate for a kernel with radial decay -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.ShiftedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Metric Set
open scoped ENNReal

private theorem decay_ball_majorant (K : Space → ℝ) (hK : ∀ y, 0 ≤ K y) (x : Space)
    (s : ℝ) (hs : 0 < s) (A : ℝ) (hA : 0 ≤ A)
    (decay : ∀ y, (1 + dist y x / s)^5 * K y ≤ A) (y : Space) :
    ENNReal.ofReal (K y) ≤ ∑' n : ℕ, (closedBall x ((2:ℝ)^n*(2*s))).indicator
      (fun _ => ENNReal.ofReal A * ENNReal.ofReal (1/32:ℝ)^n) y := by
  have radius_nonneg : 0 ≤ dist y x / s := div_nonneg dist_nonneg hs.le
  obtain ⟨n, lower, upper⟩ := exists_nat_pow_near
    (show 1 ≤ 1 + dist y x / s by linarith) (by norm_num : (1:ℝ)<2)
  have inside : y ∈ closedBall x ((2:ℝ)^n*(2*s)) := by
    rw [mem_closedBall]
    rw [pow_succ] at upper
    have divided : dist y x / s ≤ (2:ℝ)^n*2 := by linarith
    simpa only [mul_assoc] using (div_le_iff₀ hs).mp divided
  have power : ((2:ℝ)^n)^5 = (32:ℝ)^n := by
    rw [pow_right_comm]
    norm_num
  have shell_bound : K y * (32:ℝ)^n ≤ A := by
    rw [mul_comm, ← power]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) lower 5) (hK y)).trans (decay y)
  have term_bound : K y ≤ A * (1/32:ℝ)^n := by
    rw [one_div_pow, mul_one_div]
    exact (le_div_iff₀ (by positivity)).mpr shell_bound
  calc
    ENNReal.ofReal (K y) ≤ ENNReal.ofReal A * ENNReal.ofReal (1/32:ℝ)^n := by
      rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/32), ← ENNReal.ofReal_mul hA]
      exact ENNReal.ofReal_le_ofReal term_bound
    _ = (closedBall x ((2:ℝ)^n*(2*s))).indicator
        (fun _ => ENNReal.ofReal A * ENNReal.ofReal (1/32:ℝ)^n) y := by
          rw [indicator_of_mem inside]
    _ ≤ _ := le_tsum (fun k : ℕ => (closedBall x ((2:ℝ)^k*(2*s))).indicator
      (fun _ => ENNReal.ofReal A * ENNReal.ofReal (1/32:ℝ)^k) y) n

/-- Fifth-order decay against fourth-order volume growth gives a summable ball majorant. -/
theorem polynomial_kernel_maximal (g : Space → ℝ≥0∞) (hg : Measurable g)
    (K : Space → ℝ) (hK : ∀ y, 0 ≤ K y) (x : Space) (s : ℝ) (hs : 0 < s) (A : ℝ) (hA : 0 ≤ A)
    (decay : ∀ y, (1 + dist y x / s)^5 * K y ≤ A) :
    (∫⁻ y, ENNReal.ofReal (K y) * g y) ≤
      (ENNReal.ofReal A * volume (closedBall (0:Space) (2*s)) * 2) * centeredMax g x := by
  let V := volume (closedBall (0:Space) (2*s))
  let radius (n : ℕ) := (2:ℝ)^n*(2*s)
  let coeff (n : ℕ) := ENNReal.ofReal A * ENNReal.ofReal (1/32:ℝ)^n
  have mass (n : ℕ) : volume (closedBall x (radius n)) = ENNReal.ofReal (16:ℝ)^n * V := by
    change volume (closedBall x ((2:ℝ)^n*(2*s))) = _
    rw [Measure.addHaar_closedBall_mul_of_pos volume x (by positivity),
        show Module.finrank ℝ Space = 4 from finrank_euclideanSpace_fin, pow_right_comm]
    norm_num [ENNReal.ofReal_pow, V]
  have half : ENNReal.ofReal (1/32:ℝ) * ENNReal.ofReal (16:ℝ) = (2:ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num [one_div]
  have geometric (n : ℕ) : coeff n * volume (closedBall x (radius n)) =
      (ENNReal.ofReal A * V) * (2⁻¹ : ℝ≥0∞)^n := by
    rw [mass]
    dsimp only [coeff]
    rw [← half, mul_pow]
    ac_rfl
  have majorant := kernel_le_centeredMax g (fun y => ENNReal.ofReal (K y)) hg x radius
    (fun n => by dsimp [radius]; positivity) coeff (decay_ball_majorant K hK x s hs A hA decay)
  simp_rw [geometric] at majorant
  rwa [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two] at majorant

end AnalysisFormalization.Analysis.ShiftedFourierWindow
