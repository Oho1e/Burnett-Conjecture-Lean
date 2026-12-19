module

public import AnalysisFormalization.Analysis.AllScaleTransfer.RadianRadialBoxGapBound

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A05

open Finset Metric
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A05.BoxFourier
open AnalysisFormalization.Analysis.CapFourier (radianTrilinearForm)
open scoped ContDiff

/-- The first slot is at index `j+k`, with both the reference slot and the
signed sum in the third slot scaled at index `j`. -/
def radianFixedShiftBoxBlock (d : SchwartzMap E ℂ) (G : BoxSpace → ℂ)
    (k j : ℤ) (p : Joint) : ℂ :=
  G (joinedInputs ((2 : ℝ)^(-(j+k)) • p.1) ((2 : ℝ)^(-j) • p.2)) *
    ((integerRadialWindow (j+k) p.1 : ℂ) * (integerRadialWindow j p.2 : ℂ) *
      d ((2 : ℝ)^(-j) • (-(p.1+p.2))))

def radianFixedShiftBoxForm (d : SchwartzMap E ℂ) (G : BoxSpace → ℂ) (k : ℤ)
    (f g w : SchwartzMap E ℂ) : ℂ :=
  radianTrilinearForm (fun p => ∑' j : ℤ, radianFixedShiftBoxBlock d G k j p) f g w

theorem radianFixedShiftBoxBlock_eq_boxBlock (d : SchwartzMap E ℂ) (G : BoxSpace → ℂ)
    (k j : ℤ) (p : Joint) :
    radianBoxBlock endpointHighProfile endpointHighProfile d
      ((2 : ℝ)^(-j) * (tau*(2 : ℝ)^(-k))) ((2 : ℝ)^(-j)*tau) ((2 : ℝ)^(-j)*tau) G p =
      radianFixedShiftBoxBlock d G k j p := by
  have tau_pos : 0 < tau := mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos
  have cancel (r : ℝ) : (r * tau) * tau⁻¹ = r := by
    rw [mul_assoc, mul_inv_cancel₀ tau_pos.ne', mul_one]
  have scale : ((2 : ℝ)^(-j) * (tau * (2 : ℝ)^(-k))) * tau⁻¹ = (2 : ℝ)^(-(j+k)) := by
    calc
      _ = (((2 : ℝ)^(-j) * (2 : ℝ)^(-k)) * tau) * tau⁻¹ := by ring
      _ = (2 : ℝ)^(-j) * (2 : ℝ)^(-k) := cancel _
      _ = _ := by rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have first : ((2 : ℝ)^(-j) * (tau * (2 : ℝ)^(-k))) • (tau⁻¹ • p.1) =
      (2 : ℝ)^(-(j+k)) • p.1 := by rw [smul_smul, scale]
  have second : ((2 : ℝ)^(-j) * tau) • (tau⁻¹ • p.2) = (2 : ℝ)^(-j) • p.2 := by
    rw [smul_smul, cancel]
  have third : ((2 : ℝ)^(-j) * tau) • (-((tau⁻¹ • p.1) + (tau⁻¹ • p.2))) =
      (2 : ℝ)^(-j) • (-(p.1 + p.2)) := by rw [← smul_add, ← smul_neg, smul_smul, cancel]
  simp only [radianBoxBlock, radianFixedShiftBoxBlock, first, second, third,
    endpointHighProfile_eq_integerRadialWindow]

/-- The same bound holds at each signed shift, giving a cardinality factor
for a finite set of shifts. -/
theorem exists_radianFixedShift_box_forms_bound (P : ℝ) (hP : 4 < P) (d : SchwartzMap E ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (I : Finset ℤ) (G : ℤ → BoxSpace → ℂ) (A : ℝ), 0 ≤ A →
      (∀ k ∈ I, ContDiffOn ℝ 100 (G k) (ball (0 : BoxSpace) P)) →
      (∀ k ∈ I, ∀ n ≤ 40, ∀ z ∈ ball (0 : BoxSpace) P, ‖iteratedFDeriv ℝ n (G k) z‖ ≤ A) →
      ∀ f g w : SchwartzMap E ℂ,
        let M := (triLpMass f g w 3 3 3).toReal
        (∀ k ∈ I, ‖radianFixedShiftBoxForm d (G k) k f g w‖ ≤ C*A*M) ∧
        ‖∑ k ∈ I, radianFixedShiftBoxForm d (G k) k f g w‖ ≤ (I.card : ℝ)*C*A*M := by
  obtain ⟨C, C_nonneg, bound⟩ :=
    exists_radianRadialBoxGap_bound P hP endpointHighProfile endpointHighProfile d
      endpointHighProfile_properties.2.1 endpointHighProfile_properties.2.1
      endpointHighProfile_properties.2.2 endpointHighProfile_properties.2.2
  refine ⟨C, C_nonneg, ?_⟩
  intro I G A A_nonneg smoothG jetG f g w M
  have tau_pos : 0 < tau := mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos
  have oneShift (k : ℤ) (hk : k ∈ I) :
      ‖radianFixedShiftBoxForm d (G k) k f g w‖ ≤ C * A * M := by
    let profiles (s : ℕ) : BoxSpace → ℂ := if s = 0 then G k else 0
    have smooth (s : ℕ) : ContDiffOn ℝ 99 (profiles s) (ball (0 : BoxSpace) P) := by
      by_cases h : s = 0
      · simpa only [profiles, ite_eq_left h] using (smoothG k hk).of_le
          (show (99 : WithTop ℕ∞) ≤ 100 by norm_num)
      · simp only [profiles, ite_eq_right h]
        exact contDiffOn_const
    have jets (s n : ℕ) (hn : n ≤ 40) (z : BoxSpace) (hz : z ∈ ball (0 : BoxSpace) P) :
        ‖iteratedFDeriv ℝ n (profiles s) z‖ ≤ A * radialGapDecay s := by
      by_cases h : s = 0
      · have profile_eq : profiles s = G k := ite_eq_left h
        rw [profile_eq, h, radialGapDecay, pow_zero, mul_one]
        exact jetG k hk n hn z hz
      · simp only [profiles, ite_eq_right h]
        change ‖iteratedFDeriv ℝ n (fun _ : BoxSpace => (0 : ℂ)) z‖ ≤ _
        rw [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
        exact mul_nonneg A_nonneg (by unfold radialGapDecay; positivity)
    have atZero := (bound profiles A A_nonneg smooth jets (fun _ => tau * (2 : ℝ)^(-k)) (fun _ => tau)
      (fun _ => mul_pos tau_pos (by positivity)) (fun _ => tau_pos)
      (fun _ j => (2 : ℝ)^(-j) * tau) (fun _ j => mul_pos (by positivity) tau_pos) f g w).1 0
    simpa only [profiles, ite_eq_left rfl, radialGapDecay, pow_zero, mul_one, M,
      radianFixedShiftBoxForm, radianFixedShiftBoxBlock_eq_boxBlock] using atZero
  refine ⟨oneShift, ?_⟩
  calc
    _ ≤ ∑ k ∈ I, C * A * M := norm_sum_le_of_le _ oneShift
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end AnalysisFormalization.A05
