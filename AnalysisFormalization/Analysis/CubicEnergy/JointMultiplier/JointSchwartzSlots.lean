module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.JointSlotPartition

@[expose] public section

/-! # Even Schwartz windows for the three-slot partition -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open Finset
open scoped ContDiff

theorem symbolBlock_schwartz_slots :
    ∃ (a d : SchwartzMap E ℂ), HasCompactSupport (a : E → ℂ) ∧
      (∀ z, a z ≠ 0 → 1/2 < ‖z‖ ∧ ‖z‖ < 2) ∧
      (∀ z, a (-z) = a z) ∧ (∀ z, d (-z) = d z) ∧
      ∀ (m : Joint → ℝ) (s : ℝ) (η ξ : E),
      let H := fun z : E => ∑ k ∈ range 7, a (((2 : ℝ) ^ k * (s/4)) • z)
      let L := fun z : E => d ((32*s) • z)
      let W := fun z : E => d ((s/4) • z)
      let M := symbolBlock m (s • η, s • ξ)
      M = M * (H η * H ξ * W (-(η+ξ)) + L η * H ξ * H (-(η+ξ)) + H η * L ξ * H (-(η+ξ))) := by
  obtain ⟨a, profile, compact_a, band⟩ := mikhlin_profile_exists (fun _ => (1 : ℝ)) contDiffOn_const
  let d' (z : E) : ℂ := (mikhlinBall z : ℂ)
  have compact_d : HasCompactSupport d' :=
    mikhlinBall.hasCompactSupport.comp_left Complex.ofReal_zero
  let d := compact_d.toSchwartzMap (Complex.ofRealCLM.contDiff.comp mikhlinBall.contDiff)
  have d_eq (z : E) : d z = (mikhlinBall z : ℂ) := rfl
  have even_a (z : E) : a (-z) = a z := by
    rw [profile, profile]
    simp only [mikhlinWindow, smul_neg, ContDiffBump.neg]
  have even_d (z : E) : d (-z) = d z := by simp only [d_eq, ContDiffBump.neg]
  refine ⟨a, d, compact_a, band, even_a, even_d, ?_⟩
  intro m s η ξ
  have high (z : E) : (slotHigh (s • z) : ℂ) = ∑ k ∈ range 7, a (((2 : ℝ) ^ k * (s/4)) • z) := by
    have telescope := mikhlin_telescope (fun _ => (1 : ℝ)) (fun _ _ _ => rfl)
      a profile (1/4) (by norm_num) (s • z) 7
    simp only [show (2 : ℝ) ^ 7 * (1/4) = 32 by norm_num, Complex.ofReal_one, mul_one] at telescope
    unfold slotHigh slotWhole slotLow
    rw [← telescope]
    refine sum_congr rfl fun k _ => ?_
    rw [smul_smul, show 2 ^ k * (1/4 : ℝ) * s = 2 ^ k * (s/4) by ring]
  have low (z : E) : (slotLow (s • z) : ℂ) = d ((32*s) • z) := by
    simp only [slotLow, smul_smul, d_eq]
  have whole (z : E) : (slotWhole (s • z) : ℂ) = d ((s/4) • z) := by
    simp only [slotWhole, smul_smul, d_eq, show (1/4 : ℝ) * s = s/4 by ring]
  have partition := symbolBlock_three_slots m (s • η) (s • ξ)
  dsimp only at partition ⊢
  push_cast at partition
  simpa only [← smul_add, high, low, whole, smul_neg, even_d, even_a] using partition

end AnalysisFormalization.A02.FrequencySplit
