module

public import AnalysisFormalization.Analysis.SignedFourierWindow.InterpolationTruncate

@[expose] public section

/-! # Weighted distribution estimates at a fixed level -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal (Space upperTail)
open MeasureTheory Set
open scoped ENNReal

theorem interpolation_level (K : Space → ℂ) (hK : Continuous K) (D : ℝ) (hD : ∀ z, ‖K z‖ ≤ D)
    (W B : ℝ≥0∞)
    (weak : ∀ h : Space → ℂ, Integrable h → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * volume {x | t < ‖kernelApply K h x‖} ≤ W * ∫⁻ x, ‖h x‖ₑ)
    (strong : ∀ l : Space → ℂ, MemLp l 2 volume →
      eLpNorm (kernelApply K l) 2 volume ≤ B * eLpNorm l 2 volume)
    (f : Space → ℂ) (hm : Measurable f) (hf : Integrable f) (t p : ℝ) (ht : 0 < t) :
    volume {x | t < ‖kernelApply K f x‖ / 2} * ENNReal.ofReal (t ^ (p - 1)) ≤
      W * ((∫⁻ x, upperTail (fun y => ENNReal.ofReal ‖f y‖) (ENNReal.ofReal t) x) *
        ENNReal.ofReal (t ^ (p - 1 - 1))) +
      B ^ 2 * ((∫⁻ x in {x : Space | ‖f x‖ ≤ t}, (ENNReal.ofReal ‖f x‖) ^ 2) *
        ENNReal.ofReal (t ^ (p - 3))) := by
  obtain ⟨h, l, hi, _, hl2, split, high, low⟩ := kernel_height_split K hK D hD f hm hf t ht
  let H := {x : Space | t < ‖kernelApply K h x‖}
  let L := {x : Space | ENNReal.ofReal t ≤ ‖kernelApply K l x‖ₑ}
  have cover : {x : Space | t < ‖kernelApply K f x‖ / 2} ⊆ H ∪ L := by
    intro x hx
    by_cases hxH : x ∈ H
    · exact Or.inl hxH
    have upper_part : ‖kernelApply K h x‖ ≤ t := not_lt.mp hxH
    change t < ‖kernelApply K f x‖ / 2 at hx
    rw [split x] at hx
    have lower_part : t ≤ ‖kernelApply K l x‖ := by
      linarith [norm_add_le (kernelApply K h x) (kernelApply K l x)]
    exact Or.inr ((ENNReal.ofReal_le_ofReal lower_part).trans_eq (ofReal_norm _))
  have mass_H : ENNReal.ofReal t * volume H ≤
      W * ∫⁻ x, upperTail (fun y => ENNReal.ofReal ‖f y‖) (ENNReal.ofReal t) x := by
    rw [← high]
    exact weak h hi t ht
  have mass_L : (ENNReal.ofReal t) ^ 2 * volume L ≤
      B ^ 2 * ∫⁻ x in {x : Space | ‖f x‖ ≤ t}, (ENNReal.ofReal ‖f x‖) ^ 2 := by
    have cheb : (ENNReal.ofReal t) ^ 2 * volume L ≤ eLpNorm (kernelApply K l) 2 volume ^ 2 := by
      simpa only [L, ENNReal.toReal_ofNat, ENNReal.rpow_two] using
        mul_meas_ge_le_pow_eLpNorm' (volume : Measure Space) (p := 2)
          (by norm_num) (by norm_num) (ENNReal.ofReal t)
    calc
      _ ≤ _ := cheb
      _ ≤ (B * eLpNorm l 2 volume) ^ 2 := pow_le_pow_left' (strong l hl2) 2
      _ = _ := by rw [mul_pow, low]
  have high_weight : ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal t * ENNReal.ofReal (t ^ (p - 1 - 1)) := by
    rw [← ENNReal.ofReal_mul ht.le]
    congr 1
    rw [show p - 1 = p - 1 - 1 + 1 by ring, Real.rpow_add_one ht.ne']
    ring_nf
  have low_weight : ENNReal.ofReal (t ^ (p - 1)) =
      (ENNReal.ofReal t) ^ 2 * ENNReal.ofReal (t ^ (p - 3)) := by
    rw [← ENNReal.ofReal_pow ht.le, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    rw [← Real.rpow_two, ← Real.rpow_add ht]
    ring_nf
  calc
    _ ≤ (volume H + volume L) * ENNReal.ofReal (t ^ (p - 1)) :=
      mul_le_mul_left ((measure_mono cover).trans (measure_union_le H L)) _
    _ = (ENNReal.ofReal t * volume H) * ENNReal.ofReal (t ^ (p - 1 - 1)) +
        ((ENNReal.ofReal t) ^ 2 * volume L) * ENNReal.ofReal (t ^ (p - 3)) := by
      rw [add_mul]
      congr 1
      · rw [high_weight]
        ac_rfl
      · rw [low_weight]
        ac_rfl
    _ ≤ _ := by
      simpa only [mul_assoc] using add_le_add
        (mul_le_mul_left mass_H (ENNReal.ofReal (t ^ (p - 1 - 1))))
        (mul_le_mul_left mass_L (ENNReal.ofReal (t ^ (p - 3))))

end AnalysisFormalization.Analysis.SignedFourierWindow
