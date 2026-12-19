module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.JointDyadicWindows

@[expose] public section

/-! # Uniform trilinear sums of integer-indexed radial windows -/

set_option autoImplicit false
set_option maxHeartbeats 4200000

noncomputable section

namespace AnalysisFormalization.A05

open AnalysisFormalization.Analysis.ShiftedFourierWindow
open AnalysisFormalization.Analysis.SignedFourierWindow
open AnalysisFormalization.A02.FrequencySplit
open Finset MeasureTheory
open scoped ENNReal

private theorem integer_radial_dilations {n : ℕ} (j : Fin n ↪ ℤ) :
    ∃ (base : ℝ) (k : Fin n ↪ ℕ), 0 < base ∧
      ∀ i, (2 : ℝ) ^ (k i) * base = (2 : ℝ) ^ (-j i) := by
  let N := Finset.univ.sup (fun i : Fin n => (j i).natAbs)
  have upper (i : Fin n) : j i ≤ (N : ℤ) :=
    Int.le_natAbs.trans (by exact_mod_cast Finset.le_sup (f := fun i : Fin n => (j i).natAbs) (mem_univ i))
  let k (i : Fin n) := ((N : ℤ) - j i).toNat
  have hcast (i : Fin n) : (k i : ℤ) = (N : ℤ) - j i :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (upper i))
  have injective_k : Function.Injective k := by
    intro i l eq
    have eq_int := congrArg Int.ofNat eq
    change (k i : ℤ) = (k l : ℤ) at eq_int
    rw [hcast i, hcast l] at eq_int
    exact j.injective (by omega)
  refine ⟨(2 : ℝ) ^ (-(N : ℤ)), ⟨k, injective_k⟩, by positivity, ?_⟩
  intro i
  change (2 : ℝ) ^ (k i) * (2 : ℝ) ^ (-(N : ℤ)) = _
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hcast i]
  congr 2
  omega

private theorem triLpMass_three_finite (f g h : SchwartzMap E ℂ) : triLpMass f g h 3 3 3 < ⊤ := by
  have finite (k : SchwartzMap E ℂ) :
      eLpNorm (k : E → ℂ) (ENNReal.ofReal 3) (volume : Measure E) < ⊤ :=
    (k.memLp (ENNReal.ofReal 3) (volume : Measure E)).eLpNorm_lt_top
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (finite f) (finite g)) (finite h)

/-- The cubic window estimate is uniform over an arbitrary finite choice
of integer dyadic scales. The first two factors may have different dilation
ratios and shifts. The third factor has its own positive scales. -/
theorem integer_radial_window_trilinear_bound
    (a b d : SchwartzMap E ℂ) (ha : HasCompactSupport (a : E → ℂ))
    (hb : HasCompactSupport (b : E → ℂ)) (ca : ∀ ξ, a ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2)
    (cb : ∀ ξ, b ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (t u : ℝ), 0 < t → 0 < u → ∀ (q v : E) (n : ℕ) (j : Fin n ↪ ℤ)
      (sc : Fin n → ℝ), (∀ i, 0 < sc i) → ∀ (f g h : SchwartzMap E ℂ),
      let T (i : Fin n) (x : E) :=
        shiftedWindowOperator a f ((2 : ℝ) ^ (-j i) * t) q x *
          shiftedWindowOperator b g ((2 : ℝ) ^ (-j i) * u) v x *
          shiftedWindowOperator d h (sc i) 0 x
      (∀ i, Integrable (T i)) ∧
        ‖∑ i, ∫ x, T i x‖ₑ ≤
          C * ENNReal.ofReal (1 + ‖q‖) * ENNReal.ofReal (1 + ‖v‖) * triLpMass f g h 3 3 3 := by
  let p := ENNReal.ofReal (3 : ℝ)
  let pairExponent := (p⁻¹ + p⁻¹)⁻¹
  let _ : ENNReal.HolderTriple p p pairExponent := ENNReal.HolderTriple.of p p
  let _ : ENNReal.HolderTriple pairExponent p 1 := ⟨by
    change pairExponent⁻¹ + p⁻¹ = (1 : ℝ≥0∞)⁻¹
    simp only [pairExponent, inv_inv, inv_one, p, ENNReal.ofReal_ofNat]
    have finite_inv : (3 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
    have finite_pair := ENNReal.add_ne_top.mpr ⟨finite_inv, finite_inv⟩
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨finite_pair, finite_inv⟩)
      ENNReal.one_ne_top).mp
    rw [ENNReal.toReal_add finite_pair finite_inv, ENNReal.toReal_add finite_inv finite_inv]
    norm_num⟩
  obtain ⟨C, hC, natural_bound⟩ := two_annular_one_low a b d ha hb ca cb 3 3 3
    (by norm_num) (by norm_num) (by norm_num) pairExponent
  refine ⟨C, hC, ?_⟩
  intro t u ht hu q v n j sc hsc f g h T
  obtain ⟨base, k, hbase, scales⟩ := integer_radial_dilations j
  have window_at_index (c F : SchwartzMap E ℂ) (r : ℝ) (hr : 0 < r) (y x : E) (i : Fin n) :
      kernelApply (annularKernel c (base * r) y (k i)) F x =
        shiftedWindowOperator c F ((2 : ℝ) ^ (-j i) * r) y x := by
    have scale : (2 : ℝ) ^ (k i) * (base * r) = (2 : ℝ) ^ (-j i) * r := by
      rw [← mul_assoc, scales i]
    rw [← scale, shifted_window_physical _ _ _ (mul_pos (by positivity) (mul_pos hbase hr))]
    rfl
  let bound := C * ENNReal.ofReal (1 + ‖q‖) * ENNReal.ofReal (1 + ‖v‖) * triLpMass f g h 3 3 3
  have pointwise_conversion (x : E) :
      ENNReal.ofReal (∑ i : Fin n, ‖kernelApply (annularKernel a (base * t) q (k i)) f x‖ *
          ‖kernelApply (annularKernel b (base * u) v (k i)) g x‖ *
          ‖shiftedWindowOperator d h (sc i) 0 x‖) = ∑ i : Fin n, ‖T i x‖ₑ := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    apply Finset.sum_congr rfl
    intro i _
    rw [window_at_index a f t ht q x i, window_at_index b g u hu v x i]
    simp only [T, eNorm_mul, ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  have sum_bound : (∫⁻ x, ∑ i : Fin n, ‖T i x‖ₑ) ≤ bound := by
    have estimate := natural_bound (base * t) (base * u) (mul_pos hbase ht) (mul_pos hbase hu)
      q v 0 n k k sc hsc f g h (f.memLp _) (g.memLp _)
    simp_rw [pointwise_conversion] at estimate
    simpa only [bound, triLpMass, norm_zero, add_zero, one_pow, ENNReal.ofReal_one, mul_one,
      mul_assoc] using estimate
  have continuous_term (i : Fin n) : Continuous (T i) :=
    ((shiftedWindow_continuous a f _ (mul_pos (by positivity) ht) q).mul
      (shiftedWindow_continuous b g _ (mul_pos (by positivity) hu) v)).mul
        (shiftedWindow_continuous d h _ (hsc i) 0)
  have finite_bound : bound < ⊤ :=
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
      (triLpMass_three_finite f g h)
  refine ⟨fun i => ⟨(continuous_term i).aestronglyMeasurable, ?_⟩, ?_⟩
  · have term_le_sum (x : E) : ‖T i x‖ₑ ≤ ∑ l : Fin n, ‖T l x‖ₑ :=
      Finset.single_le_sum (f := fun l : Fin n => ‖T l x‖ₑ) (fun _ _ => zero_le) (mem_univ i)
    have le_integral : (∫⁻ x : E, ‖T i x‖ₑ) ≤ ∫⁻ x : E, ∑ l : Fin n, ‖T l x‖ₑ :=
      lintegral_mono term_le_sum
    exact (le_integral.trans sum_bound).trans_lt finite_bound
  · calc
      _ ≤ ∑ i, ‖∫ x, T i x‖ₑ := eNorm_sum_le _ _
      _ ≤ ∑ i, ∫⁻ x, ‖T i x‖ₑ :=
        Finset.sum_le_sum fun i _ => eNorm_integral_le_lintegral_eNorm (T i)
      _ = ∫⁻ x, ∑ i, ‖T i x‖ₑ :=
        (lintegral_finsetSum _ fun i _ => (continuous_term i).measurable.eNorm).symm
      _ ≤ _ := sum_bound

end AnalysisFormalization.A05
