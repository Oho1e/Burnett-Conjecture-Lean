module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.SymbolSeminormDecay

@[expose] public section

/-! # Bounds for homogeneous jets on compact annuli -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open Metric Set
open scoped ContDiff Topology

theorem symbol_sphere_jet_to_annulus {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d N : ℕ) (r R : ℝ) (hr : 0 < r) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : X → ℝ) (_hs : ContDiffOn ℝ ∞ f {x | x ≠ 0})
      (_hh : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t ^ d * f x) (D : ℝ), 0 ≤ D →
      (∀ n : ℕ, n ≤ N → ∀ u ∈ sphere (0 : X) 1, ‖iteratedFDeriv ℝ n f u‖ ≤ D) →
      ∀ i : ℕ, i ≤ N → ∀ x : X, r ≤ ‖x‖ → ‖x‖ ≤ R → ‖iteratedFDeriv ℝ i f x‖ ≤ C * D := by
  let b := max 1 r⁻¹
  have b_ge_one : 1 ≤ b := le_max_left _ _
  refine ⟨R ^ d * b ^ N, mul_nonneg (pow_nonneg hR _) (pow_nonneg (zero_le_one.trans b_ge_one) _), ?_⟩
  intro f smooth homogeneous D hD sphere_bound i hi x inner_radius outer_radius
  let U : Set X := {x | x ≠ 0}
  have open_U : IsOpen U := isClosed_singleton.isOpen_compl
  have positive_norm : 0 < ‖x‖ := hr.trans_le inner_radius
  have nonzero : x ≠ 0 := norm_pos_iff.mp positive_norm
  let scale := ‖x‖⁻¹
  have positive_scale : 0 < scale := inv_pos.mpr positive_norm
  let T : X →L[ℝ] X := scale • ContinuousLinearMap.id ℝ X
  have T_apply (z : X) : T z = scale • z := rfl
  have scaled_nonzero : T x ∈ U := smul_ne_zero positive_scale.ne' nonzero
  have open_preimage := open_U.preimage T.continuous
  have order_le : (i : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have derivative := T.iteratedFDerivWithin_comp_right smooth open_U.uniqueDiffOn open_preimage.uniqueDiffOn
    (x := x) scaled_nonzero order_le
  rw [iteratedFDerivWithin_of_isOpen i open_preimage (show x ∈ T ⁻¹' U from scaled_nonzero),
    iteratedFDerivWithin_of_isOpen i open_U scaled_nonzero] at derivative
  have dilation_eq : f ∘ T = (scale ^ d) • f := funext (homogeneous _ positive_scale)
  have smooth_at : ContDiffAt ℝ i f x := (smooth.contDiffAt (open_U.mem_nhds nonzero)).of_le order_le
  rw [dilation_eq, iteratedFDeriv_const_smul_apply smooth_at] at derivative
  have operator_bound : ‖T‖ ≤ scale := T.opNorm_le_bound positive_scale.le (fun z => by
    rw [T_apply, norm_smul, Real.norm_of_nonneg positive_scale.le])
  have on_sphere : T x ∈ sphere (0 : X) 1 := by
    rw [mem_sphere, dist_zero_right, T_apply, norm_smul, Real.norm_of_nonneg positive_scale.le]
    exact inv_mul_cancel₀ positive_norm.ne'
  have scaled_bound : scale ^ d * ‖iteratedFDeriv ℝ i f x‖ ≤ D * scale ^ i := calc
    _ = ‖(scale ^ d) • iteratedFDeriv ℝ i f x‖ := by rw [norm_smul, Real.norm_of_nonneg (pow_nonneg positive_scale.le _)]
    _ ≤ ‖iteratedFDeriv ℝ i f (T x)‖ * ‖T‖ ^ i := by
      rw [derivative]
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ i f (T x)).norm_compContinuousLinearMap_le (fun _ => T)
    _ ≤ _ := mul_le_mul (sphere_bound i hi _ on_sphere) (pow_le_pow_left₀ (norm_nonneg _) operator_bound _)
      (pow_nonneg (norm_nonneg _) _) hD
  have scale_le : scale ≤ b := (inv_anti₀ hr inner_radius).trans (le_max_right _ _)
  have power_bound : scale ^ i ≤ b ^ N :=
    (pow_le_pow_left₀ positive_scale.le scale_le _).trans (pow_le_pow_right₀ b_ge_one hi)
  calc
    _ = ‖x‖ ^ d * (scale ^ d * ‖iteratedFDeriv ℝ i f x‖) := by
      simp only [← mul_assoc, ← mul_pow, scale, mul_inv_cancel₀ positive_norm.ne', one_pow, one_mul]
    _ ≤ R ^ d * (D * b ^ N) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) outer_radius _)
        (scaled_bound.trans (mul_le_mul_of_nonneg_left power_bound hD))
        (mul_nonneg (pow_nonneg positive_scale.le _) (norm_nonneg _)) (pow_nonneg hR _)
    _ = _ := by ring

end AnalysisFormalization.A02.FrequencySplit
