module

public import AnalysisFormalization.Counterexamples.HarmonicShear.Geometry

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.CausalTransportResults

open Set AnalysisFormalization.Geometry.ConnectionDifference AnalysisFormalization.HarmonicShear

/-- In the fixed Minkowski coordinates, the closed future cone is a norm inequality. -/
theorem minkowski_future_iff (v : CoordinateSpace) :
    (minkowski v v ≤ 0 ∧ minkowski (EuclideanSpace.single 0 1) v ≤ 0) ↔
      ‖v‖ ≤ Real.sqrt 2 * v 0 := by
  have hform : minkowski v v = ‖v‖ ^ 2 - 2 * (v 0) ^ 2 := by
    change minkowskiPair v v = _
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [minkowskiPair, Real.norm_eq_abs, sq_abs]
    ring
  have htime : minkowski (EuclideanSpace.single 0 1) v = -v 0 := by
    change minkowskiPair _ _ = _
    norm_num [minkowskiPair, EuclideanSpace.single, PiLp.single_apply, Fin.ext_iff]
  rw [hform, htime, neg_nonpos]
  constructor
  · rintro ⟨hquad, ht⟩
    apply (sq_le_sq₀ (norm_nonneg v) (mul_nonneg (Real.sqrt_nonneg _) ht)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  · intro h
    have hn := (norm_nonneg v).trans h
    have hs := (sq_le_sq₀ (norm_nonneg v) hn).mpr h
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hs
    exact ⟨sub_nonpos.mpr hs, (mul_nonneg_iff_of_pos_left (Real.sqrt_pos.2 (by norm_num))).mp hn⟩

/-- A curve whose one-sided velocities lie in the closed future cone has future-causal
endpoint displacement. The comparison function is its elapsed coordinate time times `√2`. -/
theorem minkowski_curve_endpoints {a b : ℝ} (hab : a < b) (γ : ℝ → CoordinateSpace)
    (h : ∀ t ∈ Icc a b, ∃ v : CoordinateSpace,
      HasDerivWithinAt γ v (Icc a b) t ∧ ‖v‖ ≤ Real.sqrt 2 * v 0) :
    ‖γ b - γ a‖ ≤ Real.sqrt 2 * (γ b 0 - γ a 0) := by
  choose! v hv hcone using h
  have hc : ContinuousOn γ (Icc a b) := fun t ht => (hv t ht).continuousWithinAt
  have hright (t : ℝ) (ht : t ∈ Ico a b) : HasDerivWithinAt γ (v t) (Ici t) t :=
    (hv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  let T : CoordinateSpace →L[ℝ] ℝ := EuclideanSpace.proj 0
  apply image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun t => γ t - γ a) (f' := v)
    (B := fun t => Real.sqrt 2 * (T (γ t) - T (γ a))) (B' := fun t => Real.sqrt 2 * T (v t))
    (hc.sub continuousOn_const) (fun t ht => (hright t ht).sub_const _) (by simp)
    (continuousOn_const.mul ((T.continuous.comp_continuousOn hc).sub continuousOn_const))
    (fun t ht => ((T.hasFDerivAt.comp_hasDerivWithinAt t (hright t ht)).sub_const _).const_mul _)
    (fun t ht => hcone t (Ico_subset_Icc_self ht)) (right_mem_Icc.mpr hab.le)

end AnalysisFormalization.CausalTransportResults
