module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Commutator.CanceledPairH1Bound

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

namespace AnalysisFormalization.V03

open Filter MeasureTheory AnalysisFormalization.Fourier AnalysisFormalization.Analysis.FirstOrderDyadic AnalysisFormalization.Analysis.SymmetricEnergy
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

private theorem scalarSchwartzProduct_L2_bound (r f : SchwartzMap Space ℂ) {U : ℝ} (hU : 0 ≤ U)
    (hValue : ∀ x, ‖r x‖ ≤ U) : ‖(scalarSchwartzProduct r f).toLp 2 volume‖ ≤ U * ‖f.toLp 2 volume‖ := by
  let g := scalarSchwartzProduct r f
  have hSq (u : SchwartzMap Space ℂ) : ‖u.toLp 2 volume‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
    rw [l2_norm_sq_integral]
    exact integral_congr_ae ((u.coeFn_toLp 2 volume).fun_comp fun z => ‖z‖ ^ 2)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hU (norm_nonneg _))).mp
  change ‖g.toLp 2 volume‖ ^ 2 ≤ (U * ‖f.toLp 2 volume‖) ^ 2
  rw [mul_pow, hSq, hSq, ← integral_const_mul]
  apply integral_mono ((g.memLp 2 volume).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    (((f.memLp 2 volume).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul _)
  intro x
  change ‖scalarSchwartzProduct r f x‖ ^ 2 ≤ U ^ 2 * ‖f x‖ ^ 2
  rw [scalarSchwartzProduct_apply, norm_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hValue x) (norm_nonneg _)) 2

/-- A fixed smooth coefficient and one undifferentiated small input suffice
for the cubic background terms in which no derivative hits the test. -/
theorem tendsto_cubicBackground_small_value_pair_zero
    (r : Space → ℂ) (u v k : ℕ → SchwartzMap Space ℂ) (R M : ℝ)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hr : ∀ x, ‖r x‖ ≤ R)
    (hrs : HasCompactSupport r) (hSmooth : ContDiff ℝ ∞ r)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hLim : Tendsto ε atTop (𝓝 0))
    (hu : ∀ n x, ‖u n x‖ ≤ ε n)
    (hv : ∀ n, ‖(v n).toLp 2 volume‖ ≤ M) (hk : ∀ n, ‖(k n).toLp 2 volume‖ ≤ M) :
    Tendsto (fun n => ∫ x, conj (k n x) * (r x * u n x * v n x)) atTop (𝓝 0) := by
  let c : SchwartzMap Space ℂ := hrs.toSchwartzMap hSmooth
  let P (n : ℕ) := scalarSchwartzProduct (scalarSchwartzProduct c (u n)) (v n)
  have hS (n : ℕ) (x : Space) : ‖scalarSchwartzProduct c (u n) x‖ ≤ R * ε n := by
    rw [scalarSchwartzProduct_apply, norm_mul]
    exact mul_le_mul (hr x) (hu n x) (norm_nonneg _) hR
  have hP (n : ℕ) : ‖(P n).toLp 2 volume‖ ≤ (R * ε n) * M :=
    (scalarSchwartzProduct_L2_bound _ _ (mul_nonneg hR (hε n)) (hS n)).trans
      (mul_le_mul_of_nonneg_left (hv n) (mul_nonneg hR (hε n)))
  have hPair (n : ℕ) :
      ⟪schwartzTestEquiv (k n), schwartzTestEquiv (P n)⟫_ℂ =
        ∫ x, conj (k n x) * (r x * u n x * v n x) := by
    rw [schwartzTestEquiv_inner]
    apply integral_congr_ae
    filter_upwards with x
    have hc : c x = r x := rfl
    simp only [RCLike.inner_apply', P, scalarSchwartzProduct_apply, hc]
  apply squeeze_zero_norm (a := fun n => M * ((R * ε n) * M))
  · intro n
    rw [← hPair n]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hk n) (hP n) (norm_nonneg _) hM)
  · simpa only [mul_zero, zero_mul] using (((hLim.const_mul R).mul_const M).const_mul M)

end AnalysisFormalization.V03
