module

public import AnalysisFormalization.Analysis.GaugeProjection.CoefficientCutoff
public import AnalysisFormalization.Analysis.GaugeProjection.SmoothLipschitzApproximation
public import AnalysisFormalization.Analysis.Sobolev.SchwartzHminusDual

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3500000

noncomputable section

namespace AnalysisFormalization.A08

open Filter Set Metric AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.P01
open scoped ContDiff NNReal Topology

/-- The plateau radius for the spatial coefficient cutoff is independent
of its smooth input. This allows the input to vary with the radius. -/
private theorem projectionCoefficientCutoff_uniform_plateau (x : E) :
    ∀ᶠ n : ℕ in atTop, ∀ (g : E → ℂ) (hg : ContDiff ℝ ∞ g),
      projectionCoefficientCutoff g hg n x = g x - g 0 := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn g hg
  have hr : ‖x‖ ≤ CMBilinearDual.inputCutoffRadius n := by
    unfold CMBilinearDual.inputCutoffRadius
    exact hN.trans (le_trans (by exact_mod_cast hn) (le_add_of_nonneg_right zero_le_one))
  have hscale := CMBilinearDual.inputCutoffRadius_pos n
  let y := (CMBilinearDual.inputCutoffRadius n)⁻¹ • x
  have h : ‖y‖ ≤ 1 := by
    change ‖(CMBilinearDual.inputCutoffRadius n)⁻¹ • x‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hscale.le), ← div_eq_inv_mul]
    exact (div_le_one hscale).mpr hr
  have hOne : mikhlinBall y = 1 :=
    mikhlinBall.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr h)
  change CMBilinearDual.schwartzBump mikhlinBall y * (g x - g 0) = _
  rw [CMBilinearDual.schwartzBump_apply, hOne, Complex.ofReal_one, one_mul]

/-- Real Schwartz coefficients with a fixed Lipschitz cost approximate
any actual globally Lipschitz coefficient modulo its constant at zero. -/
theorem exists_realSchwartz_normalized_Lipschitz_approximation :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ (d : E → ℝ) (L : ℝ≥0), LipschitzWith L d →
      ∃ v : ℕ → SchwartzMap E ℝ,
        (∀ n, v n 0 = 0) ∧
        (∀ n, LipschitzWith (C * L) (v n)) ∧
        ∀ x : E, Tendsto (fun n => v n x) atTop (𝓝 (d x - d 0)) := by
  refine ⟨projectionCoefficientCutoffConstant, le_add_of_nonneg_right (by positivity), ?_⟩
  intro d L hL
  let f (x : E) : ℂ := d x
  have hf : LipschitzWith L f := by
    change LipschitzWith L (Complex.ofReal ∘ d)
    simpa only [one_mul] using Complex.isometry_ofReal.lipschitzWith.comp hL
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g hg hLip hClose using fun n => exists_smooth_lipschitz_approximation f L hf (ε n) (hε n)
  let cut (n : ℕ) := projectionCoefficientCutoff (g n) (hg n) n
  let v (n : ℕ) : SchwartzMap E ℝ := (cut n).postcompCLM Complex.reCLM
  have hZero (n : ℕ) : v n 0 = 0 := by
    have h := projectionCoefficientCutoff_norm_le (g n) (hg n) n 0
    rw [sub_self, norm_zero] at h
    change (cut n 0).re = 0
    exact congrArg Complex.re (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have hBound (n : ℕ) : LipschitzWith (projectionCoefficientCutoffConstant * L) (v n) := by
    apply lipschitzWith_iff_norm_sub_le.2
    intro x y
    change ‖(cut n x).re - (cut n y).re‖ ≤ _
    rw [← Complex.sub_re, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans
      ((projectionCoefficientCutoff_lipschitz (g n) (hg n) L (hLip n) n).norm_sub_le x y)
  have hgLimit (x : E) : Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hClose n x) ?_
    simpa only [mul_zero] using hεlim.const_mul (L : ℝ)
  refine ⟨v, hZero, hBound, fun x => ?_⟩
  have hd := Complex.continuous_re.continuousAt.tendsto.comp ((hgLimit x).sub (hgLimit 0))
  have hConverge : Tendsto (fun n => (g n x - g n 0).re) atTop (𝓝 (d x - d 0)) := by
    simpa only [Function.comp_def, Complex.sub_re, f, Complex.ofReal_re] using hd
  refine hConverge.congr' ?_
  filter_upwards [projectionCoefficientCutoff_uniform_plateau x] with n hn
  exact congrArg Complex.re (hn (g n) (hg n)).symm

end AnalysisFormalization.A08
