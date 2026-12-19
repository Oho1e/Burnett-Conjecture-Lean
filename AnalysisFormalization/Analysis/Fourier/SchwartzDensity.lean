module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Schwartz approximation in complex L² -/

noncomputable section

namespace AnalysisFormalization.Fourier

open MeasureTheory Filter Metric Set
open scoped ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem norm_toLp_le_of_norm_le {f g : V → ℂ}
    (hf : MemLp f 2 (volume : Measure V)) (hg : MemLp g 2 volume)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C * ‖g x‖) :
    ‖hf.toLp f‖ ≤ C * ‖hg.toLp g‖ := by
  have scaled := hg.const_smul C
  calc
    ‖hf.toLp f‖ ≤ ‖scaled.toLp (C • g)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hf.coeFn_toLp, scaled.coeFn_toLp] with x hx hy
      rw [hx, hy, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]
      exact h x
    _ = C * ‖hg.toLp g‖ := by
      change ‖C • hg.toLp g‖ = _
      rw [norm_smul, Real.norm_of_nonneg hC]

/-- Cut off a uniform smooth approximation to control its whole-space L² error. -/
theorem exists_schwartz_dist_lt_of_continuous_compactSupport
    {g : V → ℂ} (hgc : Continuous g) (hgs : HasCompactSupport g)
    (hg : MemLp g 2 (volume : Measure V)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : SchwartzMap V ℂ, dist (hg.toLp g) (q.toLp 2 volume) < ε := by
  obtain ⟨R, hR, hsupport⟩ := hgs.isBounded.subset_closedBall_lt 0 (0 : V)
  let cutoff : ContDiffBump (0 : V) := ⟨R, R + 1, hR, by linarith⟩
  let B : SchwartzMap V ℂ :=
    (cutoff.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp cutoff.contDiff)
  let δ : ℝ := ε / (‖B.toLp 2 volume‖ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨h, hsmooth, hclose⟩ :=
    (hgs.uniformContinuous_of_continuous hgc).exists_contDiff_dist_le hδ
  let q : SchwartzMap V ℂ :=
    ((cutoff.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right).toSchwartzMap
      ((Complex.ofRealCLM.contDiff.comp cutoff.contDiff).mul hsmooth)
  have cutoff_eq (x : V) : (cutoff x : ℂ) * g x = g x := by
    by_cases hx : x ∈ tsupport g
    · rw [cutoff.one_of_mem_closedBall (hsupport hx), Complex.ofReal_one, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have pointwise (x : V) : ‖q x - g x‖ ≤ δ * ‖B x‖ := by
    change ‖(cutoff x : ℂ) * h x - g x‖ ≤ δ * ‖(cutoff x : ℂ)‖
    rw [← cutoff_eq x, ← mul_sub, norm_mul, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using (hclose x).le)
      (norm_nonneg _)
  have error : ‖q.toLp 2 volume - hg.toLp g‖ ≤ δ * ‖B.toLp 2 volume‖ :=
    norm_toLp_le_of_norm_le ((q.memLp 2 volume).sub hg) (B.memLp 2 volume) hδ.le pointwise
  have strict : δ * ‖B.toLp 2 volume‖ < ε := by
    change ε / (‖B.toLp 2 volume‖ + 1) * ‖B.toLp 2 volume‖ < ε
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) hε
  refine ⟨q, ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact error.trans_lt strict

/-- Schwartz functions are dense in complex L² for Euclidean volume. -/
theorem schwartz_toLp_denseRange :
    DenseRange (fun f : SchwartzMap V ℂ => f.toLp 2 (volume : Measure V)) :=
  SchwartzMap.denseRange_toLpCLM (E := V) (F := ℂ)
    (p := 2) (μ := (volume : Measure V)) ENNReal.ofNat_ne_top

end AnalysisFormalization.Fourier
