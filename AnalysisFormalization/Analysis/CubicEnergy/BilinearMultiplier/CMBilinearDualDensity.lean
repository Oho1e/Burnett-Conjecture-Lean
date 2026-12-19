module

public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit.CMBilinearDual

open MeasureTheory Metric Set
open scoped ContDiff ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- A real compact smooth bump, regarded as a complex Schwartz function. -/
def schwartzBump {c : V} (b : ContDiffBump c) : SchwartzMap V ℂ :=
  (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

theorem schwartzBump_apply {c : V} (b : ContDiffBump c) (x : V) :
    schwartzBump b x = (b x : ℂ) := rfl

variable [MeasurableSpace V] [BorelSpace V]

private theorem exists_schwartz_dist_lt
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : V → ℂ} (hc : Continuous f)
    (hs : HasCompactSupport f) (hf : MemLp f p (volume : Measure V))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : SchwartzMap V ℂ, dist (hf.toLp f) (g.toLp p volume) < ε := by
  obtain ⟨R, hR, hsupport⟩ := hs.isBounded.subset_closedBall_lt 0 (0 : V)
  let b : ContDiffBump (0 : V) := ⟨R, R + 1, hR, by linarith⟩
  let B := schwartzBump b
  let size := ‖B.toLp p volume‖
  have scale_pos : 0 < size + 1 := by dsimp [size]; positivity
  let δ := ε / (size + 1)
  have hδ : 0 < δ := div_pos hε scale_pos
  obtain ⟨u, hu, hclose⟩ := (hs.uniformContinuous_of_continuous hc).exists_contDiff_dist_le hδ
  let g : SchwartzMap V ℂ :=
    ((b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right).toSchwartzMap
      ((Complex.ofRealCLM.contDiff.comp b.contDiff).mul hu)
  have fixed (x : V) : (b x : ℂ) * f x = f x := by
    by_cases hx : x ∈ tsupport f
    · rw [b.one_of_mem_closedBall (hsupport hx), Complex.ofReal_one, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have pointwise (x : V) : ‖g x - f x‖ ≤ δ * ‖B x‖ := calc
    _ = ‖B x‖ * ‖u x - f x‖ := by
      have identity : g x - f x = B x * (u x - f x) := by
        change (b x : ℂ) * u x - f x = (b x : ℂ) * (u x - f x)
        rw [mul_sub, fixed x]
      rw [identity, norm_mul]
    _ ≤ ‖B x‖ * δ := mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using (hclose x).le)
      (norm_nonneg _)
    _ = _ := mul_comm _ _
  have hbound :
      eLpNorm ((g : V → ℂ) - f) p volume ≤ ENNReal.ofReal δ * eLpNorm (B : V → ℂ) p volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((g.memLp p volume).sub hf).aestronglyMeasurable
      (Filter.Eventually.of_forall pointwise) p
  have hfinite : ENNReal.ofReal δ * eLpNorm (B : V → ℂ) p volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (B.eLpNorm_lt_top p volume).ne
  have lp_error : dist (hf.toLp f) (g.toLp p volume) ≤ δ * size := by
    rw [dist_comm, dist_eq_norm]
    change ‖(g.memLp p volume).toLp (g : V → ℂ) - hf.toLp f‖ ≤ _
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
    simpa only [size, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le,
      ← SchwartzMap.norm_toLp] using ENNReal.toReal_mono hfinite hbound
  have exact_scale : δ * (size + 1) = ε := div_mul_cancel₀ ε scale_pos.ne'
  exact ⟨g, lp_error.trans_lt (by nlinarith only [exact_scale, hδ])⟩

/-- Actual Schwartz functions are dense in each finite normed Lᵖ on V. -/
theorem schwartz_toLp_denseRange (p : ℝ≥0∞) (hp : p ≠ ⊤) [Fact (1 ≤ p)] :
    DenseRange (fun f : SchwartzMap V ℂ => f.toLp p (volume : Measure V)) := by
  apply Metric.denseRange_iff.mpr
  intro f ε hε
  have εhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨g, hgs, hdist, hgc, hg⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le hp
      (ENNReal.ofReal_ne_zero_iff.mpr εhalf)
  have hfg : dist f (hg.toLp g) ≤ ε / 2 := by
    rw [dist_eq_norm, ← Lp.toLp_coeFn f (Lp.memLp f), ← MemLp.toLp_sub, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal εhalf.le hdist
  obtain ⟨q, hq⟩ := exists_schwartz_dist_lt p hgc hgs hg εhalf
  refine ⟨q, (dist_triangle f (hg.toLp g) (q.toLp p volume)).trans_lt ?_⟩
  calc
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hfg hq
    _ = ε := add_halves ε

end AnalysisFormalization.A02.FrequencySplit.CMBilinearDual
