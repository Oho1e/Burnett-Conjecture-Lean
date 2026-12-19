module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

@[expose] public section

/-! # From uniform bounds to the norm of restricted L∞ -/

noncomputable section

namespace AnalysisFormalization.Analysis

open Filter MeasureTheory
open scoped Topology ENNReal

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]

theorem norm_toLp_top_le_of_ae_bound {μ : Measure X} {f : X → F}
    (hf : MemLp f ∞ μ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖hf.toLp f‖ ≤ C := by
  rw [Lp.norm_toLp, eLpNorm_exponent_top hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound hb)

theorem norm_toLp_top_restrict_le {μ : Measure X} {K : Set X}
    (hK : MeasurableSet K) {f : X → F} (hf : MemLp f ∞ (μ.restrict K))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x ∈ K, ‖f x‖ ≤ C) :
    ‖hf.toLp f‖ ≤ C :=
  norm_toLp_top_le_of_ae_bound hf hC ((ae_restrict_mem hK).mono hb)

theorem tendsto_toLp_top_of_uniformlyOn_zero {ι : Type*} {l : Filter ι}
    {μ : Measure X} {K : Set X} (hK : MeasurableSet K) (f : ι → X → F)
    (hf : ∀ i, MemLp (f i) ∞ (μ.restrict K))
    (hu : TendstoUniformlyOn f (fun _ => 0) l K) :
    Tendsto (fun i => (hf i).toLp (f i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε / 2) (half_pos hε)] with i hi
  have norm_bound (x : X) (hx : x ∈ K) : ‖f i x‖ ≤ ε / 2 := by
    simpa only [dist_zero_left, Pi.zero_apply] using (hi x hx).le
  rw [dist_zero_right]
  exact (norm_toLp_top_restrict_le hK (hf i) (half_pos hε).le norm_bound).trans_lt (half_lt_self hε)

end AnalysisFormalization.Analysis
