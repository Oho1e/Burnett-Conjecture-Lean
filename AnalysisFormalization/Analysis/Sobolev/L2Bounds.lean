module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

/-! # L² norm bounds from pointwise domination -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.X02.L2Bounds

open MeasureTheory Filter
open scoped Topology

abbrev Space := EuclideanSpace ℝ (Fin 4)

theorem norm_toLp_le_of_abs_le {f g : Space → ℝ}
    (hf : MemLp f 2 (volume : Measure Space)) (hg : MemLp g 2 volume)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, |f x| ≤ C * |g x|) :
    ‖hf.toLp f‖ ≤ C * ‖hg.toLp g‖ := by
  let hCg := hg.const_smul C
  calc
    _ ≤ ‖hCg.toLp (C • g)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hf.coeFn_toLp, hCg.coeFn_toLp] with x hfx hCgx
      rw [hfx, hCgx]
      change |f x| ≤ |C*g x|
      rw [abs_mul, abs_of_nonneg hC]
      exact h x
    _ = C * ‖hg.toLp g‖ := by
      change ‖(hg.const_smul C).toLp (C • g)‖ = _
      rw [MemLp.toLp_const_smul, norm_smul, Real.norm_of_nonneg hC]

theorem toLp_tendsto_zero_of_bound {ι : Type*} {l : Filter ι} {f : ι → Space → ℝ} {g : Space → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (volume : Measure Space)) (hg : MemLp g 2 volume)
    {C : ι → ℝ} (hC : ∀ i, 0 ≤ C i) (hCt : Tendsto C l (𝓝 0))
    (h : ∀ i x, |f i x| ≤ C i * |g x|) : Tendsto (fun i => (hf i).toLp (f i)) l (𝓝 0) := by
  apply squeeze_zero_norm fun i => norm_toLp_le_of_abs_le (hf i) hg (hC i) (h i)
  simpa only [zero_mul] using hCt.mul_const ‖hg.toLp g‖

end AnalysisFormalization.X02.L2Bounds
