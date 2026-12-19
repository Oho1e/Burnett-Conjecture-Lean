module

public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonCancellation
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section

/-! # Extension of convolution from Schwartz inputs to L² -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open AnalysisFormalization.Fourier MeasureTheory Filter Topology ComplexConjugate
open scoped ENNReal

theorem kernelApply_as_inner (K : Space → ℂ) (hk : MemLp K 2 volume) (x : Space) :
    ∃ k : ComplexL2 Space, ∀ (f : Space → ℂ) (hf : MemLp f 2 volume),
      kernelApply K f x = inner ℂ k (hf.toLp f) := by
  let reflected (y : Space) := conj (K (x-y))
  have mem : MemLp reflected 2 volume := (hk.comp_measurePreserving (volume.measurePreserving_sub_left x)).star
  refine ⟨mem.toLp reflected, ?_⟩
  intro f hf
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mem.coeFn_toLp, hf.coeFn_toLp] with y hr hf'
  simp [hr, hf', reflected, mul_comm]

theorem kernelApply_L2_extension (K : Space → ℂ) (hk : MemLp K 2 volume)
    (B : ℝ) (hB : 0 ≤ B) (test : ∀ f : SchwartzMap Space ℂ, ∃ u : ComplexL2 Space,
      (u : Space → ℂ) =ᵐ[volume] kernelApply K f ∧ ‖u‖ ≤ B*‖f.toLp 2 volume‖)
    (f : Space → ℂ) (hf : MemLp f 2 volume) :
    eLpNorm (kernelApply K f) 2 volume ≤ ENNReal.ofReal B * eLpNorm f 2 volume := by
  classical
  obtain ⟨v, in_range, convergence⟩ := mem_closure_iff_seq_limit.mp (schwartz_toLp_denseRange (hf.toLp f))
  choose s representatives using in_range
  have eq (n : ℕ) : (s n).toLp 2 volume = v n := representatives n
  choose u equal_ae bound using fun n => test (s n)
  have pointwise (x : Space) : Tendsto (fun n => kernelApply K (s n) x) atTop (𝓝 (kernelApply K f x)) := by
    obtain ⟨k, representation⟩ := kernelApply_as_inner K hk x
    have input_inner (n : ℕ) : kernelApply K (s n) x = inner ℂ k (v n) := by
      rw [← eq n]
      exact representation _ ((s n).memLp 2 volume)
    simp_rw [input_inner, representation f hf]
    exact tendsto_const_nhds.inner convergence
  have measurable (n : ℕ) : AEStronglyMeasurable (kernelApply K (s n)) (volume : Measure Space) :=
    (Lp.aestronglyMeasurable (u n)).congr (equal_ae n)
  have convergence_ae : ∀ᵐ x ∂(volume : Measure Space),
      Tendsto (fun n => kernelApply K (s n) x) atTop (𝓝 (kernelApply K f x)) := Eventually.of_forall pointwise
  have measurable_limit := aestronglyMeasurable_of_tendsto_ae atTop measurable convergence_ae
  have lower := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) measurable (kernelApply K f) measurable_limit convergence_ae
  have upper (n : ℕ) : eLpNorm (kernelApply K (s n)) 2 volume ≤ ENNReal.ofReal (B*‖v n‖) := by
    rw [← eLpNorm_congr_ae (equal_ae n), ← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((bound n).trans_eq (by rw [eq n]))
  have lim : Tendsto (fun n => ENNReal.ofReal (B*‖v n‖)) atTop (𝓝 (ENNReal.ofReal (B*‖hf.toLp f‖))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul convergence.norm)
  refine lower.trans ((Filter.liminf_le_liminf (Eventually.of_forall upper)).trans_eq ?_)
  rw [lim.liminf_eq, ENNReal.ofReal_mul hB, ofReal_norm, Lp.eNorm_toLp]

end AnalysisFormalization.Analysis.SignedFourierWindow
