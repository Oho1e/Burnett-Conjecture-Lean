module

public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.MikhlinFinite
public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.MikhlinStrong

@[expose] public section

/-! # Homogeneous multiplier bounds on L² ∩ Lᵖ -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open AnalysisFormalization.Analysis.SignedFourierWindow
open AnalysisFormalization.Fourier
open Finset MeasureTheory Filter
open scoped Topology ContDiff ENNReal

/-- The whole-space L² multiplier has a uniform Lᵖ bound on the intersection. -/
theorem homogeneous_multiplier_intersection_bound (m : E → ℝ)
    (hm : ContDiffOn ℝ ∞ m {ξ | ξ ≠ 0}) (hh : ∀ t : ℝ, 0 < t → ∀ ξ, m (t • ξ) = m ξ)
    (M : BoundedSymbol E) (hM : ∀ ξ, M ξ = (m ξ : ℂ)) (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (f : E → ℂ) (hf : MemLp f 2 volume),
      MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (fourierMultiplier M (hf.toLp f) : E → ℂ) (ENNReal.ofReal p) volume ≤
        C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨a, profile, compact, cut⟩ := mikhlin_profile_exists m hm
  obtain ⟨C, finite_C, bound⟩ := signed_window_all_Lp a compact cut p hp
  refine ⟨C, finite_C, ?_⟩
  intro f hf hfp
  let t (N : ℕ) := ((2 : ℝ) ^ N)⁻¹
  have positive (N : ℕ) : 0 < t N := inv_pos.mpr (pow_pos (by norm_num) _)
  let I (N : ℕ) := range (N + N)
  let A (N : ℕ) := mikhlinBands a cut (t N) (positive N) (I N)
  let F := hf.toLp f
  have stabilize : ∀ᵐ ξ ∂(volume : Measure E), ∀ᶠ N : ℕ in atTop, A N ξ = M ξ := by
    filter_upwards [(Set.countable_singleton (0 : E)).ae_notMem volume] with ξ hξ
    have nonzero : ξ ≠ 0 := by simpa only [Set.mem_singleton_iff] using hξ
    filter_upwards [mikhlin_scale_partition m hh a profile ξ nonzero] with n hn
    simpa only [A, t, I, mikhlinBands_eval, hM, bandFactor] using hn
  have convergence := mikhlin_strong_L2 M A (2 * SchwartzMap.seminorm ℝ 0 0 a)
    (fun n ξ => (A n).norm_le ξ) stabilize F
  obtain ⟨ns, _, ae_limit⟩ := (tendstoInMeasure_of_tendsto_Lp convergence).exists_seq_tendsto_ae
  have approximation_bound (n : ℕ) :
      eLpNorm (fourierMultiplier (A n) F : E → ℂ) (ENNReal.ofReal p) volume ≤
        C * eLpNorm f (ENNReal.ofReal p) volume := by
    rw [eLpNorm_congr_ae (mikhlinBands_all_L2 a compact cut (t n) (positive n) (I n) f hf)]
    simpa using bound (t n) (positive n) 0 (I n) (fun _ => 1) (by simp) f hfp
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p)
    (fun n => Lp.aestronglyMeasurable (fourierMultiplier (A (ns n)) F)) _
    (Lp.aestronglyMeasurable (fourierMultiplier M F)) ae_limit).trans ?_
  exact (liminf_le_liminf (Eventually.of_forall fun n => approximation_bound (ns n))).trans_eq (liminf_const _)

end AnalysisFormalization.A02.FrequencySplit
