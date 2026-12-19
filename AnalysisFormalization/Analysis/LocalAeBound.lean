module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

/-! # Local pointwise bounds from almost-everywhere bounds -/

noncomputable section

namespace AnalysisFormalization.Analysis.LocalAeBound

open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {X F : Type*} [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup F]

theorem le_on_open_of_ae_restrict_of_local_pos
    (μ : Measure X) {O S : Set X} (hO : IsOpen O) (hOS : O ⊆ S)
    (hpos : ∀ V : Set X, IsOpen V → V ⊆ O → V.Nonempty → μ V ≠ 0)
    {f : X → ℝ} (hf : ContinuousOn f O) {C : ℝ}
    (hb : ∀ᵐ x ∂μ.restrict S, f x ≤ C) : ∀ x ∈ O, f x ≤ C := by
  let violation := {x | x ∈ O ∧ C < f x}
  have zero : μ violation = 0 := by
    have bound_on_O := ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset hOS hb)
    simpa only [violation, ae_iff, Classical.not_imp, not_le] using bound_on_O
  have open_violation : IsOpen violation := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have neighborhood := hO.mem_nhds hx.1
    change O ∩ {y | C < f y} ∈ 𝓝 x
    exact inter_mem neighborhood ((hf.continuousAt neighborhood) (isOpen_Ioi.mem_nhds hx.2))
  intro x hx
  by_contra fails
  exact hpos violation open_violation (fun _ hy => hy.1) ⟨x, hx, lt_of_not_ge fails⟩ zero

theorem norm_le_on_of_ae_restrict_of_local_pos
    (μ : Measure X) {K O S : Set X} (hO : IsOpen O) (hKO : K ⊆ O) (hOS : O ⊆ S)
    (hpos : ∀ V : Set X, IsOpen V → V ⊆ O → V.Nonempty → μ V ≠ 0)
    {f : X → F} (hf : ContinuousOn (fun x => ‖f x‖) O) {C : ℝ}
    (hb : ∀ᵐ x ∂μ.restrict S, ‖f x‖ ≤ C) : ∀ x ∈ K, ‖f x‖ ≤ C :=
  fun x hx => le_on_open_of_ae_restrict_of_local_pos μ hO hOS hpos hf hb x (hKO hx)

theorem norm_le_on_of_ae_restrict
    (μ : Measure X) [μ.IsOpenPosMeasure] {K O S : Set X}
    (hO : IsOpen O) (hKO : K ⊆ O) (hOS : O ⊆ S)
    {f : X → F} (hf : ContinuousOn (fun x => ‖f x‖) O) {C : ℝ}
    (hb : ∀ᵐ x ∂μ.restrict S, ‖f x‖ ≤ C) : ∀ x ∈ K, ‖f x‖ ≤ C :=
  norm_le_on_of_ae_restrict_of_local_pos μ hO hKO hOS
    (fun _ hV _ nonempty => hV.measure_ne_zero μ nonempty) hf hb

omit [TopologicalSpace X] in
/-- A finite essential-supremum bound gives the almost-everywhere bound for the actual function. -/
theorem ae_norm_le_of_eLpNorm_top_le {μ : Measure X} {f : X → F}
    {C : ℝ} (hC : 0 ≤ C) (hb : eLpNormEssSup f μ ≤ ENNReal.ofReal C) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  rw [ofReal_norm]
  exact hx.trans hb

theorem norm_le_on_of_eLpNorm_top_le
    (μ : Measure X) [μ.IsOpenPosMeasure] {K O S : Set X}
    (hO : IsOpen O) (hKO : K ⊆ O) (hOS : O ⊆ S)
    {f : X → F} (hf : ContinuousOn (fun x => ‖f x‖) O)
    {C : ℝ} (hC : 0 ≤ C) (hb : eLpNormEssSup f (μ.restrict S) ≤ ENNReal.ofReal C) :
    ∀ x ∈ K, ‖f x‖ ≤ C :=
  norm_le_on_of_ae_restrict μ hO hKO hOS hf (ae_norm_le_of_eLpNorm_top_le hC hb)

theorem norm_le_on_of_eLpNorm_top_le_volume
    {K O S : Set (EuclideanSpace ℝ (Fin 4))}
    (hO : IsOpen O) (hKO : K ⊆ O) (hOS : O ⊆ S)
    {f : EuclideanSpace ℝ (Fin 4) → F} (hf : ContinuousOn (fun x => ‖f x‖) O)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : eLpNormEssSup f (volume.restrict S) ≤ ENNReal.ofReal C) :
    ∀ x ∈ K, ‖f x‖ ≤ C :=
  norm_le_on_of_eLpNorm_top_le volume hO hKO hOS hf hC hb

theorem norm_memLp_restrict_of_continuousOn_of_ae_bound [OpensMeasurableSpace X]
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S) (hfinite : μ S < ∞)
    {f : X → F} (hf : ContinuousOn (fun x => ‖f x‖) S) {C : ℝ}
    (hb : ∀ᵐ x ∂μ.restrict S, ‖f x‖ ≤ C) (p : ℝ≥0∞) :
    MemLp (fun x => ‖f x‖) p (μ.restrict S) := by
  classical
  let _ : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hfinite⟩
  let q : X → ℝ := S.piecewise (fun x => ‖f x‖) (fun _ => 0)
  have measurable_q : Measurable q := hf.measurable_piecewise continuousOn_const hS
  have agrees : q =ᵐ[μ.restrict S] (fun x => ‖f x‖) := by
    filter_upwards [ae_restrict_mem hS] with x hx
    exact Set.piecewise_eq_of_mem S _ _ hx
  exact MemLp.of_bound (measurable_q.aestronglyMeasurable.congr agrees) C
    (by simpa only [norm_norm] using hb)

theorem memLp_top_restrict_of_continuousOn_isCompact [OpensMeasurableSpace X]
    (μ : Measure X) {K : Set X} (hK : IsCompact K) (hKm : MeasurableSet K)
    {f : X → F} (hf : ContinuousOn f K) : MemLp f ∞ (μ.restrict K) := by
  obtain ⟨C, _, norm_bound⟩ := (hK.image_of_continuousOn hf).isBounded.exists_pos_norm_le
  exact memLp_top_of_bound (hf.aestronglyMeasurable_of_isCompact hK hKm) C
    ((ae_restrict_mem hKm).mono fun x hx => norm_bound _ ⟨x, hx, rfl⟩)

end AnalysisFormalization.Analysis.LocalAeBound
