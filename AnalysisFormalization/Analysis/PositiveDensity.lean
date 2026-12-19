module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

@[expose] public section

/-! # Locally positive densities and the restricted almost-everywhere filter -/

noncomputable section

namespace AnalysisFormalization.Analysis.PositiveDensity

open MeasureTheory Filter
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {w : X → ℝ≥0∞} {U S : Set X}

theorem restrict_absolutelyContinuous_withDensity
    (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hw : AEMeasurable w (μ.restrict U)) (hpos : ∀ᵐ x ∂μ.restrict U, 0 < w x) :
    μ.restrict S ≪ (μ.withDensity w).restrict S := by
  rw [restrict_withDensity hS]
  have measurable_S : AEMeasurable w (μ.restrict S) := hw.mono_measure (Measure.restrict_mono hSU le_rfl)
  have nonzero_S : ∀ᵐ x ∂μ.restrict S, w x ≠ 0 :=
    (ae_restrict_of_ae_restrict_of_subset hSU hpos).mono fun _ positive => positive.ne'
  exact withDensity_absolutelyContinuous' measurable_S nonzero_S

theorem withDensity_restrict_absolutelyContinuous (w : X → ℝ≥0∞)
    (hS : MeasurableSet S) : (μ.withDensity w).restrict S ≪ μ.restrict S := by
  rw [restrict_withDensity hS]
  exact withDensity_absolutelyContinuous _ _

theorem ae_restrict_withDensity_eq
    (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hw : AEMeasurable w (μ.restrict U)) (hpos : ∀ᵐ x ∂μ.restrict U, 0 < w x) :
    ae ((μ.withDensity w).restrict S) = ae (μ.restrict S) :=
  le_antisymm (withDensity_restrict_absolutelyContinuous w hS).ae_le
    (restrict_absolutelyContinuous_withDensity hS hSU hw hpos).ae_le

theorem restrict_withDensity_null_iff
    (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hw : AEMeasurable w (μ.restrict U)) (hpos : ∀ᵐ x ∂μ.restrict U, 0 < w x)
    (A : Set X) :
    ((μ.withDensity w).restrict S) A = 0 ↔ (μ.restrict S) A = 0 :=
  ⟨fun h => (restrict_absolutelyContinuous_withDensity hS hSU hw hpos) h,
    fun h => (withDensity_restrict_absolutelyContinuous w hS) h⟩

theorem ae_restrict_withDensity_iff
    (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hw : AEMeasurable w (μ.restrict U)) (hpos : ∀ᵐ x ∂μ.restrict U, 0 < w x)
    (p : X → Prop) :
    (∀ᵐ x ∂(μ.withDensity w).restrict S, p x) ↔ ∀ᵐ x ∂μ.restrict S, p x := by
  rw [ae_restrict_withDensity_eq hS hSU hw hpos]

theorem eLpNorm_top_restrict_withDensity_eq {F : Type*} [ENorm F]
    (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hw : AEMeasurable w (μ.restrict U)) (hpos : ∀ᵐ x ∂μ.restrict U, 0 < w x)
    (f : X → F) :
    eLpNormEssSup f ((μ.withDensity w).restrict S) = eLpNormEssSup f (μ.restrict S) := by
  rw [eLpNormEssSup, eLpNormEssSup, essSup, essSup, ae_restrict_withDensity_eq hS hSU hw hpos]

theorem eLpNorm_top_restrict_withDensity_le_iff {F : Type*} [ENorm F]
    (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hw : AEMeasurable w (μ.restrict U)) (hpos : ∀ᵐ x ∂μ.restrict U, 0 < w x)
    (f : X → F) (C : ℝ≥0∞) :
    eLpNormEssSup f ((μ.withDensity w).restrict S) ≤ C ↔ eLpNormEssSup f (μ.restrict S) ≤ C := by
  rw [eLpNorm_top_restrict_withDensity_eq hS hSU hw hpos]

section OpenSets

variable [TopologicalSpace X] [OpensMeasurableSpace X] [μ.IsOpenPosMeasure]

theorem withDensity_open_pos
    (hw : AEMeasurable w (μ.restrict U)) (hpos : ∀ᵐ x ∂μ.restrict U, 0 < w x)
    {V : Set X} (hV : IsOpen V) (hne : V.Nonempty) (hVU : V ⊆ U) :
    0 < μ.withDensity w V := by
  have vanishing : μ.withDensity w V = 0 ↔ μ V = 0 := by
    simpa only [Measure.restrict_apply_univ] using
      restrict_withDensity_null_iff hV.measurableSet hVU hw hpos Set.univ
  exact bot_lt_iff_ne_bot.mpr fun hz => hV.measure_ne_zero μ hne (vanishing.mp hz)

theorem withDensity_open_pos_of_forall
    (hU : MeasurableSet U) (hw : AEMeasurable w (μ.restrict U))
    (hpos : ∀ x ∈ U, 0 < w x)
    {V : Set X} (hV : IsOpen V) (hne : V.Nonempty) (hVU : V ⊆ U) :
    0 < μ.withDensity w V :=
  withDensity_open_pos hw (ae_restrict_of_forall_mem hU hpos) hV hne hVU

end OpenSets
end AnalysisFormalization.Analysis.PositiveDensity
