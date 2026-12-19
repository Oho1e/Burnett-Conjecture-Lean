module

public import AnalysisFormalization.Analysis.AllScaleTransfer.WeightedIntegerRadialFactor

@[expose] public section

/-! # Frequency support of a finite radial factor -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A05

open Set Metric Filter
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.Analysis.CapFourier (radialAnnularCutoff_nonzero)
open scoped Topology

/-- The union of the closed annuli for the selected integer scales. -/
def finiteIntegerRadialFrequencySupport (J : Finset ℤ) : Set E :=
  ⋃ j ∈ J, {ξ | (2 : ℝ) ^ j / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * (2 : ℝ) ^ j}

theorem finiteIntegerRadialFrequencySupport_compact (J : Finset ℤ) :
    IsCompact (finiteIntegerRadialFrequencySupport J) := by
  apply J.isCompact_biUnion
  intro j _
  have annulus_closed :
      IsClosed {ξ : E | (2 : ℝ) ^ j / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * (2 : ℝ) ^ j} :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  exact (isCompact_closedBall (0 : E) (2 * (2 : ℝ) ^ j)).of_isClosed_subset annulus_closed
    (fun _ hz => mem_closedBall_zero_iff.mpr hz.2)

theorem zero_notMem_finiteIntegerRadialFrequencySupport (J : Finset ℤ) :
    (0 : E) ∉ finiteIntegerRadialFrequencySupport J := by
  intro member
  simp only [finiteIntegerRadialFrequencySupport, mem_iUnion, mem_ofPred_eq, norm_zero] at member
  obtain ⟨j, _, lower, _⟩ := member
  exact (not_le_of_gt (by positivity : 0 < (2 : ℝ) ^ j / 2)) lower

/-- Every point in the closed Fourier support of the truncated factor
lies in an annulus of the selected family. -/
theorem tsupport_radianFourier_finiteIntegerRadialTruncation
    (J : Finset ℤ) (ε : ℤ → ℂ) (f : SchwartzMap E ℂ) :
    tsupport (radianFourier (finiteIntegerRadialTruncation J ε f : E → ℂ)) ⊆
      finiteIntegerRadialFrequencySupport J := by
  apply closure_minimal _ (finiteIntegerRadialFrequencySupport_compact J).isClosed
  intro ξ nonzero_transform
  by_contra outside
  have zero_window (j : ℤ) (hj : j ∈ J) : integerRadialWindow j ξ = 0 := by
    by_contra window_ne
    obtain ⟨lower, upper⟩ := radialAnnularCutoff_nonzero (by positivity : 0 < (2 : ℝ) ^ j) window_ne
    exact outside (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, lower.le, upper.le⟩⟩)
  have zero_sum : (∑ j ∈ J, ε j * (integerRadialWindow j ξ : ℂ)) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [zero_window j hj, Complex.ofReal_zero, mul_zero]
  apply Function.mem_support.mp nonzero_transform
  rw [finiteIntegerRadialTruncation_radianFourier, zero_sum, zero_mul]

theorem radianFourier_finiteIntegerRadialTruncation_eventually_zero
    (J : Finset ℤ) (ε : ℤ → ℂ) (f : SchwartzMap E ℂ) :
    radianFourier (finiteIntegerRadialTruncation J ε f : E → ℂ) =ᶠ[𝓝 (0 : E)] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun member =>
    zero_notMem_finiteIntegerRadialFrequencySupport J
      (tsupport_radianFourier_finiteIntegerRadialTruncation J ε f member))

end AnalysisFormalization.A05
