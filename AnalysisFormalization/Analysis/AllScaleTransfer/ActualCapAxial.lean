module

public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualCapBoxExtension
public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualIntegerRadialPartition

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A05.BoxFourier

open Set AnalysisFormalization.Analysis CapFourier ProjectiveNullCaps

/-- The first null coordinate is the distinguished coordinate of the input. -/
theorem frequencyCoordinates_axis (p : Frequency) : (frequencyCoordinates p).1 = p 0 := rfl

/-- The preimage of the enlarged cap support has a common positive axial margin. -/
theorem exists_enlarged_cap_support_axial_margin (B tube outer enlarged : ℝ)
    (hB : 0 < B) (hTube : 0 < tube) (hOut : 0 ≤ outer) (hOE : outer < enlarged) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
      ∀ (m : Form) (w : Vec) (F : NullCapChart m w),
        ‖w‖ = 1 → ‖F.toFrequency.symm.toContinuousLinearMap‖ ≤ B →
        ∀ (δ : ℝ) (hδ : 0 < δ), 4 * B * (5 * δ) ≤ 1 → ∀ p : Frequency,
          capFrequencyEquiv F hδ.ne' p ∈
            tsupport (enlargedCapMultiplier m δ (tube * δ^2) outer enlarged w) →
          α * ‖p‖ ≤ |p 0| := by
  obtain ⟨L, _, L_pos, _, compare⟩ :=
    exists_uniform_capFrequency_norm_compare B tube outer enlarged hB hTube hOut hOE
  let α := min 1 (L / 2)
  refine ⟨α, lt_min zero_lt_one (half_pos L_pos), min_le_left _ _, ?_⟩
  intro m w F hw hInv δ hδ δ_small p support
  by_cases p_zero : p = 0
  · simp [p_zero]
  let A := capFrequencyEquiv F hδ.ne'
  let x := A p
  have x_ne : x ≠ 0 := fun h => p_zero (A.injective (h.trans A.map_zero.symm))
  have w_ne : w ≠ 0 := by
    intro h
    simp [h] at hw
  have tube_pos : 0 < tube * δ^2 := mul_pos hTube (pow_pos hδ 2)
  have enlarged_nonneg : 0 ≤ enlarged * tube := mul_nonneg (hOut.trans hOE.le) hTube.le
  obtain ⟨angle, cone⟩ :=
    enlargedCapMultiplier_tsupport_bounds hδ tube_pos hOut hOE w_ne x_ne support
  have coneBound : |quadratic m x| ≤ (enlarged * tube) * δ^2 * ‖x‖^2 :=
    cone.trans_eq (by ring)
  have axis_bound := (scaled_cap_coordinate_bounds F hInv (by norm_num : (0 : ℝ) ≤ 5)
    hδ enlarged_nonneg δ_small hw x_ne angle coneBound).1
  have inverse_coords : parabolicRescale δ (F.toFrequency.symm x) = frequencyCoordinates p := by
    change parabolicRescale δ (F.toFrequency.symm (capFrequencyEquiv F hδ.ne' p)) = _
    rw [capFrequencyEquiv_apply]
    exact chartScaledFrequency_rescale F hδ.ne' (frequencyCoordinates p)
  rw [inverse_coords, frequencyCoordinates_axis] at axis_bound
  have lower := (compare m w F hw hInv δ hδ δ_small p support).1
  calc
    _ ≤ (L / 2) * ‖p‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    _ ≤ |p 0| := by linarith only [lower, axis_bound]

/-- Normalizing an active integer window places its frequency in the open
reference annulus and preserves its transformed cap support. -/
theorem normalized_integer_annular_cap_support
    {m : Form} {w : Vec} (F : NullCapChart m w)
    {δ : ℝ} (hδ : δ ≠ 0) (tube outer enlarged : ℝ) (i : ℤ) (p : Frequency)
    (hWindow : integerRadialWindow i p ≠ 0)
    (hCap : capFrequencyEquiv F hδ p ∈
      tsupport (enlargedCapMultiplier m δ (tube * δ^2) outer enlarged w)) :
    let ζ := ((2 : ℝ)^(-i)) • p
    (1 / 2 < ‖ζ‖ ∧ ‖ζ‖ < 2) ∧
      capFrequencyEquiv F hδ ζ ∈
        tsupport (enlargedCapMultiplier m δ (tube * δ^2) outer enlarged w) := by
  intro ζ
  have scale_ne : (2 : ℝ)^(-i) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have profile_ne : endpointHighProfile ζ ≠ 0 := by
    change endpointHighProfile (((2 : ℝ)^(-i)) • p) ≠ 0
    rw [endpointHighProfile_eq_integerRadialWindow]
    exact Complex.ofReal_ne_zero.mpr hWindow
  refine ⟨endpointHighProfile_properties.2.2 ζ profile_ne, ?_⟩
  exact (capFrequencyEquiv_enlarged_tsupport_smul_iff F hδ (tube * δ^2) outer enlarged scale_ne p).2 hCap

end AnalysisFormalization.A05.BoxFourier
