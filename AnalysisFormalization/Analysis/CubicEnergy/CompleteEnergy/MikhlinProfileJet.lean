module

public import AnalysisFormalization.Analysis.CubicEnergy.CompleteEnergy.SymbolSeminormLow
public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.MikhlinPartition

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open MeasureTheory Metric Set
open scoped ContDiff

private def referenceAnnulus : Set E := {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}

private theorem annulus_closed : IsClosed referenceAnnulus :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

private theorem annulus_compact : IsCompact referenceAnnulus :=
  (isCompact_closedBall (0 : E) 2).of_isClosed_subset annulus_closed (by
    intro x hx
    simpa only [mem_closedBall, dist_zero_right] using hx.2)

private theorem annulus_nonzero : referenceAnnulus ⊆ {x : E | x ≠ 0} := by
  intro x hx
  have hxpos : 0 < ‖x‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1
  exact norm_pos_iff.mp hxpos

/-- The pointwise and integrated jets of a cut homogeneous profile are bounded
by the same constant times its unit-sphere jet bound. -/
theorem mikhlin_profile_derivative_bound (d N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : E → ℝ), ContDiffOn ℝ ∞ m {ξ | ξ ≠ 0} →
      (∀ t : ℝ, 0 < t → ∀ ξ, m (t • ξ) = t^d * m ξ) → ∀ (D : ℝ), 0 ≤ D →
      (∀ n : ℕ, n ≤ N → ∀ ξ ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ n m ξ‖ ≤ D) →
      ∀ (a : SchwartzMap E ℂ), (∀ ξ, a ξ = ((mikhlinWindow ξ * m ξ : ℝ) : ℂ)) →
      (∀ ξ, a ξ ≠ 0 → 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 2) →
      ∀ i : ℕ, i ≤ N →
        (∀ ξ, ‖iteratedFDeriv ℝ i (a : E → ℂ) ξ‖ ≤ C * D) ∧
        (∫ ξ, ‖iteratedFDeriv ℝ i (a : E → ℂ) ξ‖) ≤ C * D := by
  let U : Set E := {x | x ≠ 0}
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have dilateSmooth : ContDiff ℝ ∞ (fun x : E => (2 : ℝ) • x) := contDiff_id.const_smul _
  have windowSmooth : ContDiff ℝ ∞ mikhlinWindow :=
    mikhlinBall.contDiff.sub (mikhlinBall.contDiff.comp dilateSmooth)
  obtain ⟨K, hK, windowJet⟩ :=
    compact_derivative_bound N annulus_compact hU annulus_nonzero _ windowSmooth.contDiffOn
  obtain ⟨L, hL, symbolJet⟩ :=
    symbol_sphere_jet_to_annulus (X := E) d N (1 / 2) 2 (by norm_num) (by norm_num)
  let B : ℝ := (2 : ℝ) ^ N * K * L
  let V : ℝ := max 1 (volume.real referenceAnnulus)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by positivity) hK) hL
  have one_le_V : 1 ≤ V := le_max_left _ _
  refine ⟨B * V, mul_nonneg hB (zero_le_one.trans one_le_V), ?_⟩
  intro m hm hom D hD sphereJet a ha ha_support i hi
  let G := fun x => ‖iteratedFDeriv ℝ i (a : E → ℂ) x‖
  have support_a : tsupport (a : E → ℂ) ⊆ referenceAnnulus := by
    apply closure_minimal _ annulus_closed
    intro x hx
    obtain ⟨lower, upper⟩ := ha_support x hx
    exact ⟨lower.le, upper.le⟩
  have offAnnulus (x : E) (hx : x ∉ referenceAnnulus) : G x = 0 := by
    have outside : x ∉ tsupport (iteratedFDeriv ℝ i (a : E → ℂ)) :=
      fun h => hx (support_a (tsupport_iteratedFDeriv_subset i h))
    simp only [G, image_eq_zero_of_notMem_tsupport outside, norm_zero]
  have onAnnulus (x : E) (hx : x ∈ referenceAnnulus) : G x ≤ B * D := by
    let f := fun y => mikhlinWindow y * m y
    have hfa : (a : E → ℂ) = Complex.ofRealLI ∘ f := funext ha
    have hf : ContDiffAt ℝ ∞ f x :=
      windowSmooth.contDiffAt.mul (hm.contDiffAt (hU.mem_nhds (annulus_nonzero hx)))
    have horder : (i : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    dsimp only [G]
    rw [hfa, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hf horder]
    calc
      _ ≤ (2 : ℝ) ^ N * K * (L * D) :=
        product_jet_bound hU windowSmooth.contDiffOn hm (annulus_nonzero hx) hi hK
          (mul_nonneg hL hD) (fun n hn => windowJet n hn x hx)
          (fun n hn => symbolJet m hm hom D hD sphereJet n hn x hx.1 hx.2)
      _ = B * D := (mul_assoc ..).symm
  constructor
  · intro x
    change G x ≤ B * V * D
    have scale : B * D ≤ B * V * D :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB one_le_V) hD
    by_cases hx : x ∈ referenceAnnulus
    · exact (onAnnulus x hx).trans scale
    · rw [offAnnulus x hx]
      exact (mul_nonneg hB hD).trans scale
  · change (∫ x, G x) ≤ B * V * D
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero offAnnulus]
    have hInt := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure E)) (f := G)
      annulus_compact.measure_lt_top
      (fun x hx => (Real.norm_of_nonneg (norm_nonneg _)).trans_le (onAnnulus x hx))
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))] at hInt
    calc
      _ ≤ (B * D) * volume.real referenceAnnulus := hInt
      _ ≤ (B * D) * V := mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hB hD)
      _ = B * V * D := mul_right_comm B D V

end AnalysisFormalization.A02.FrequencySplit
