module

public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualNearCapDecomposition

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4100000

noncomputable section

namespace AnalysisFormalization.A05

open MeasureTheory
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.Analysis.CapFourier
open AnalysisFormalization.Analysis.ProjectiveNullCaps

/-- Divide the actual localized coefficient by its source scale before
applying the parabolic change. Measurability, boundedness and the
degree-zero scaling are inherited from the same physical symbol. -/
theorem capLocalizedNearSymbol_core_properties
    {metric : Form} {δ η inner outer enlarged D : ℝ}
    (S : SmoothThinConeCaps metric δ η inner outer enlarged D)
    (m : Joint → ℂ) (hm : Measurable m) (B : ℝ) (hB : ∀ p, ‖m p‖ ≤ B)
    (hom : ∀ t : ℝ, 0 < t → ∀ p : Joint, m (t • p) = m p)
    (γ : ↑S.centers) :
    let core := ((δ^2)⁻¹ • capLocalizedNearSymbol S m γ : Joint → ℂ)
    Measurable core ∧ (∀ p, ‖core p‖ ≤ (δ^2)⁻¹ * B) ∧
      ∀ t : ℝ, 0 < t → ∀ p : Joint, core (t • p) = core p := by
  intro core
  let P := capMultiplier S.centers metric δ η inner outer (γ : Vec)
  have hp : Measurable P :=
    measurable_of_continuousOn_compl_singleton (0 : Vec) (S.smoothness γ γ.property).1.continuousOn
  have measMask : Measurable (fun p : Joint => (P p.1 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hp.comp measurable_fst)
  have hs : Measurable (capLocalizedNearSymbol S m γ) := measMask.mul hm
  have hScale : 0 ≤ (δ^2)⁻¹ := inv_nonneg.mpr (sq_nonneg δ)
  have scaleMeasurable : Measurable (fun _ : Joint => (δ^2)⁻¹) := measurable_const
  have hMeas : Measurable (fun p : Joint => (δ^2)⁻¹ • capLocalizedNearSymbol S m γ p) :=
    scaleMeasurable.smul hs
  refine ⟨hMeas,?_,?_⟩
  · intro p
    have hRange := S.base_range γ γ.property p.1
    change ‖(δ^2)⁻¹ • ((P p.1 : ℂ) * m p)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg hScale,norm_mul,Complex.norm_real,Real.norm_of_nonneg hRange.1]
    have multiplierBound : P p.1 * ‖m p‖ ≤ ‖m p‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hRange.2 (norm_nonneg (m p))
    exact mul_le_mul_of_nonneg_left (multiplierBound.trans (hB p)) hScale
  · intro t ht p
    have maskInvariant : P (t • p.1) = P p.1 :=
      capMultiplier_degreeZero S.centers metric δ η inner outer γ t ht.ne' p.1
    change (δ^2)⁻¹ • ((P (t • p.1) : ℂ) * m (t • p)) = (δ^2)⁻¹ • ((P p.1 : ℂ) * m p)
    rw [maskInvariant, hom t ht p]

end AnalysisFormalization.A05
