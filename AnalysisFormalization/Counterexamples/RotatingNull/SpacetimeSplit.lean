module

public import AnalysisFormalization.Analysis.Cubic.Explicit
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! # Splitting the time coordinate in spacetime integrals -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.RotatingNullSpacetime

open MeasureTheory

abbrev Space := EuclideanSpace ℝ (Fin 4)
abbrev Spatial := EuclideanSpace ℝ (Fin 3)

def split : Space ≃ᵐ ℝ × Spatial :=
  (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))))

theorem split_apply (x : Space) :
    split x = (x 0, WithLp.toLp 2 (fun j : Fin 3 => x j.succ)) :=
  rfl

theorem split_measurePreserving : MeasurePreserving split := by
  have timeAndSpace := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have spatialVolume := PiLp.volume_preserving_toLp (Fin 3)
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod spatialVolume).comp
    (timeAndSpace.comp (PiLp.volume_preserving_ofLp (Fin 4)))

theorem integrable_separated (χ : ℝ → ℝ) (η : Spatial → ℝ)
    (hχ : Integrable χ) (hη : Integrable η) :
    Integrable (fun x : Space => χ (x 0) * η (WithLp.toLp 2 (fun j : Fin 3 => x j.succ))) := by
  have pullback := (split_measurePreserving.integrable_comp_emb split.measurableEmbedding).mpr
    (hχ.mul_prod hη)
  simpa only [Function.comp_def, split_apply] using pullback

theorem integral_separated (χ : ℝ → ℝ) (η : Spatial → ℝ) :
    (∫ x : Space, χ (x 0) * η (WithLp.toLp 2 (fun j : Fin 3 => x j.succ))) =
      (∫ t, χ t) * (∫ y, η y) := by
  let separated (p : ℝ × Spatial) := χ p.1 * η p.2
  calc
    _ = ∫ x : Space, separated (split x) := by simp only [separated, split_apply]
    _ = ∫ p : ℝ × Spatial, separated p :=
      split_measurePreserving.integral_comp split.measurableEmbedding separated
    _ = _ := integral_prod_mul _ _

end AnalysisFormalization.RotatingNullSpacetime
