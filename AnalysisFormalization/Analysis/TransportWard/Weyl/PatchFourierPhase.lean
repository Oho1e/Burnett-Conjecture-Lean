module

public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.RadianFrequency
public import AnalysisFormalization.Analysis.Microlocal.Overlap.BaseFourierAction

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A03

open AnalysisFormalization.A02.FrequencySplit (E tau)
open scoped RealInnerProductSpace

/-- The phase with the same normalization as the radian multiplier. -/
abbrev patchFourierPhase := AnalysisFormalization.Microlocal.Overlap.baseFourierPhase

theorem patch_fourier_phase_norm (q x : E) : ‖patchFourierPhase q x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem patch_fourier_phase_continuous :
    Continuous (fun y : E × E => patchFourierPhase y.1 y.2) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_inner)).mul continuous_const)

theorem patch_fourier_phase_add (p q x : E) :
    patchFourierPhase (p + q) x = patchFourierPhase p x * patchFourierPhase q x := by
  simp only [AnalysisFormalization.Microlocal.Overlap.baseFourierPhase, inner_add_left, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem patch_fourier_phase_neg_mul (q x : E) :
    patchFourierPhase (-q) x * patchFourierPhase q x = 1 := by
  rw [← patch_fourier_phase_add, neg_add_cancel]
  simp [AnalysisFormalization.Microlocal.Overlap.baseFourierPhase]

end AnalysisFormalization.A03
