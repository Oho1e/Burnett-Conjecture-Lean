module

public import AnalysisFormalization.Analysis.ShiftedFourierWindow.LowPassFourier
public import AnalysisFormalization.Analysis.SignedFourierWindow.SignedBands
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-! # Agreement of the shifted window integral with the L² multiplier -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open AnalysisFormalization.Analysis.DyadicSquare hiding Space
open AnalysisFormalization.Analysis.ShiftedFourierWindow
open MeasureTheory AnalysisFormalization.Fourier FourierTransform
open scoped FourierTransform RealInnerProductSpace ContDiff

def WindowL2Aux.waveWindow (ξ q : Space) := Complex.exp ((↑(2*Real.pi*inner ℝ ξ q):ℂ)*Complex.I)

open WindowL2Aux

private theorem waveWindow_unit (ξ q : Space) : ‖waveWindow ξ q‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * inner ℝ ξ q)

def modulatedWindowSymbol (a : SchwartzMap Space ℂ) (q : Space) : BoundedSymbol Space where
  toFun ξ := waveWindow ξ q * a ξ
  measurable := (show Continuous (fun ξ => waveWindow ξ q * a ξ) by unfold waveWindow; fun_prop).aestronglyMeasurable
  bound := SchwartzMap.seminorm ℝ 0 0 a
  bound_nonneg := apply_nonneg _ _
  norm_le ξ := by
    rw [norm_mul, waveWindow_unit, one_mul]
    exact SchwartzMap.norm_le_seminorm ℝ a ξ

/-- A smooth compactly supported window produces a Schwartz spectrum on Schwartz inputs. -/
theorem shiftedWindow_L2_ae (a : SchwartzMap Space ℂ) (ha : HasCompactSupport (a : Space → ℂ))
    (f : SchwartzMap Space ℂ) (s : ℝ) (hs : 0<s) (q : Space) :
    (fourierMultiplier (rescaleSymbol (modulatedWindowSymbol a q) s hs) (f.toLp 2 volume) : Space → ℂ) =ᵐ[volume]
      shiftedWindowOperator a f s q := by
  let m := rescaleSymbol (modulatedWindowSymbol a q) s hs
  let v := fourierCLE ℂ (SchwartzMap Space ℂ) f
  let spectrum (ξ : Space) := (waveWindow (s • ξ) q * a (s • ξ)) * v ξ
  have window_support : HasCompactSupport (fun ξ : Space => a (s • ξ)) :=
    ha.comp_homeomorph (Homeomorph.smulOfNeZero s hs.ne')
  have support : HasCompactSupport spectrum :=
    (window_support.mul_left (f := fun ξ => waveWindow (s • ξ) q)).mul_right
  have dilation : ContDiff ℝ ∞ (fun ξ : Space => s • ξ) := by fun_prop
  have phase : ContDiff ℝ ∞ (fun ξ : Space => 2*Real.pi*inner ℝ (s • ξ) q) :=
    contDiff_const.mul (dilation.inner ℝ contDiff_const)
  have modulation : ContDiff ℝ ∞ (fun ξ : Space => waveWindow (s • ξ) q) :=
    ((Complex.ofRealCLM.contDiff.comp phase).mul (contDiff_const (c := Complex.I))).cexp
  have smooth : ContDiff ℝ ∞ spectrum :=
    (modulation.mul ((a.smooth ⊤).comp dilation)).mul (v.smooth ⊤)
  let G : SchwartzMap Space ℂ := support.toSchwartzMap smooth
  have frequency_agreement : symbolL2 m (fourierL2Equiv (f.toLp 2 volume)) = G.toLp 2 volume := by
    rw [fourierL2Equiv_schwartz]
    change symbolL2 m (v.toLp 2 volume) = _
    apply Lp.ext
    filter_upwards [symbolL2_ae m (v.toLp 2 volume), v.coeFn_toLp 2 volume,
      G.coeFn_toLp 2 volume] with ξ hm hv hG
    rw [hm, hv, hG]
    rfl
  have physical (x : Space) : 𝓕⁻ (G : Space → ℂ) x = shiftedWindowOperator a f s q x := by
    rw [Real.fourierInv_eq']
    change (∫ ξ : Space, waveWindow ξ x * ((waveWindow (s • ξ) q * a (s • ξ)) * v ξ)) =
      ∫ ξ : Space, (waveWindow ξ x * waveWindow (s • ξ) q * a (s • ξ)) * v ξ
    simp only [mul_assoc]
  rw [fourierMultiplier_apply, frequency_agreement]
  exact (fourierL2Equiv_symm_schwartz_ae G).trans (Filter.Eventually.of_forall physical)

end AnalysisFormalization.Analysis.SignedFourierWindow
