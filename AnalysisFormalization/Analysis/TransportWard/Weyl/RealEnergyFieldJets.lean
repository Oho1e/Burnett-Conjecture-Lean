module

public import AnalysisFormalization.Analysis.FrozenTransport.FrozenCubicOddTest
public import AnalysisFormalization.Analysis.FrozenTransport.V03EulerCoordinateJet

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2200000

noncomputable section

namespace AnalysisFormalization.V03.Palatini

open Function AnalysisFormalization.RicciSymbol AnalysisFormalization.Geometry.ConnectionDifference
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.Analysis.TransportWardSymbol
open scoped ComplexConjugate ContDiff

private theorem energyPartial_real (f : SchwartzMap E ℂ) (hf : ∀ x, conj (f x) = f x)
    (a : AnalysisFormalization.RicciSymbol.Index) (x : E) : conj (energyPartial a f x) = energyPartial a f x := by
  have h : (fun y => conj (f y)) = (f : E → ℂ) := funext hf
  have hD := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (f.differentiable x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => conj (f y)) x =
    Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (f : E → ℂ) x) at hD
  rw [h] at hD
  exact (congrArg (fun L : E →L[ℝ] ℂ => L (EuclideanSpace.single a 1)) hD).symm

theorem energyPartial_re_eq_fderiv (f : SchwartzMap E ℂ) (a : Index) (x : E) :
    (energyPartial a f x).re = fderiv ℝ (fun y => (f y).re) x (coordinateBasis a) := by
  have hD := (Complex.reCLM.hasFDerivAt.comp x (f.differentiable x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => (f y).re) x = Complex.reCLM.comp (fderiv ℝ (f : E → ℂ) x) at hD
  have hb : coordinateBasis a = EuclideanSpace.single a 1 := EuclideanSpace.basisFun_apply _ _ a
  change ((fderiv ℝ (f : E → ℂ) x) (EuclideanSpace.single a 1)).re =
    fderiv ℝ (fun y => (f y).re) x (coordinateBasis a)
  rw [← hb]
  exact DFunLike.congr_fun hD.symm (coordinateBasis a)

theorem coe_re_eq_of_conj_eq (z : ℂ) (hz : conj z = z) : Complex.ofReal z.re = z := by
  apply Complex.ext
  · rfl
  · exact (Complex.conj_eq_iff_im.mp hz).symm

theorem realEnergyField_jets {J : Type} [Fintype J] (u : RealEnergyField J) :
    let h (x : E) (i : J) : ℝ := (u.val i x).re
    (∀ x s, Complex.ofReal (coordinateMetricFirstJet h x s) = energyPartial s.1 (u.val s.2) x) ∧
    (∀ x a s, Complex.ofReal (coordinateMetricSecondJet h x a s) =
      energyPartial a (energyPartial s.1 (u.val s.2)) x) := by
  intro h
  have hs : ContDiff ℝ ∞ h := contDiff_pi.mpr fun i => Complex.reCLM.contDiff.comp (u.val i).smooth'
  have hJet (x : E) (s : ActionSlot J) :
      coordinateMetricFirstJet h x s = (energyPartial s.1 (u.val s.2) x).re := by
    let P : (J → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj s.2
    have hD := (P.hasFDerivAt.comp x (hs.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [energyPartial_re_eq_fderiv]
    change (P.comp (fderiv ℝ h x)) (coordinateBasis s.1) = (fderiv ℝ (P ∘ h) x) (coordinateBasis s.1)
    rw [hD]
  refine ⟨fun x s => ?_, fun x a s => ?_⟩
  · rw [hJet]
    exact coe_re_eq_of_conj_eq _ (energyPartial_real _ (u.property s.2) s.1 x)
  · unfold coordinateMetricSecondJet
    rw [funext (fun y => hJet y s), ← energyPartial_re_eq_fderiv]
    exact coe_re_eq_of_conj_eq _ (energyPartial_real _ (energyPartial_real _ (u.property s.2) s.1) a x)

end AnalysisFormalization.V03.Palatini
