module

public import AnalysisFormalization.Analysis.Microlocal.Overlap.ReceivingOriginalSourceReplacement
public import AnalysisFormalization.Analysis.Microlocal.Overlap.LocalClassicalFullSymbol
public import AnalysisFormalization.Analysis.Microlocal.Overlap.ReceivingOriginalSourceReplacement

@[expose] public section

/-! A left window converts a bilateral classical representation to the actual local operator class. -/
set_option autoImplicit false
set_option maxRecDepth 3900
set_option maxHeartbeats 4000000

noncomputable section
namespace AnalysisFormalization.Microlocal.Overlap

open Set MeasureTheory AnalysisFormalization.Fourier AnalysisFormalization.Geometry.ConnectionDifference
open AnalysisFormalization.Analysis.FirstOrderDyadic (firstOrderAction)
open AnalysisFormalization.Microlocal.SeparablePositive (conjugateSymbol conjugateSymbol_apply inner_symbolCLM_left)
open AnalysisFormalization.Microlocal.AtlasVolumeGradient (coeffMul_tsupport_subset_real)
open AnalysisFormalization.Microlocal.BesselLocalization (physicalCoefficient coeffMul coeffMul_toLp)
open AnalysisFormalization.X02.SobolevTestJet (D)
open scoped ComplexConjugate InnerProduct Topology

local notation "E" => CoordinateSpace

/-- An actual bilateral representation becomes a local representation, with
arbitrary left Schwartz tests, after multiplication on its output by a cutoff
supported in the left window. The given compact correction stays compact. -/
theorem hasLocalClassicalRepresentation_leftCutoff_of_bilateral
    (T R : ComplexL2 E →L[ℂ] ComplexL2 E) (hR : IsCompactOperator R)
    (a : E → E → ℂ) (W L : Set E) (χ : D) (hχ : tsupport (χ : E → ℝ) ⊆ W)
    (hRep : ∀ f v : SchwartzMap E ℂ, tsupport (f : E → ℂ) ⊆ W → tsupport (v : E → ℂ) ⊆ L →
      inner ℂ (f.toLp 2 volume) (T (v.toLp 2 volume)) =
        classicalLeftPairing (infraredAngularPrincipal a) f v + inner ℂ (f.toLp 2 volume) (R (v.toLp 2 volume))) :
    HasLocalClassicalRepresentation ((symbolCLM (physicalCoefficient χ)).comp T)
      (fun x ξ => physicalCoefficient χ x * a x ξ) L := by
  let c := physicalCoefficient χ
  let Mχ := symbolCLM c
  refine ⟨Mχ.comp R, hR.clm_comp Mχ, fun f v hv => ?_⟩
  have hSupp : tsupport (coeffMul χ f : E → ℂ) ⊆ W := (coeffMul_tsupport_subset_real χ f).trans hχ
  have hConj (u : ComplexL2 E) : symbolCLM (conjugateSymbol c) u = symbolCLM c u :=
    symbolL2_congr_ae _ _ (Filter.Eventually.of_forall fun x => by
      simp [c, physicalCoefficient, conjugateSymbol_apply]) u
  have hL (A : ComplexL2 E →L[ℂ] ComplexL2 E) :
      inner ℂ (f.toLp 2 volume) ((Mχ.comp A) (v.toLp 2 volume)) =
        inner ℂ ((coeffMul χ f).toLp 2 volume) (A (v.toLp 2 volume)) := by
    change inner ℂ (f.toLp 2 volume) (symbolCLM c (A (v.toLp 2 volume))) = _
    have h := inner_symbolCLM_left c (f.toLp 2 volume) (A (v.toLp 2 volume))
    rw [hConj, ← coeffMul_toLp] at h
    exact h.symm
  have hI : classicalLeftPairing (infraredAngularPrincipal a) (coeffMul χ f) v =
      ∫ x, conj (f x) * firstOrderAction (infraredAngularPrincipal (fun y ξ => c y * a y ξ)) v x := by
    unfold classicalLeftPairing
    apply integral_congr_ae
    filter_upwards with x
    have he : infraredAngularPrincipal (fun y ξ => c y * a y ξ) =
        (fun y ξ => c y * infraredAngularPrincipal a y ξ) := by
      funext y ξ
      unfold infraredAngularPrincipal
      ring
    have hAction : firstOrderAction (fun y ξ => c y * infraredAngularPrincipal a y ξ) v x =
        c x * firstOrderAction (infraredAngularPrincipal a) v x := by
      simp only [firstOrderAction, Real.fourierInv_eq', smul_eq_mul, ← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun _ => by ring
    rw [he, hAction]
    change conj ((c x) * f x) * _ = _
    simp only [map_mul, c, physicalCoefficient, Complex.conj_ofReal]
    ring
  rw [hL T, hL R, hRep _ _ hSupp hv, hI]

end AnalysisFormalization.Microlocal.Overlap
