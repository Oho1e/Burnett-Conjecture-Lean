module

public import AnalysisFormalization.Analysis.TransportWard.Weyl.EulerActionIntegral

@[expose] public section

/-! The Hessian of the actual first-order `ΓΓ` density, evaluated on the complete
lower metric and first-jet directions. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 4000

noncomputable section

namespace AnalysisFormalization.V03.Palatini

open Filter Set AnalysisFormalization.RicciSymbol AnalysisFormalization.Geometry.ConnectionDifference
open AnalysisFormalization.Analysis.TransportWardSymbol
open scoped BigOperators ContDiff Matrix.Norms.Elementwise Topology

local notation "E" => CoordinateSpace

private theorem contDiffOn_coordinateMetricFirstJet {ι : Type*} [Fintype ι]
    {U : Set E} (hU : IsOpen U) (k : E → ι → ℝ) (hk : ContDiffOn ℝ ∞ k U)
    (t : ActionSlot ι) : ContDiffOn ℝ ∞ (fun y => coordinateMetricFirstJet k y t) U := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ k) U := hk.fderiv_of_isOpen hU (by simp)
  have hDir : ContDiffOn ℝ ∞ (fun y : E => fderiv ℝ k y (coordinateBasis t.1)) U :=
    hD.clm_apply contDiffOn_const
  let π : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj t.2
  exact π.contDiff.comp_contDiffOn hDir

private theorem coordinateMetricFirstJet_line {ι : Type*} [Fintype ι]
    (g h : E → ι → ℝ) (x : E) (u : ℝ) (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x) :
    coordinateMetricFirstJet (fun y => g y + u • h y) x =
      fieldSegment (coordinateMetricFirstJet g x) (coordinateMetricFirstJet h x) u := by
  have hd := (hg.hasFDerivAt.fun_add (hh.hasFDerivAt.fun_const_smul u)).fderiv
  funext s
  simp only [coordinateMetricFirstJet, hd, add_apply,
    smul_apply, fieldSegment, Pi.add_apply, Pi.smul_apply]

private theorem hasDerivAt_comp_fieldSegment {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : V → W) {U : Set V}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (g h : V) (t : ℝ)
    (ht : fieldSegment g h t ∈ U) :
    HasDerivAt (fun s => F (fieldSegment g h s)) (fderiv ℝ F (fieldSegment g h t) h) t := by
  have hD := (hF.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)
  have hSegment : HasDerivAt (fieldSegment g h) h t := by
    change HasDerivAt (fun s : ℝ => g + s • h) h t
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const h).const_add g
  exact hD.hasFDerivAt.comp_hasDerivAt t hSegment

abbrev AffineActionHessianAux.ActionState (ι : Type*) := Mat × (ActionSlot ι → ℝ)

open AffineActionHessianAux

local instance actionStateDerivativeNormedGroup {ι : Type*} [Fintype ι] :
    NormedAddCommGroup (ActionState ι →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

local instance actionStateDerivativeNormedSpace {ι : Type*} [Fintype ι] :
    NormedSpace ℝ (ActionState ι →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

local instance actionStateNormable {ι : Type*} [Fintype ι] : IsNormableSpace ℝ (ActionState ι) :=
  ⟨⟨normSeminorm ℝ (ActionState ι), norm_withSeminorms ℝ (ActionState ι)⟩⟩

def AffineActionHessianAux.actionState {ι : Type*} [Fintype ι] (S : ι → Mat) (g : E → ι → ℝ) (x : E) :
    ActionState ι :=
  (assembleMetricComponents S (g x), coordinateMetricFirstJet g x)

private def actionStateDomain {ι : Type*} : Set (ActionState ι) :=
  Prod.fst ⁻¹' nonsingularMetricDomain

private theorem isOpen_actionStateDomain {ι : Type*} [Fintype ι] :
    IsOpen (actionStateDomain : Set (ActionState ι)) :=
  isOpen_nonsingularMetricDomain.preimage continuous_fst

def AffineActionHessianAux.actionDensityOnState {ι : Type*} [Fintype ι] (S : ι → Mat) (z : ActionState ι) : ℝ :=
  metricActionDensity z.1 (metricJetOfComponents S z.2)

private theorem contDiffOn_actionDensityOnState {ι : Type*} [Fintype ι] (S : ι → Mat) :
    ContDiffOn ℝ ∞ (actionDensityOnState S) actionStateDomain := by
  have hC (s t : ActionSlot ι) :
      ContDiffOn ℝ ∞ (fun z : ActionState ι => metricActionCoefficient S s t z.1) actionStateDomain :=
    (contDiffOn_metricActionCoefficient S s t).comp contDiff_fst.contDiffOn (fun _ hz => hz)
  have hp (s : ActionSlot ι) : ContDiff ℝ ∞ (fun z : ActionState ι => z.2 s) := by
    let π : (ActionSlot ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj s
    have hSnd : ContDiff ℝ ∞ (Prod.snd : ActionState ι → (ActionSlot ι → ℝ)) := contDiff_snd
    exact π.contDiff.comp hSnd
  change ContDiffOn ℝ ∞ (fun z : ActionState ι => metricActionDensity z.1 (metricJetOfComponents S z.2))
    actionStateDomain
  simp only [metricActionDensity_eq_coefficient_sum]
  exact contDiffOn_const.mul (ContDiffOn.sum fun s _ =>
    ContDiffOn.sum fun t _ => ((hC s t).mul (hp s).contDiffOn).mul (hp t).contDiffOn)

private theorem contDiffOn_actionState {ι : Type*} [Fintype ι] (S : ι → Mat)
    (g : E → ι → ℝ) {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (actionState S g) U :=
  ((assembleMetricComponents S).contDiff.comp_contDiffOn hg).prodMk
    (contDiffOn_pi.mpr fun s => contDiffOn_coordinateMetricFirstJet hU g hg s)

private theorem actionState_affine {ι : Type*} [Fintype ι] (S : ι → Mat)
    (g h : E → ι → ℝ) (x : E) (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x) (t : ℝ) :
    actionState S (fun y => g y + t • h y) x =
      fieldSegment (actionState S g x) (actionState S h x) t := by
  apply Prod.ext
  · change assembleMetricComponents S (g x + t • h x) =
      assembleMetricComponents S (g x) + t • assembleMetricComponents S (h x)
    simp only [map_add, map_smul]
  · exact coordinateMetricFirstJet_line g h x t hg hh

private theorem actionDensityOnState_eq_coordinateDensity {ι : Type*} [Fintype ι]
    (S : ι → Mat) (g : E → ι → ℝ) (x : E) (hg : DifferentiableAt ℝ g x) :
    actionDensityOnState S (actionState S g x) =
      metricActionDensity (assembledCoordinateMetric S g x) (coordinateJet (assembledCoordinateMetric S g) x) := by
  rw [coordinateJet_assembledCoordinateMetric S g x hg]
  rfl

private theorem coordinateWeakActionVariation_eq_stateDerivative {ι : Type*} [Fintype ι]
    (S : ι → Mat) (g h : E → ι → ℝ) (x : E) (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x) (hn : Matrix.det (assembleMetricComponents S (g x)) ≠ 0) :
    coordinateWeakActionVariation S g h x =
      fderiv ℝ (actionDensityOnState S) (actionState S g x) (actionState S h x) := by
  let z := actionState S g x
  let v := actionState S h x
  have h0 : fieldSegment z v 0 ∈ actionStateDomain := by
    simpa only [fieldSegment, zero_smul, add_zero] using (show z ∈ actionStateDomain from hn)
  have hd := hasDerivAt_comp_fieldSegment (actionDensityOnState S) isOpen_actionStateDomain
    (contDiffOn_actionDensityOnState S) z v 0 h0
  have hEq : (fun u =>
      let k := metricAffineVariation (assembledCoordinateMetric S g) (assembledCoordinateMetric S h) u
      metricActionDensity (k x) (coordinateJet k x)) =
      (fun u => actionDensityOnState S (fieldSegment z v u)) := by
    funext u
    have hAffine : metricAffineVariation (assembledCoordinateMetric S g) (assembledCoordinateMetric S h) u =
        assembledCoordinateMetric S (fun y => g y + u • h y) := by
      funext y
      simp only [metricAffineVariation, assembledCoordinateMetric, map_add, map_smul]
    have hu : DifferentiableAt ℝ (fun y => g y + u • h y) x :=
      hg.add (hh.fun_const_smul u)
    change metricActionDensity ((metricAffineVariation (assembledCoordinateMetric S g)
      (assembledCoordinateMetric S h) u) x)
        (coordinateJet (metricAffineVariation (assembledCoordinateMetric S g)
          (assembledCoordinateMetric S h) u) x) = _
    rw [hAffine, ← actionDensityOnState_eq_coordinateDensity S _ x hu,
      actionState_affine S g h x hg hh]
  have h := hasDerivAt_metricActionDensity_assembledAffineVariation S g h x hg hh hn
  rw [hEq] at h
  have hAtZero : fieldSegment z v 0 = z := by simp [fieldSegment]
  rw [hAtZero] at hd
  exact h.unique hd

/-- The full second variation of the actual density, in the directions of both
lower metric variations and both actual first variations of their spatial jets. -/
def coordinateActionHessianDensity {ι : Type*} [Fintype ι]
    (S : ι → Mat) (g h k : E → ι → ℝ) (x : E) : ℝ :=
  secondFDeriv (actionDensityOnState S) (actionState S g x) (actionState S h x) (actionState S k x)

theorem contDiffOn_coordinateActionHessianDensity {ι : Type*} [Fintype ι] (S : ι → Mat)
    (g h k : E → ι → ℝ) {U : Set E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U) (hk : ContDiffOn ℝ ∞ k U)
    (hn : ∀ y ∈ U, Matrix.det (assembleMetricComponents S (g y)) ≠ 0) :
    ContDiffOn ℝ ∞ (coordinateActionHessianDensity S g h k) U := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (actionDensityOnState S)) actionStateDomain :=
    (contDiffOn_actionDensityOnState S).fderiv_of_isOpen isOpen_actionStateDomain (by simp)
  have hD2 : ContDiffOn ℝ ∞ (secondFDeriv (actionDensityOnState S)) actionStateDomain :=
    hD.fderiv_of_isOpen isOpen_actionStateDomain (by simp)
  have hc := hD2.comp (contDiffOn_actionState S g hU hg) hn
  exact (hc.clm_apply (contDiffOn_actionState S h hU hh)).clm_apply (contDiffOn_actionState S k hU hk)

theorem coordinateActionHessianDensity_swap {ι : Type*} [Fintype ι]
    (S : ι → Mat) (g h k : E → ι → ℝ) (x : E)
    (hn : Matrix.det (assembleMetricComponents S (g x)) ≠ 0) :
    coordinateActionHessianDensity S g h k x = coordinateActionHessianDensity S g k h x := by
  have hd := (contDiffOn_actionDensityOnState S).contDiffAt
    (isOpen_actionStateDomain.mem_nhds (show actionState S g x ∈ actionStateDomain from hn))
  have hSym := hd.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  exact hSym (actionState S h x) (actionState S k x)

theorem hasDerivAt_coordinateWeakActionVariation {ι : Type*} [Fintype ι]
    (S : ι → Mat) (g h k : E → ι → ℝ) (x : E)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) (hk : DifferentiableAt ℝ k x)
    (hn : Matrix.det (assembleMetricComponents S (g x)) ≠ 0) :
    HasDerivAt (fun t : ℝ => coordinateWeakActionVariation S (fun y => g y + t • h y) k x)
      (coordinateActionHessianDensity S g h k x) 0 := by
  let z := actionState S g x
  let v := actionState S h x
  let w := actionState S k x
  have h0 : fieldSegment z v 0 ∈ actionStateDomain := by
    simpa only [fieldSegment, zero_smul, add_zero] using (show z ∈ actionStateDomain from hn)
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (actionDensityOnState S)) actionStateDomain :=
    (contDiffOn_actionDensityOnState S).fderiv_of_isOpen isOpen_actionStateDomain (by simp)
  have hd : HasDerivAt (fun t => fderiv ℝ (actionDensityOnState S) (fieldSegment z v t) w)
      (coordinateActionHessianDensity S g h k x) 0 := by
    let eval : (ActionState ι →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
    have hDeriv := eval.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_comp_fieldSegment (fderiv ℝ (actionDensityOnState S))
        isOpen_actionStateDomain hD z v 0 h0)
    have hAtZero : fieldSegment z v 0 = z := by simp [fieldSegment]
    rw [hAtZero] at hDeriv
    exact hDeriv
  apply hd.congr_of_eventuallyEq
  have hLine : Continuous (fieldSegment z v) := continuous_const.add (continuous_id.smul continuous_const)
  filter_upwards [(isOpen_actionStateDomain.preimage hLine).mem_nhds h0] with t ht
  have hAff := actionState_affine S g h x hg hh t
  have ht' : actionState S (fun y => g y + t • h y) x ∈ actionStateDomain := by
    rw [hAff]
    exact ht
  rw [coordinateWeakActionVariation_eq_stateDerivative S (fun y => g y + t • h y) k x
    (hg.add (hh.fun_const_smul t)) hk ht', hAff]

end AnalysisFormalization.V03.Palatini
