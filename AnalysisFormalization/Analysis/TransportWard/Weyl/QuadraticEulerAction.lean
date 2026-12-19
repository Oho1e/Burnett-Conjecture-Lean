module

public import AnalysisFormalization.Analysis.TransportWard.Weyl.AffineActionHessian
public import AnalysisFormalization.Analysis.TransportWard.Weyl.LinearizedEulerSymmetry
public import AnalysisFormalization.Analysis.TransportWard.Weyl.EulerActionIntegral
public import AnalysisFormalization.Analysis.TransportWard.Weyl.EulerAffineRegularity
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 4300

noncomputable section

namespace AnalysisFormalization.V03.Palatini

open Filter MeasureTheory Set Function AnalysisFormalization.RicciSymbol AnalysisFormalization.Geometry.ConnectionDifference
open AnalysisFormalization.Analysis.TransportWardSymbol
open AnalysisFormalization.V02.EinsteinHilbert (coordinateDivergence coordinatePartial)
open scoped BigOperators ContDiff Matrix.Norms.Elementwise Topology

local notation "E₀" => CoordinateSpace
local notation "E" => CoordinateSpace
local notation "P" => MetricParameterSpace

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

abbrev QuadraticEulerActionAux.ActionState (ι : Type*) := Mat × (ActionSlot ι → ℝ)

open QuadraticEulerActionAux

local instance quadraticActionStateDerivativeNormedGroup {ι : Type*} [Fintype ι] :
    NormedAddCommGroup (ActionState ι →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

local instance quadraticActionStateDerivativeNormedSpace {ι : Type*} [Fintype ι] :
    NormedSpace ℝ (ActionState ι →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

local instance quadraticActionStateNormable {ι : Type*} [Fintype ι] : IsNormableSpace ℝ (ActionState ι) :=
  ⟨⟨normSeminorm ℝ (ActionState ι), norm_withSeminorms ℝ (ActionState ι)⟩⟩

private def actionState {ι : Type*} [Fintype ι] (S : ι → Mat) (g : E → ι → ℝ) (x : E) :
    ActionState ι :=
  (assembleMetricComponents S (g x), coordinateMetricFirstJet g x)

private def actionStateDomain {ι : Type*} : Set (ActionState ι) :=
  Prod.fst ⁻¹' nonsingularMetricDomain

private theorem isOpen_actionStateDomain {ι : Type*} [Fintype ι] :
    IsOpen (actionStateDomain : Set (ActionState ι)) :=
  isOpen_nonsingularMetricDomain.preimage continuous_fst

private def actionDensityOnState {ι : Type*} [Fintype ι] (S : ι → Mat) (z : ActionState ι) : ℝ :=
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

private abbrev fieldVariationDomain {ι : Type*} [Fintype ι] (S : ι → Mat)
    (g h : E → ι → ℝ) (U : Set E) : Set P :=
  nonsingularVariationDomain (assembledCoordinateMetric S g) (assembledCoordinateMetric S h) U

private theorem isOpen_fieldVariationDomain {ι : Type*} [Fintype ι] (S : ι → Mat)
    (g h : E → ι → ℝ) {U : Set E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U) :
    IsOpen (fieldVariationDomain S g h U) := by
  have hComp (q : E → ι → ℝ) (hq : ContDiffOn ℝ ∞ q U) (i j : Index) :
      ContDiffOn ℝ ∞ (fun y => assembledCoordinateMetric S q y i j) U :=
    contDiffOn_pi.mp
      (contDiffOn_pi.mp ((assembleMetricComponents S).contDiff.comp_contDiffOn hq) i) j
  exact isOpen_nonsingularVariationDomain _ _ hU (hComp g hg) (hComp h hh)

private theorem det_fieldVariation_ne_zero {ι : Type*} [Fintype ι] (S : ι → Mat)
    (g h : E → ι → ℝ) {U : Set E} {z : P} (hz : z ∈ fieldVariationDomain S g h U) :
    Matrix.det (assembleMetricComponents S (g z.2 + z.1 • h z.2)) ≠ 0 := by
  have hn : Matrix.det
      (metricAffineVariation (assembledCoordinateMetric S g) (assembledCoordinateMetric S h) z.1 z.2)
        ≠ 0 := hz.2
  simpa only [metricAffineVariation, assembledCoordinateMetric, map_add, map_smul] using hn

private theorem contDiffOn_parameterizedEulerBoundary
    {ι : Type*} [Fintype ι] (S : ι → Mat) (g h k : E → ι → ℝ) {U : Set E}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U)
    (hk : ContDiffOn ℝ ∞ k U) (a : Index) :
    ContDiffOn ℝ ∞ (fun z : P => eulerVariationBoundaryVector S
      (fun y => g y + z.1 • h y) k z.2 a) (fieldVariationDomain S g h U) := by
  let Ω := fieldVariationDomain S g h U
  have hsnd : ContDiffOn ℝ ∞ (Prod.snd : P → E) Ω := contDiff_snd.contDiffOn
  have hspace : MapsTo (Prod.snd : P → E) Ω U := fun _ hz => hz.1
  have hField : ContDiffOn ℝ ∞ (fun z : P => g z.2 + z.1 • h z.2) Ω :=
    (hg.comp hsnd hspace).add (contDiff_fst.contDiffOn.smul (hh.comp hsnd hspace))
  have hG := (assembleMetricComponents S).contDiff.comp_contDiffOn hField
  have hp (s : ActionSlot ι) : ContDiffOn ℝ ∞ (fun z : P =>
      coordinateMetricFirstJet (fun y => g y + z.1 • h y) z.2 s) Ω := by
    have hg₁ := (contDiffOn_coordinateMetricFirstJet hU g hg s).comp hsnd hspace
    have hh₁ := (contDiffOn_coordinateMetricFirstJet hU h hh s).comp hsnd hspace
    refine (hg₁.add (contDiff_fst.contDiffOn.mul hh₁)).congr ?_
    intro z hz
    have hgD := (hg.contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by simp)
    have hhD := (hh.contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by simp)
    exact congrFun (coordinateMetricFirstJet_line g h z.2 z.1 hgD hhD) s
  have hC (i : ι) (s : ActionSlot ι) : ContDiffOn ℝ ∞ (fun z : P =>
      metricActionCoefficient S (a, i) s (assembleMetricComponents S (g z.2 + z.1 • h z.2))) Ω :=
    (contDiffOn_metricActionCoefficient S (a, i) s).comp hG
      (fun _ hz => det_fieldVariation_ne_zero S g h hz)
  have hk' (i : ι) : ContDiffOn ℝ ∞ (fun z : P => k z.2 i) Ω := by
    let eval : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact (eval.contDiff.comp_contDiffOn hk).comp hsnd hspace
  change ContDiffOn ℝ ∞ (fun z : P => ∑ i, k z.2 i * ∑ s,
    metricActionCoefficient S (a, i) s (assembleMetricComponents S (g z.2 + z.1 • h z.2)) *
      coordinateMetricFirstJet (fun y => g y + z.1 • h y) z.2 s) Ω
  exact ContDiffOn.sum fun i _ => (hk' i).mul (ContDiffOn.sum fun s _ => (hC i s).mul (hp s))

private theorem indicator_smooth_and_compact {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (hz : ∀ x ∈ U \ K, f x = 0) :
    (∀ x ∉ K, U.indicator f x = 0) ∧
      ContDiff ℝ ∞ (U.indicator f) ∧ HasCompactSupport (U.indicator f) := by
  have hzero (x : E) (hx : x ∉ K) : U.indicator f x = 0 := by
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, hz x ⟨hxU, hx⟩]
    · exact indicator_of_notMem hxU _
  refine ⟨hzero, contDiff_iff_contDiffAt.mpr fun x => ?_, HasCompactSupport.intro hK hzero⟩
  by_cases hx : x ∈ U
  · exact (hf.contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq
      (by filter_upwards [hU.mem_nhds hx] with y hy; exact indicator_of_mem hy _)
  · have hxK : x ∈ Kᶜ := fun hxK => hx (hKU hxK)
    have hEq : U.indicator f =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact hzero y hy
    exact contDiffAt_const.congr_of_eventuallyEq hEq

private theorem integral_coordinatePartial_eq_zero (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (a : Index) :
    (∫ x, coordinatePartial f x a) = 0 := by
  let v : E := EuclideanSpace.single a 1
  have hiD : Integrable (fun u => fderiv ℝ f u v) :=
    (AnalysisFormalization.X02.CompactIBP.continuous_directional hf v).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have hi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure E)) (f := fun _ : E => (1 : ℝ)) (g := f) (v := v)
    (by simp) (by simpa using hiD) (by simpa using hi)
    (fun _ _ => differentiableAt_const (1 : ℝ)) (fun y _ => hf.differentiable (by simp) y)
  change (∫ x, fderiv ℝ f x v) = 0
  simpa only [one_mul, fderiv_const_apply, zero_apply, zero_mul, integral_zero, neg_zero] using hh

private theorem integrableOn_and_integral_coordinateDivergence_eq_zero {U K : Set E}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (F : E → Index → ℝ)
    (hF : ∀ a, ContDiffOn ℝ ∞ (fun y => F y a) U)
    (hZero : ∀ y ∈ U \ K, ∀ a, F y a = 0) :
    IntegrableOn (coordinateDivergence F) K ∧ (∫ y in K, coordinateDivergence F y) = 0 := by
  let V (a : Index) := U.indicator (fun y => F y a)
  let D (y : E) := ∑ a, coordinatePartial (V a) y a
  have hV (a : Index) : (∀ y ∉ K, V a y = 0) ∧ ContDiff ℝ ∞ (V a) ∧ HasCompactSupport (V a) :=
    indicator_smooth_and_compact hU hK hKU _ (hF a) (fun y hy => hZero y hy a)
  have hDi (a : Index) : Integrable (fun y => coordinatePartial (V a) y a) := by
    let v : E := EuclideanSpace.single a 1
    exact (AnalysisFormalization.X02.CompactIBP.continuous_directional (hV a).2.1 v).integrable_of_hasCompactSupport
      ((hV a).2.2.fderiv_apply ℝ v)
  have hDInt : Integrable D := integrable_finsetSum Finset.univ fun a _ => hDi a
  have hD0 : (∫ y, D y) = 0 := by
    rw [show D = (fun y => ∑ a, coordinatePartial (V a) y a) from rfl,
      integral_finsetSum Finset.univ (fun a _ => hDi a)]
    simp only [fun a => integral_coordinatePartial_eq_zero (V a) (hV a).2.1 (hV a).2.2 a,
      Finset.sum_const_zero]
  have hEq : EqOn D (coordinateDivergence F) K := by
    intro x hx
    unfold coordinateDivergence D
    apply Finset.sum_congr rfl
    intro a _
    have heq : V a =ᶠ[𝓝 x] (fun y => F y a) := by
      filter_upwards [hU.mem_nhds (hKU hx)] with y hy
      exact indicator_of_mem hy _
    exact DFunLike.congr_fun heq.fderiv_eq (EuclideanSpace.single a 1)
  have hDout (x : E) (hx : x ∉ K) : D x = 0 := by
    have hzero (a : Index) : V a =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact (hV a).1 y hy
    unfold D
    apply Finset.sum_eq_zero
    intro a _
    rw [coordinatePartial, (hzero a).fderiv_eq]
    simp only [fderiv_const_apply, zero_apply]
  have hAE : D =ᵐ[(volume : Measure E).restrict K] coordinateDivergence F := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) hK.measurableSet] with y hy
    exact hEq hy
  refine ⟨hDInt.integrableOn.congr hAE, ?_⟩
  rw [← setIntegral_congr_fun hK.measurableSet hEq,
    setIntegral_eq_integral_of_forall_compl_eq_zero hDout, hD0]

private theorem affine_field_translate {ι : Type*} (g h : E₀ → ι → ℝ) (s t : ℝ) :
    (fun y => (g y + s • h y) + t • h y) = fun y => g y + (s + t) • h y := by
  funext y
  rw [add_smul, add_assoc]

def quadraticEulerBoundaryVector {ι : Type*} [Fintype ι] (S : ι → Mat)
    (g h k : E₀ → ι → ℝ) (x : E₀) (a : Index) : ℝ :=
  deriv (fun t : ℝ => linearizedEulerBoundaryVector S (fun y => g y + t • h y) h k x a) 0

/-- The third variation of the actual density along the same two equal
metric variations and the independent test. -/
def coordinateActionThirdVariationDensity {ι : Type*} [Fintype ι] (S : ι → Mat)
    (g h k : E₀ → ι → ℝ) (x : E₀) : ℝ :=
  deriv (fun t : ℝ => coordinateActionHessianDensity S (fun y => g y + t • h y) h k x) 0

private theorem contDiffOn_shiftedEulerBoundary {ι : Type*} [Fintype ι]
    (S : ι → Mat) (g h k : E₀ → ι → ℝ) {U : Set E₀}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U) (hk : ContDiffOn ℝ ∞ k U)
    (a : Index) : ContDiffOn ℝ ∞ (fun z : P =>
      linearizedEulerBoundaryVector S (fun y => g y + z.1 • h y) h k z.2 a)
      (fieldVariationDomain S g h U) := by
  let Ω := fieldVariationDomain S g h U
  let F (z : P) := eulerVariationBoundaryVector S (fun y => g y + z.1 • h y) k z.2 a
  have hΩ := isOpen_fieldVariationDomain S g h hU hg hh
  have hF := contDiffOn_parameterizedEulerBoundary S g h k hU hg hh hk a
  have hc : ContDiffOn ℝ ∞ (fun z => fderiv ℝ F z ((1 : ℝ),(0 : E₀))) Ω :=
    (hF.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  apply hc.congr
  intro z hz
  have hD := hasDerivAt_parameterSlice F z.1 z.2
    ((hF.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp))
  unfold linearizedEulerBoundaryVector
  have hPath : (fun t => eulerVariationBoundaryVector S (fun y => (g y + z.1 • h y) + t • h y)
        k z.2 a) = (fun t => F (z.1 + t,z.2)) := by
    funext t
    rw [affine_field_translate g h z.1 t]
  rw [hPath, deriv_comp_const_add (fun t => F (t,z.2)) z.1 0, add_zero]
  exact hD.deriv

private theorem contDiffOn_quadraticEulerBoundaryVector {ι : Type*} [Fintype ι]
    (S : ι → Mat) (g h k : E₀ → ι → ℝ) {U : Set E₀}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U) (hk : ContDiffOn ℝ ∞ k U)
    (hn : ∀ x ∈ U, (assembleMetricComponents S (g x)).det ≠ 0) (a : Index) :
    ContDiffOn ℝ ∞ (fun x => quadraticEulerBoundaryVector S g h k x a) U := by
  let Ω := fieldVariationDomain S g h U
  let F (z : P) := linearizedEulerBoundaryVector S (fun y => g y + z.1 • h y) h k z.2 a
  have hΩ := isOpen_fieldVariationDomain S g h hU hg hh
  have hF := contDiffOn_shiftedEulerBoundary S g h k hU hg hh hk a
  have h0 (x : E₀) (hx : x ∈ U) : (0,x) ∈ Ω := zero_mem_nonsingularVariationDomain _ _ x hx (hn x hx)
  have hc : ContDiffOn ℝ ∞ (fun z => fderiv ℝ F z ((1 : ℝ),(0 : E₀))) Ω :=
    (hF.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  apply (hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn h0).congr
  intro x hx
  exact (hasDerivAt_parameterSlice F 0 x
    ((hF.contDiffAt (hΩ.mem_nhds (h0 x hx))).differentiableAt (by simp))).deriv

private theorem hasDerivAt_coordinateActionHessianDensity_shift {ι : Type*} [Fintype ι]
    (S : ι → Mat) (g h k : E₀ → ι → ℝ) (x : E₀)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x)
    (hn : (assembleMetricComponents S (g x)).det ≠ 0) :
    HasDerivAt (fun t : ℝ => coordinateActionHessianDensity S (fun y => g y + t • h y) h k x)
      (coordinateActionThirdVariationDensity S g h k x) 0 := by
  let D := actionStateDomain (ι := ι)
  let z := actionState S g x
  let v := actionState S h x
  let w := actionState S k x
  let F (q : Mat × (ActionSlot ι → ℝ)) := secondFDeriv (actionDensityOnState S) q v w
  have hFirst : ContDiffOn ℝ ∞ (fderiv ℝ (actionDensityOnState S)) D :=
    (contDiffOn_actionDensityOnState S).fderiv_of_isOpen isOpen_actionStateDomain (by simp)
  have hSecond : ContDiffOn ℝ ∞ (secondFDeriv (actionDensityOnState S)) D :=
    hFirst.fderiv_of_isOpen isOpen_actionStateDomain (by simp)
  have hF : ContDiffOn ℝ ∞ F D :=
    (hSecond.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hG : ContDiff ℝ ∞ (fieldSegment z v) := contDiff_const.add (contDiff_id.smul contDiff_const)
  have h0 : fieldSegment z v 0 ∈ D := by
    simpa only [fieldSegment, zero_smul, add_zero] using (show z ∈ D from hn)
  have hp : ContDiffAt ℝ ∞ (F ∘ fieldSegment z v) 0 :=
    ((hF.contDiffAt (isOpen_actionStateDomain.mem_nhds h0)).comp 0 hG.contDiffAt)
  have hEq : (fun t : ℝ => coordinateActionHessianDensity S (fun y => g y + t • h y) h k x) =
      F ∘ fieldSegment z v := by
    funext t
    change secondFDeriv (actionDensityOnState S) (actionState S (fun y => g y + t • h y) x) v w =
      secondFDeriv (actionDensityOnState S) (fieldSegment z v t) v w
    rw [actionState_affine S g h x hg hh t]
  unfold coordinateActionThirdVariationDensity
  rw [hEq]
  exact (hp.differentiableAt (by simp)).hasDerivAt

private theorem hasDerivAt_shiftedLinearizedEulerPair {ι : Type*} [Fintype ι]
    (S : ι → Mat) (g h k : E₀ → ι → ℝ) {U : Set E₀}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U) (hk : ContDiffOn ℝ ∞ k U)
    (x : E₀) (hx : x ∈ U) (hn : (assembleMetricComponents S (g x)).det ≠ 0) :
    HasDerivAt (fun t : ℝ => ∑ i, k x i * deriv
      (fun u => coordinateDensityEuler S (fun y => g y + u • h y) x i) t)
      (coordinateActionThirdVariationDensity S g h k x -
        coordinateDivergence (quadraticEulerBoundaryVector S g h k) x) 0 := by
  let Ω := fieldVariationDomain S g h U
  have hΩ := isOpen_fieldVariationDomain S g h hU hg hh
  have h0 : (0,x) ∈ Ω := zero_mem_nonsingularVariationDomain _ _ x hx hn
  have hH := hasDerivAt_coordinateActionHessianDensity_shift S g h k x
    ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    ((hh.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) hn
  have hDiv : HasDerivAt (fun t : ℝ => coordinateDivergence
      (linearizedEulerBoundaryVector S (fun y => g y + t • h y) h k) x)
      (coordinateDivergence (quadraticEulerBoundaryVector S g h k) x) 0 := by
    unfold coordinateDivergence quadraticEulerBoundaryVector
    exact HasDerivAt.fun_sum fun a _ => hasDerivAt_coordinatePartial_parameterSlice _ hΩ
      (contDiffOn_shiftedEulerBoundary S g h k hU hg hh hk a) x h0 a
  apply (hH.sub hDiv).congr_of_eventuallyEq
  have hNear : (fun t : ℝ => (t,x)) ⁻¹' Ω ∈ 𝓝 (0 : ℝ) :=
    (hΩ.preimage (continuous_id.prodMk continuous_const)).mem_nhds h0
  filter_upwards [hNear] with t ht
  let Uₜ := (fun y : E₀ => (t,y)) ⁻¹' Ω
  have hUₜ : IsOpen Uₜ := hΩ.preimage (continuous_const.prodMk continuous_id)
  have hSub : Uₜ ⊆ U := fun _ hy => hy.1
  have hND (y : E₀) (hy : y ∈ Uₜ) := det_fieldVariation_ne_zero S g h (U := U) (z := (t, y)) hy
  have hPair := linearizedCoordinateDensityEuler_pairing_eq_hessian_sub_divergence
    S (fun y => g y + t • h y) h k hUₜ ((hg.add (hh.const_smul t)).mono hSub)
    (hh.mono hSub) (hk.mono hSub) x ht (hND x ht)
  have he (i : ι) : linearizedCoordinateDensityEuler S (fun y => g y + t • h y) h x i =
      deriv (fun u => coordinateDensityEuler S (fun y => g y + u • h y) x i) t := by
    unfold linearizedCoordinateDensityEuler
    have hu : (fun u => coordinateDensityEuler S (fun y => (g y + t • h y) + u • h y) x i) =
        (fun u => coordinateDensityEuler S (fun y => g y + (t + u) • h y) x i) := by
      funext u
      rw [affine_field_translate g h t u]
    rw [hu, deriv_comp_const_add (fun u => coordinateDensityEuler S (fun y => g y + u • h y) x i) t 0,
      add_zero]
  simpa only [he, Pi.sub_apply] using hPair

theorem quadraticCoordinateDensityEuler_pairing_eq_thirdVariation_sub_divergence
    {ι : Type*} [Fintype ι] (S : ι → Mat) (g h k : E₀ → ι → ℝ) {U : Set E₀}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U) (hk : ContDiffOn ℝ ∞ k U)
    (x : E₀) (hx : x ∈ U) (hn : (assembleMetricComponents S (g x)).det ≠ 0) :
    (∑ i, k x i * deriv (deriv (fun u : ℝ => coordinateDensityEuler S (fun y => g y + u • h y) x i)) 0) =
      coordinateActionThirdVariationDensity S g h k x -
        coordinateDivergence (quadraticEulerBoundaryVector S g h k) x := by
  classical
  have hd (i : ι) : DifferentiableAt ℝ (deriv (fun u : ℝ =>
      coordinateDensityEuler S (fun y => g y + u • h y) x i)) 0 := by
    let e (_ : E₀) (j : ι) : ℝ := if j = i then 1 else 0
    simpa only [e, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq'] using
      (hasDerivAt_shiftedLinearizedEulerPair S g h e hU hg hh contDiffOn_const x hx hn).differentiableAt
  have hD := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hd i).hasDerivAt.const_mul (k x i)
  exact hD.unique (hasDerivAt_shiftedLinearizedEulerPair S g h k hU hg hh hk x hx hn)

/-- Compact support removes the true second boundary variation exactly. -/
theorem integral_quadraticCoordinateDensityEuler_pair_eq_thirdVariation
    {ι : Type*} [Fintype ι] (S : ι → Mat) (g h k : E₀ → ι → ℝ) {U K : Set E₀}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U) (hk : ContDiffOn ℝ ∞ k U)
    (hn : ∀ x ∈ U, (assembleMetricComponents S (g x)).det ≠ 0)
    (hZero : ∀ x ∈ U \ K, k x = 0) :
    (∫ x in K, ∑ i, k x i * deriv (deriv (fun u : ℝ => coordinateDensityEuler S (fun y => g y + u • h y) x i)) 0) =
      ∫ x in K, coordinateActionThirdVariationDensity S g h k x := by
  have hBzero (x : E₀) (hx : x ∈ U \ K) (a : Index) : quadraticEulerBoundaryVector S g h k x a = 0 := by
    unfold quadraticEulerBoundaryVector linearizedEulerBoundaryVector
    simp only [eulerVariationBoundaryVector, hZero x hx, Pi.zero_apply, zero_mul, Finset.sum_const_zero, deriv_const]
  obtain ⟨hDivI, hDiv⟩ := integrableOn_and_integral_coordinateDivergence_eq_zero hU hK hKU
    (quadraticEulerBoundaryVector S g h k) (contDiffOn_quadraticEulerBoundaryVector S g h k hU hg hh hk hn) hBzero
  have hP : ContinuousOn (fun x => ∑ i, k x i * (deriv (deriv (fun u : ℝ =>
      coordinateDensityEuler S (fun y => g y + u • h y) x i)) 0)) U := by
    have hQ := (coordinateDensityEuler_affine_variations_contDiffOn S hU g h hg hh hn).2
    exact continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hk.continuousOn).mul
        ((continuous_apply i).comp_continuousOn hQ.continuousOn)
  have hPI := (hP.mono hKU).integrableOn_compact (μ := (volume : Measure E₀)) hK
  calc
    _ = (∫ x in K, ∑ i, k x i * deriv (deriv (fun u : ℝ => coordinateDensityEuler S (fun y => g y + u • h y) x i)) 0) +
        ∫ x in K, coordinateDivergence (quadraticEulerBoundaryVector S g h k) x := by rw [hDiv, add_zero]
    _ = _ := by
      rw [← integral_add hPI hDivI]
      apply setIntegral_congr_fun hK.measurableSet
      intro x hx
      dsimp only
      rw [quadraticCoordinateDensityEuler_pairing_eq_thirdVariation_sub_divergence S g h k hU hg hh hk
        x (hKU hx) (hn x (hKU hx)), sub_add_cancel]

end AnalysisFormalization.V03.Palatini
