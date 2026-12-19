module

public import AnalysisFormalization.Analysis.FrozenTransport.V03SegmentTaylor

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1400000

noncomputable section

namespace AnalysisFormalization.V03.Palatini

open Set Filter
open scoped ContDiff Topology

theorem hasDerivAt_affine_real (p dp t : ℝ) : HasDerivAt (fun u => p + u * dp) dp t := by
  simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const dp).const_add p

theorem hasDerivAt_deriv_product_affine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : V → ℝ) {U : Set V} (hU : IsOpen U) (hC : ContDiffOn ℝ ∞ C U) (G H : V) (hG : G ∈ U)
    (p dp q dq : ℝ) :
    HasDerivAt (deriv (fun t => C (fieldSegment G H t) * (p + t * dp) * (q + t * dq)))
      (secondFDeriv C G H H * p * q + 2 * fderiv ℝ C G H * (dp * q + p * dq) +
        2 * C G * dp * dq) 0 := by
  let a (t : ℝ) := C (fieldSegment G H t)
  let b (t : ℝ) := fderiv ℝ C (fieldSegment G H t) H
  let c (t : ℝ) := secondFDeriv C (fieldSegment G H t) H H
  let l (t : ℝ) := p + t * dp
  let r (t : ℝ) := q + t * dq
  let F (t : ℝ) := a t * l t * r t
  let dF (t : ℝ) := (b t * l t + a t * dp) * r t + a t * l t * dq
  have h0 : fieldSegment G H 0 ∈ U := by simpa only [fieldSegment, zero_smul, add_zero] using hG
  have hSegment (t : ℝ) : HasDerivAt (fieldSegment G H) H t := by
    change HasDerivAt (fun s : ℝ => G + s • H) H t
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const H).const_add G
  have hv (t : ℝ) (ht : fieldSegment G H t ∈ U) : HasDerivAt a (b t) t :=
    ((hC.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hSegment t)
  have hNear : deriv F =ᶠ[𝓝 (0 : ℝ)] dF := by
    have hOpen : IsOpen (fieldSegment G H ⁻¹' U) :=
      hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
    filter_upwards [hOpen.mem_nhds h0] with t ht
    exact (((hv t ht).mul (hasDerivAt_affine_real p dp t)).mul (hasDerivAt_affine_real q dq t)).deriv
  have hb : HasDerivAt b (c 0) 0 := by
    have hSmooth : ContDiffOn ℝ ∞ (fderiv ℝ C) U := hC.fderiv_of_isOpen hU (by simp)
    have hDiff := (hSmooth.contDiffAt (hU.mem_nhds h0)).differentiableAt (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ H).hasFDerivAt.comp_hasDerivAt 0
      (hDiff.hasFDerivAt.comp_hasDerivAt 0 (hSegment 0))
  have hl : HasDerivAt l dp 0 := hasDerivAt_affine_real p dp 0
  have hr : HasDerivAt r dq 0 := hasDerivAt_affine_real q dq 0
  have ha := hv 0 h0
  apply (((((hb.mul hl).add (ha.mul_const dp)).mul hr).add
      ((ha.mul hl).mul_const dq)).congr_of_eventuallyEq hNear).congr_deriv
  simp only [Pi.add_apply, Pi.mul_apply, a,b,c,l,r,fieldSegment,zero_smul,add_zero,zero_mul]
  ring

end AnalysisFormalization.V03.Palatini
