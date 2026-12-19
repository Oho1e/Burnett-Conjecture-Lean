module

public import AnalysisFormalization.Counterexamples.HarmonicShear.Bounds
public import AnalysisFormalization.Results.MinkowskiCausalCone
public import AnalysisFormalization.Geometry.Causality.IntrinsicPiecewiseCausalPaths
public import AnalysisFormalization.Geometry.Cotangent.OpenRegion.Metrics

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.CausalTransportResults

open Set
open TopologicalSpace (Opens)
open scoped ContDiff Manifold
open AnalysisFormalization.Geometry ConnectionDifference ManifoldMetric FiniteCausalVolume OpenRegion
open AnalysisFormalization.HarmonicShear AnalysisFormalization.HarmonicShear.Bounds

local notation "Ω" => (⊤ : Opens CoordinateSpace)

private theorem flatForm (x : Ω) (u v : CoordinateSpace) :
    restrictBilinear Ω flatField x u v = minkowski u v :=
  fieldOfMetricComponents_apply (fun _ => minkowski) x.val u v

private theorem causalSegment_displacement
    {o : TimeOrientation (restrictBilinear Ω flatField)}
    (hTime : ∀ x, o.vector x = EuclideanSpace.single 0 (1 : ℝ)) {p q : Ω}
    (h : HasIntrinsicFutureCausalSegment o p q) :
    ‖q.val - p.val‖ ≤ Real.sqrt 2 * (q.val 0 - p.val 0) := by
  obtain ⟨a, b, γ, hab, rfl, rfl, _, hγ⟩ := h
  apply minkowski_curve_endpoints hab (fun t => (γ t).val)
  intro t ht
  obtain ⟨v, hd, hSelf, hFuture⟩ := hγ t ht
  have hVal := (hasMFDerivAt_openSubtype_val Ω (γ t)).comp_hasMFDerivWithinAt t hd
  let velocity : CoordinateSpace := v
  refine ⟨velocity, ?_, (minkowski_future_iff velocity).1 ?_⟩
  · rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
    exact hVal.hasFDerivWithinAt
  · rw [hTime] at hFuture
    erw [flatForm] at hFuture
    erw [flatForm] at hSelf
    exact ⟨hSelf, hFuture⟩

private theorem causalSegment_of_displacement
    {o : TimeOrientation (restrictBilinear Ω flatField)}
    (hTime : ∀ x, o.vector x = EuclideanSpace.single 0 (1 : ℝ)) {p q : Ω}
    (h : ‖q.val - p.val‖ ≤ Real.sqrt 2 * (q.val 0 - p.val 0)) :
    HasIntrinsicFutureCausalSegment o p q := by
  let y : ℝ → CoordinateSpace := AffineMap.lineMap p.val q.val
  let γ (t : ℝ) : Ω := ⟨y t, trivial⟩
  have hy : ContDiff ℝ 1 y := (contDiff_id.smul contDiff_const).add contDiff_const
  refine ⟨0, 1, γ, zero_lt_one, Subtype.ext (AffineMap.lineMap_apply_zero _ _),
    Subtype.ext (AffineMap.lineMap_apply_one _ _), ?_, ?_⟩
  · intro t ht
    apply ContMDiffAt.contMDiffWithinAt
    exact contMDiffAt_iff.mpr ⟨(hy.continuous.subtype_mk _).continuousAt, hy.contDiffAt.contDiffWithinAt⟩
  · intro t ht
    refine ⟨q.val - p.val, ?_, ?_⟩
    · refine ⟨(hy.continuous.subtype_mk _).continuousAt.continuousWithinAt, ?_⟩
      exact (AffineMap.hasDerivAt_lineMap (a := p.val) (b := q.val) (x := t)).hasFDerivAt.hasFDerivWithinAt
    · rw [hTime, flatForm, flatForm]
      exact (minkowski_future_iff _).2 h

/-- The intrinsic piecewise causal endpoints in the whole Minkowski open region
are precisely the pairs whose displacement lies in the closed future cone. -/
theorem minkowski_causalRelation_iff
    (o : TimeOrientation (restrictBilinear Ω flatField))
    (hTime : ∀ x, o.vector x = EuclideanSpace.single 0 (1 : ℝ)) (p q : Ω) :
    (p, q) ∈ intrinsicPiecewiseCausalRelation o ↔
      ‖q.val - p.val‖ ≤ Real.sqrt 2 * (q.val 0 - p.val 0) := by
  constructor
  · intro h
    change Relation.ReflTransGen (HasIntrinsicFutureCausalSegment o) p q at h
    induction h with
    | refl => simp
    | @tail u v _ huv ih =>
      calc
        ‖v.val - p.val‖ ≤ ‖v.val - u.val‖ + ‖u.val - p.val‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ Real.sqrt 2 * (v.val 0 - u.val 0) + Real.sqrt 2 * (u.val 0 - p.val 0) :=
          add_le_add (causalSegment_displacement hTime huv) ih
        _ = _ := by ring
  · intro h
    exact Relation.ReflTransGen.single (causalSegment_of_displacement hTime h)

end AnalysisFormalization.CausalTransportResults
