module

public import AnalysisFormalization.Results.MinkowskiCausalRelation
public import AnalysisFormalization.Results.MinkowskiNonvacuity

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.CausalTransportResults

open Set Filter
open TopologicalSpace (Opens)
open scoped Topology
open AnalysisFormalization.Geometry.ConnectionDifference AnalysisFormalization.Geometry.FiniteCausalVolume
open AnalysisFormalization.Geometry.OpenRegion AnalysisFormalization.HarmonicShear.Bounds

local notation "Full" => (⊤ : Opens CoordinateSpace)

/-- The full Minkowski open subspacetime has compact causal diamonds and locally
no causal return for the standard future time orientation. -/
theorem minkowski_globalHyperbolicity :
    ∃ o : TimeOrientation (restrictBilinear (⊤ : Opens CoordinateSpace) flatField),
      IntrinsicPiecewiseGlobalHyperbolicity o := by
  let o := minkowskiTimeOrientationTop
  refine ⟨o, ?_⟩
  let time : Full → ℝ := fun p => Real.sqrt 2 * p.val 0
  have hTime : Continuous time :=
    continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_subtype_val)
  have hRel (p q : Full) :
      (p, q) ∈ intrinsicPiecewiseCausalRelation o ↔ dist q p ≤ time q - time p := by
    rw [minkowski_causalRelation_iff o (fun _ => rfl),
      show dist q p = ‖q.val - p.val‖ from dist_eq_norm q.val p.val, mul_sub]
  -- Both halves of a causal diamond contribute to its elapsed time.
  have hRadius {a z b : Full} (haz : (a, z) ∈ intrinsicPiecewiseCausalRelation o)
      (hzb : (z, b) ∈ intrinsicPiecewiseCausalRelation o) : dist z a ≤ time b - time a := by
    linarith [(hRel a z).mp haz, (hRel z b).mp hzb, dist_nonneg (x := b) (y := z)]
  constructor
  · intro a b
    let _ : ProperSpace Full := ProperSpace.of_isClosed (s := (Set.univ : Set CoordinateSpace)) isClosed_univ
    apply (isCompact_closedBall a (time b - time a)).of_isClosed_subset
    · simp_rw [hRel]
      exact (isClosed_le (continuous_id.dist continuous_const) (hTime.sub continuous_const)).inter
        (isClosed_le (continuous_const.dist continuous_id) (continuous_const.sub hTime))
    · intro z hz
      exact hRadius hz.1 hz.2
  · intro x U hU
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hU
    let I := Ioo (time x - ε / 4) (time x + ε / 4)
    have hI : I ∈ 𝓝 (time x) := Ioo_mem_nhds (by linarith) (by linarith)
    refine ⟨Metric.ball x (ε / 2) ∩ time ⁻¹' I,
      inter_mem (Metric.ball_mem_nhds _ (half_pos hε)) (hTime.continuousAt.preimage_mem_nhds hI), ?_⟩
    intro a z b ha hb haz hzb
    apply hBall
    have hax : dist a x < ε / 2 := ha.1
    have hta : time x - ε / 4 < time a := ha.2.1
    have htb : time b < time x + ε / 4 := hb.2.2
    exact Metric.mem_ball.mpr (by linarith [dist_triangle z a x, hRadius haz hzb])

end AnalysisFormalization.CausalTransportResults