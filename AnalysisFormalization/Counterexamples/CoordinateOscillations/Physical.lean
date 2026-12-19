module

public import AnalysisFormalization.Counterexamples.CoordinateOscillations.Flat
public import AnalysisFormalization.Analysis.BaseMarginal.IntrinsicVacuumMarginal
public import AnalysisFormalization.Counterexamples.HarmonicShear

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace AnalysisFormalization.CoordinateOscillations
open MeasureTheory Filter
open scoped ContDiff Topology
open CubicExplicit

open Geometry Geometry.ManifoldMetric Geometry.ManifoldBilinear
open Geometry.ConnectionDifference Geometry.ContravariantTensor Geometry.IntrinsicScalarEinstein
open Geometry.UnitCosphere (Cosphere projection)
open F08.IntrinsicBaseMarginal HarmonicShear.Bounds
open Microlocal.Overlap (HasCosphereEinsteinMoments)
open scoped Manifold

/-- The limit in the pullback formula is exactly the Minkowski field. -/
theorem metric_limit (v w : Space) :
    TendstoUniformly (fun n x => HarmonicShear.metricPullback (chart n) x v w)
      (fun _ => HarmonicShear.minkowski v w) atTop := by
  have h := (((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul 6).mul_const
    |v 1|).mul_const |w 1|
  simp only [mul_zero,zero_mul] at h
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  filter_upwards [h.eventually (Iio_mem_nhds he), eventually_ge_atTop 3] with n hε hn
  intro x
  rw [pullback_formula hn, dist_comm, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (bounds hn _).1 (abs_nonneg _)) (abs_nonneg _)) hε

/-- No nonnegative physical ray measure with the limiting Einstein moments
survives, for any auxiliary Riemannian metric. -/
theorem zero_physical_measure (r : Metric (M := Space)) (μ : Measure (Cosphere r))
    (hFin : ∀ K : Set Space, IsCompact K → μ (projection ⁻¹' K) < ⊤)
    (hMom : HasCosphereEinsteinMoments r flatField
      (IsNondegenerate_of_hasMinkowskiSignature _ flatField_hasMinkowskiSignature) μ) :
    μ = 0 := by
  have hn := IsNondegenerate_of_hasMinkowskiSignature _ flatField_hasMinkowskiSignature
  have hs := IsSymmetric_of_hasMinkowskiSignature _ flatField_hasMinkowskiSignature
  have hm := auxiliaryEinsteinDensity_baseMarginal r flatField flatField_isSmooth hs hn μ hFin hMom
  have hv := vacuum_of_intrinsic_flatness _ flatField_isFlat
  have hsc (x : Space) : intrinsicScalar flatField hn x = 0 := by
    have hz : ricciBilinearForm flatField x = 0 := by
      ext u v
      exact hv x u v
    rw [intrinsicScalar,intrinsicTensorBase,hz,
      contractAt_eq_sum x (tensorTangentBasis x x (mem_chart_source CoordinateSpace x))]
    simp
  have hz := physicalMeasure_zero_over_vacuumOpen r flatField hn μ hm hsc
    Set.univ isOpen_univ (fun x _ => hv x)
  exact Measure.measure_univ_eq_zero.mp hz

end AnalysisFormalization.CoordinateOscillations
