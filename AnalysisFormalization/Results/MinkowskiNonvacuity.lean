module

public import AnalysisFormalization.Counterexamples.HarmonicShear
public import AnalysisFormalization.Results.CausalTransportTheorems

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.CausalTransportResults

open Bundle Set Filter MeasureTheory
open TopologicalSpace (Opens)
open scoped ContDiff ENNReal Manifold Topology
open AnalysisFormalization.RicciSymbol AnalysisFormalization.Geometry AnalysisFormalization.HarmonicShear
open ConnectionDifference ManifoldMetric ManifoldMetricTransition ManifoldBilinear
open ManifoldMetricSequence ManifoldTensorNorm CovariantTensorNorm IntrinsicDhMeasure
open FiniteCausalVolume OpenRegion ActualTestLift CotangentAngularExtension
open UnitCosphere (Cosphere)
open AnalysisFormalization.Microlocal.Overlap UnitNullCompactness
open HarmonicShear.Bounds HarmonicShear.Reference

local notation "η" => flatField
local notation "e₀" => (EuclideanSpace.single (0 : Index) (1 : ℝ))

private theorem minkowski_lorentzSignature : HasLorentzSignature η := by
  intro x
  refine ⟨coordinateBasis, fun i j => ?_⟩
  have h : minkowski (coordinateBasis i) (coordinateBasis j) = TensorFrame.standardInverse i j := by
    change metricComponents (fun _ : CoordinateSpace => minkowski) x i j = _
    rw [minkowski_components_eq]
    fin_cases i <;> fin_cases j <;>
      norm_num [flatComponents, tag, TensorFrame.standardInverse, TensorFrame.signature, Fin.ext_iff]
  exact (fieldOfMetricComponents_apply (fun _ => minkowski) x
    (coordinateBasis i) (coordinateBasis j)).trans h

/-- The constant flat sequence satisfies the hypotheses for every auxiliary metric. -/
theorem minkowski_admissible (r : Metric (M := CoordinateSpace)) :
    Admissible r η (fun _ => η) := by
  have hComponents (c : CoordinateSpace) :
      metricComponents (coordinateBilinear (η - η) c) = fun _ => 0 := by
    funext y
    rw [coordinateComponents_sub, sub_self]
  refine {
    smoothLimit := flatField_isSmooth
    smoothSequence := fun _ => flatField_isSmooth
    lorentzLimit := minkowski_lorentzSignature
    lorentzSequence := fun _ => minkowski_lorentzSignature
    timeOriented := ⟨fun _ => e₀, contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const,
      fun x => (flatField_time_direction x).trans_lt (by norm_num)⟩
    vacuum := fun _ => vacuum_of_intrinsic_flatness η flatField_isFlat
    locallyUniform := ?_
    compactFirstDerivative := ?_ }
  · intro K _
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    apply Filter.Eventually.of_forall
    intro n x _
    have hZero : physicalNorm2 r (η - η) x = 0 := by
      rw [physicalNorm2, frameComponents_eq_coordinate (η - η) x x (mem_chart_source _ x), hComponents]
      simp [norm2, energy2]
    simpa only [hZero, dist_self] using hε
  · intro K _
    refine ⟨0, le_rfl, fun n => ?_⟩
    have hSmooth := IntrinsicCov2.isSmooth_difference η η flatField_isSmooth flatField_isSmooth
    have hZero : normScalar r (η - η) = (0 : CoordinateSpace → ℝ) := by
      funext x
      rw [normScalar_eq_chart r (η - η) hSmooth x x (mem_chart_source _ x)]
      rw [coordinateDerivativeTensor, hComponents]
      simp [covariantJet, coordinateJet, norm3, energy3]
    change eLpNormEssSup (normScalar r (η - η)) _ ≤ _
    rw [hZero, eLpNormEssSup_zero]
    exact zero_le

attribute [local instance] puncturedMeasurable puncturedBorel

/-- The forward theorem applied to the constant sequence, with all conclusions on one subsequence. -/
theorem minkowski_forwardKineticLimit (r : Metric (M := CoordinateSpace)) :
    let h := minkowski_admissible r
    ∃ (σ : ℕ → ℕ) (μ : Measure (Cosphere r)), StrictMono σ ∧
      (∃ A : IntrinsicAmplitudeCovariance r,
        HasOriginalIntrinsicAmplitude r η (fun _ => η) h.smoothLimit h.smoothSequence
          h.lorentzLimit.isNondegenerate σ A ∧
        HasIntrinsicPhysicalContraction r η h.lorentzLimit.isNondegenerate A μ) ∧
      QuadraticConclusions r η h.lorentzLimit μ ∧ CosphereTransport r η μ ∧
      ∀ (U : Opens CoordinateSpace) (o : TimeOrientation (restrictBilinear U η)),
        IntrinsicPiecewiseGlobalHyperbolicity o →
        ∃ ν : Measure (puncturedCotangent (M := U)), RegionConclusions U r η h.lorentzLimit μ ν :=
  forwardKineticLimit r η (fun _ => η) (minkowski_admissible r)

/-- The future direction on the whole open subspacetime is the zeroth coordinate vector. -/
def minkowskiTimeOrientationTop : TimeOrientation (restrictBilinear (⊤ : Opens CoordinateSpace) η) where
  vector := fun _ => e₀
  smooth := by
    let V : ChartVectorField.Field (M := (⊤ : Opens CoordinateSpace)) := fun _ => e₀
    change ChartVectorField.IsSmooth V
    intro c
    let e := trivializationAt CoordinateSpace (TangentSpace Model) c
    have hc : c ∈ e.baseSet := mem_chart_source CoordinateSpace c
    apply (e.contMDiffAt_section_iff (IB := Model) (s := V) hc).mpr
    change ContMDiffAt Model Model ∞ (ChartVectorField.frameVector V c) c
    apply (contMDiffAt_const (c := e₀)).congr_of_eventuallyEq
    filter_upwards [(chartAt CoordinateSpace c).open_source.mem_nhds (mem_chart_source _ c)] with x hx
    have h := ChartVectorField.tangentFrame_frameVector V c x hx
    rw [tangentFrame_openSubtype _ c x hx] at h
    exact (tangentFrame_self c.val x.val _).symm.trans h
  timelike := fun x => (flatField_time_direction x.val).trans_lt (by norm_num)

end AnalysisFormalization.CausalTransportResults
