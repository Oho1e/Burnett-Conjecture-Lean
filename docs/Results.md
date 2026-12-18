# A guide to the formal results

[Project overview](../README.md) · [Verification instructions](Verification.md)

Each link takes you to a declaration in the Lean source. The short
descriptions are a reading guide. Consult the linked types for the full
assumptions and quantifiers.

## Reading the forward limit theorem

Start with [`forwardKineticLimit`](../AnalysisFormalization/Results/CausalTransportTheorems.lean#L34) in the namespace
`AnalysisFormalization.CausalTransportResults`. Its conclusion,
[`ForwardKineticLimit`](../AnalysisFormalization/Results/CausalTransportStatements.lean#L105), packages three steps.

1. **Choose one subsequence and one measure.** For any sequence satisfying
   [`Admissible`](../AnalysisFormalization/Results/CausalTransportStatements.lean#L29), the theorem gives a strictly increasing subsequence
   map and a measure on the unit cosphere of the auxiliary metric. The unit
   cosphere represents positive cotangent rays. [`QuadraticConclusions`](../AnalysisFormalization/Results/CausalTransportStatements.lean#L51)
   gives finiteness over compact base sets, concentration on the null cone,
   vanishing scalar curvature, and the Einstein moment identity.
2. **Transport the same measure.** [`CosphereTransport`](../AnalysisFormalization/Results/CausalTransportStatements.lean#L45) uses
   [`DegreeOneCompactBase`](../AnalysisFormalization/Results/CausalTransportStatements.lean#L40). The tests are smooth away from the zero
   section, positively homogeneous of degree one, and compactly supported
   in the base variable.
3. **Fix a region and lift.** For each open region and time orientation
   satisfying [`IntrinsicPiecewiseGlobalHyperbolicity`](../AnalysisFormalization/Geometry/Causality/IntrinsicPiecewiseStrongCausality.lean#L27),
   [`RegionConclusions`](../AnalysisFormalization/Results/CausalTransportStatements.lean#L79) describes a full-momentum measure with
   locally finite second moments. The lifted measure can depend on the
   region. The ray measure in the first two steps is fixed throughout.

The convergence and derivative hypotheses use
[`LocallyUniformlyConverges`](../AnalysisFormalization/Geometry/ManifoldMetricSequence.lean#L35)
and [`CompactDhBound`](../AnalysisFormalization/Geometry/AuxiliaryAdmissibility.lean#L202).
For a concrete example, [`minkowski_admissible`](../AnalysisFormalization/Results/MinkowskiNonvacuity.lean#L36)
checks the constant flat sequence and
[`minkowski_globalHyperbolicity`](../AnalysisFormalization/Results/MinkowskiGlobalHyperbolicity.lean#L20)
checks the full Minkowski region.

## Measures and transport

| Mathematical question | Lean entry points |
|---|---|
| How are the subsequence, covariance and ray measure chosen together? | [`exists_quadraticOriginalMeasure`](../AnalysisFormalization/Analysis/Microlocal/Overlap/OriginalQuadraticTheorem.lean#L24) |
| How is the base marginal identified and the measure disintegrated over the base? | [`baseMarginal_and_angularDisintegration`](../AnalysisFormalization/Analysis/BaseMarginal/IntrinsicBaseMarginalCorollary.lean#L83) and [`BaseMarginalAndAngularDisintegration`](../AnalysisFormalization/Analysis/BaseMarginal/IntrinsicBaseMarginalCorollary.lean#L26) |
| What connects the quadratic limit to transport? | [`QuadraticWitness`](../AnalysisFormalization/Results/CausalTransportStatements.lean#L65), [`VariationalTransport`](../AnalysisFormalization/Results/CausalTransportStatements.lean#L74) and [`variationalTransport`](../AnalysisFormalization/Results/CausalTransportTheorems.lean#L25) |
| How can the time orientation be specified? | [`continuousForwardKineticLimit`](../AnalysisFormalization/Results/OrientedKineticLimits.lean#L65), [`openFutureKineticLimit`](../AnalysisFormalization/Results/OrientedKineticLimits.lean#L243) and [`inheritedForwardKineticLimit`](../AnalysisFormalization/Results/OrientedKineticLimits.lean#L93) |
| How is the full-momentum lift obtained for regular piecewise causal curves? | [`exists_fullMomentumEinsteinLift_of_regularIntrinsicPiecewise`](../AnalysisFormalization/Geometry/Cotangent/CausalPulse/AmbientEinsteinLift.lean#L125) and [`HasFullMomentumEinsteinEquations`](../AnalysisFormalization/Geometry/Cotangent/CausalPulse/AmbientEinsteinLift.lean#L40) |

The quadratic witness includes the covariance and the local pairings
from which the ray measure arises. The transport result uses this
information in addition to the moment identities.

## Projection and compactness

- [`exists_originalGeneralProjection`](../AnalysisFormalization/Analysis/GaugeProjection/OriginalGeneralProjection.lean#L122) gives a common subsequence and measure for the projected
  derivatives. [`HasOriginalGeneralProjectionOnChart`](../AnalysisFormalization/Analysis/GaugeProjection/OriginalGeneralProjection.lean#L53)
  specifies the multiplier, norm limits, source bound and angular pairings.
- [`exists_originalGeneralProjection_euclidean`](../AnalysisFormalization/Analysis/GaugeProjection/EuclideanProjectionBounds.lean#L140) gives the Euclidean
  norm version. In [`EuclideanProjectedSourceBound`](../AnalysisFormalization/Analysis/GaugeProjection/EuclideanProjectionBounds.lean#L118)
  a common Lipschitz bound is fixed before the constant is chosen. The
  constant then works for every admissible extension family and every
  sequence index.
- [`vacuumOpen_strongCompactness`](../AnalysisFormalization/Analysis/GaugeProjection/StrongCompactness/VacuumStrongCompactness.lean#L46) characterizes vacuum on an open set by decay of the projected
  energy there. It also gives a vanishing result for the ray measure under
  strong convergence of the unprojected derivatives.

## Energy and Fourier estimates

| Topic | Lean entry points |
|---|---|
| First-order energy estimates with Lipschitz coefficients | [`originalRadianScalarLipschitzEnergy`](../AnalysisFormalization/Analysis/PrincipalEnergy/Energy/OriginalLipschitzEnergy.lean#L143) and [`originalRadianHermitianLipschitzEnergy`](../AnalysisFormalization/Analysis/PrincipalEnergy/Energy/OriginalLipschitzEnergy.lean#L166) |
| Continuity of the complete cubic energy | [`completeRadianCubic_continuity`](../AnalysisFormalization/Analysis/CubicEnergy/CompleteEnergy/CompleteRadianCubicContinuity.lean#L76) |
| Quantitative freezing with finite derivative bounds | [`exists_quantitative_freezing`](../AnalysisFormalization/Analysis/PrincipalEnergy/Freezing/QuantitativeFreezing.lean#L26) |
| Freezing from localized operator hypotheses | [`operatorFixed`](../AnalysisFormalization/Analysis/PrincipalEnergy/Freezing/SelfAdjointFreezing.lean#L80) and [`operatorFreezing`](../AnalysisFormalization/Analysis/PrincipalEnergy/Freezing/SelfAdjointFreezing.lean#L143) |
| Angular summation and trilinear bounds over all scales | [`exists_analyticNear_original_allScale_of_atlases`](../AnalysisFormalization/Analysis/AllScaleTransfer/OriginalAtlasFormBounds.lean#L46), [`AnalyticNearFormBound`](../AnalysisFormalization/Analysis/AllScaleTransfer/AnalyticNearData.lean#L105) and [`actualCapLp3`](../AnalysisFormalization/Analysis/AllScaleTransfer/NearCapExtensions.lean#L151) |
| Correction operators, adjoints and Lipschitz commutators | [`exists_lipschitzGradientCorrectionBounds`](../AnalysisFormalization/Analysis/CubicEnergy/AngularCorrection/LipschitzGradientCorrectionBounds.lean#L31) and [`LipschitzGradientCorrectionBounds`](../AnalysisFormalization/Analysis/CubicEnergy/AngularCorrection/LipschitzGradientCorrectionBounds.lean#L17) |
| Angular profiles and a radial weight equal to the radius at high frequency | [`angularCorrectionBounds`](../AnalysisFormalization/Analysis/CubicEnergy/AngularCorrection/RadialExtension.lean#L147) and [`exists_inhomogeneousRadialLipschitzGradientCorrectionBounds`](../AnalysisFormalization/Analysis/CubicEnergy/AngularCorrection/InhomogeneousRadialCorrectionBounds.lean#L61) |

In the quantitative freezing estimate the leading constant is chosen
before the scale. The lower-order constant may depend on the scale and
additional bounds. Both precede the choice of center and test field.

## Special cases and counterexamples

| Topic | Lean entry points |
|---|---|
| Rigidity of a limit of flat metrics | [`isFlat_of_original_flat_sequence`](../AnalysisFormalization/Geometry/FlatRigidity.lean#L192) |
| Two-polarization Rosen waves and intrinsic transport | [`two_polarization_rosen_closure`](../AnalysisFormalization/Rosen/Closure.lean#L97) and [`rosenIntrinsic`](../AnalysisFormalization/Rosen/IntrinsicTransport.lean#L332) |
| A multiscale Rosen example | [`rosen_multiscale_full_example`](../AnalysisFormalization/Counterexamples/Rosen/Closure.lean#L17) |
| A shear example for harmonic-coordinate source estimates | [`harmonic_coordinate_source_counterexample`](../AnalysisFormalization/Counterexamples/HarmonicShear.lean#L105) |
| A trilinear example and fixed projections away from the null cone | [`auxiliary_trilinear_counterexample`](../AnalysisFormalization/Analysis/Cubic/Counterexample.lean#L49) and [`fixed_offNull_gradient_localization_away_zero`](../AnalysisFormalization/Analysis/Cubic/OffNullProjection.lean#L208) |
| Rotating null moments and failure of transport | [`rotating_null_moment_counterexample`](../AnalysisFormalization/Counterexamples/RotatingNull/NoTransport.lean#L124) |
| A Bianchi example with no intrinsic null-ray representation | [`exists_bianchi_intrinsic_counterexample`](../AnalysisFormalization/Counterexamples/Bianchi.lean#L774) |

These examples test specific hypotheses. For instance, the rotating
null-moment example starts from a prescribed tensor. It illustrates why a
pointwise moment representation by itself does not imply transport.

## Coordinate oscillations and auxiliary tests

The namespace AnalysisFormalization.CoordinateOscillations contains the
following independent results. They do not enter the proof of the forward
limit theorem.

| Question | Entry points |
|---|---|
| The global change of one spatial coordinate and the obstruction to a common scale | [`global_stretch`](../AnalysisFormalization/Counterexamples/CoordinateOscillations/Stretch.lean#L107), [`no_common_scale`](../AnalysisFormalization/Counterexamples/CoordinateOscillations/Stretch.lean#L141) |
| Flatness of the pullback and its only nonconstant metric component | [`flat_pullback`](../AnalysisFormalization/Counterexamples/CoordinateOscillations/Flat.lean#L43), [`pullback_formula`](../AnalysisFormalization/Counterexamples/CoordinateOscillations/Flat.lean#L57), [`component_partial`](../AnalysisFormalization/Counterexamples/CoordinateOscillations/Flat.lean#L83) |
| Distributional limit of the squared derivative | [`raw_square_limit`](../AnalysisFormalization/Counterexamples/CoordinateOscillations/WeakLimit.lean#L94) |
| Decay of localized Fourier energy away from the two longitudinal rays | [`gradient_modes`](../AnalysisFormalization/Counterexamples/CoordinateOscillations/Directions.lean#L45), [`off_axis_decay`](../AnalysisFormalization/Counterexamples/CoordinateOscillations/Directions.lean#L87) |
| Pure gauge polarization and the vanishing quadratic symbol | [`longitudinal`](../AnalysisFormalization/Counterexamples/CoordinateOscillations/Flat.lean#L91) |
| Uniform convergence and vanishing of every locally finite physical measure with the limiting Einstein moments | [`metric_limit`](../AnalysisFormalization/Counterexamples/CoordinateOscillations/Physical.lean#L21), [`zero_physical_measure`](../AnalysisFormalization/Counterexamples/CoordinateOscillations/Physical.lean#L37) |
| Weak energy without a positive second-moment representation | [`weakEnergy_no_positive_moment`](../AnalysisFormalization/Counterexamples/CoordinateOscillations/Algebra.lean#L17) |
| The product identity and local negative Sobolev bounds | [`product_rule`](../AnalysisFormalization/Counterexamples/CoordinateOscillations/Product.lean#L17), [`product_divergence`](../AnalysisFormalization/Counterexamples/CoordinateOscillations/Product.lean#L29), [`fixed_test_estimate`](../AnalysisFormalization/Counterexamples/CoordinateOscillations/Product.lean#L57) |
| Measurable fluxes and a frequency-dependent test | [`weak_flux_vanishes`](../AnalysisFormalization/Counterexamples/CoordinateOscillations/Flux.lean#L50), [`moving_test`](../AnalysisFormalization/Counterexamples/CoordinateOscillations/Flux.lean#L75) |
| Failure of unweighted transport of a quadratic moment under a change of section | [`unweighted_section_failure`](../AnalysisFormalization/Counterexamples/CoordinateOscillations/Algebra.lean#L51) |

The coordinate example uses the two frequencies n and exp(n), starting
at n = 3 for the diffeomorphism. The weak square limit is 4. Directional
concentration is stated as decay outside every fixed pair of cones around
the positive and negative first spatial directions. The vanishing of the
physical measure follows separately from the Einstein moments of the flat
limit. The argument works for each auxiliary metric.

In the product estimate the second input of the measurable flux theorem
can be any measurable representative of a bounded weak derivative. The
moving test exhibits a limit equal to half the integral of the fixed
cutoff. For the general weighted change of unit section see
[`renormalized_quadratic_tests`](../AnalysisFormalization/Counterexamples/Bianchi/UnitNormalization.lean#L128).
