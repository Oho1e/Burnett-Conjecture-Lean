module

public import AnalysisFormalization.Rosen.Geometry
public import AnalysisFormalization.Rosen.Screen
public import AnalysisFormalization.Rosen.Transport

@[expose] public section

/-! # Einstein curvature and the null-graph moment identity -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.RosenPlaneWave

open Matrix Set Filter AnalysisFormalization.RicciSymbol AnalysisFormalization.RosenScreen
open AnalysisFormalization.Geometry.ConnectionDifference AnalysisFormalization.Geometry.BackgroundConnection
open AnalysisFormalization.Geometry.CurvatureDifference
open scoped BigOperators ContDiff Topology Matrix

def screenShear (γ : ℝ → Screen) (u : ℝ) : Screen :=
  screenS (γ u) (screenDerivative γ u)

theorem opticalMatrix_eq_screenL (γ : ℝ → Screen) (u : ℝ) :
    opticalMatrix γ u = screenL (γ u) (screenDerivative γ u) := by
  rw [screenL_eq_half_mul]
  ext i j
  simp [opticalMatrix, optical, Matrix.smul_apply, smul_eq_mul]
  ring

theorem opticalMatrix_trace_eq_shear (γ : ℝ → Screen) (u : ℝ) (hγ : (γ u).PosDef) :
    Matrix.trace (opticalMatrix γ u) = Matrix.trace (screenShear γ u) := by
  rw [opticalMatrix_eq_screenL, screenShear]
  exact trace_screenL_eq_trace_screenS _ _ hγ

theorem opticalMatrix_trace_sq (γ : ℝ → Screen) (U : Set ℝ) (hU : IsOpen U)
    (hγ : ∀ u ∈ U, (γ u).PosDef) (u : ℝ) (hu : u ∈ U) :
    Matrix.trace (opticalMatrix γ u * opticalMatrix γ u) =
      ∑ i, ∑ j, (screenShear γ u i j)^2 := by
  rw [opticalMatrix_eq_screenL, screenShear]
  have symmetric : (screenDerivative γ u).IsSymm := screenDeriv2_isSymm γ U hU hγ u hu
  simpa only [pow_two] using trace_screenL_sq_eq_sum_screenS_sq _ _ (hγ u hu) symmetric

def screenDefectDensity (γ : ℝ → Screen) (u : ℝ) : ℝ :=
  -deriv (fun t => Matrix.trace (screenShear γ t)) u - ∑ i, ∑ j, (screenShear γ u i j)^2

private theorem screen_symmetric_of_posDef {A : Screen} (hA : A.PosDef) : A.IsSymm := by
  change Aᵀ = A
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq

theorem coordinateRicci_screen_eq_density (γ : ℝ → Screen) (U : Set ℝ) (hU : IsOpen U)
    (hγ : ∀ i j, ContDiffOn ℝ 2 (fun t => γ t i j) U)
    (hpos : ∀ u ∈ U, (γ u).PosDef) (x : CoordinateSpace) (hx : x 0 ∈ U) (b c : Index) :
    coordinateRicci (computedConnection (screenBilinear γ)) x b c =
      if b = 0 ∧ c = 0 then screenDefectDensity γ (x 0) else 0 := by
  have trace_germ : (fun t => Matrix.trace (opticalMatrix γ t)) =ᶠ[𝓝 (x 0)]
      (fun t => Matrix.trace (screenShear γ t)) := by
    filter_upwards [hU.mem_nhds hx] with u hu
    exact opticalMatrix_trace_eq_shear γ u (hpos u hu)
  rw [screenBilinear_coordinateRicci γ U hU hγ (fun u hu => (hpos u hu).det_pos.ne')
    (fun u hu => screen_symmetric_of_posDef (hpos u hu)) x hx b c, trace_germ.deriv_eq,
    opticalMatrix_trace_sq γ U hU hpos (x 0) hx, screenDefectDensity, neg_add_rev]
  congr 1
  ring

theorem screenVacuum_shearLaw (γ : ℝ → Screen) (U : Set ℝ) (hU : IsOpen U)
    (hγ : ∀ i j, ContDiffOn ℝ 2 (fun t => γ t i j) U) (hpos : ∀ u ∈ U, (γ u).PosDef)
    (hVac : ∀ x : CoordinateSpace, x 0 ∈ U →
      ∀ b c : Index, coordinateRicci (computedConnection (screenBilinear γ)) x b c = 0)
    (u : ℝ) (hu : u ∈ U) :
    -deriv (fun t => Matrix.trace (screenShear γ t)) u = ∑ i, ∑ j, (screenShear γ u i j)^2 := by
  let x : CoordinateSpace := EuclideanSpace.single 0 u
  have axis_value : x 0 = u := by simp [x]
  have inside : x 0 ∈ U := axis_value.symm ▸ hu
  have vacuum := hVac x inside 0 0
  rw [coordinateRicci_screen_eq_density γ U hU hγ hpos x inside, axis_value] at vacuum
  have density_zero : screenDefectDensity γ u = 0 := by simpa using vacuum
  exact sub_eq_zero.mp density_zero

open AnalysisFormalization.RosenMultiscale AnalysisFormalization.RosenMultiscale.Transport

def screenRicci (γ : ℝ → Screen) (x : Coordinate) : Matrix (Fin 4) (Fin 4) ℝ :=
  coordinateRicci (computedConnection (screenBilinear γ)) (WithLp.toLp 2 x)

def screenScalarCurvature (γ : ℝ → Screen) (x : Coordinate) : ℝ :=
  ∑ i, ∑ j, inverseMetric (screenField γ x) i j * screenRicci γ x i j

def screenEinstein (γ : ℝ → Screen) (x : Coordinate) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => screenRicci γ x i j - (screenScalarCurvature γ x / 2) * screenField γ x i j

theorem screenRicci_entries (γ : ℝ → Screen) (U : Set ℝ) (hU : IsOpen U)
    (hγ : ∀ i j, ContDiffOn ℝ 2 (fun t => γ t i j) U)
    (hpos : ∀ u ∈ U, (γ u).PosDef) (x : Coordinate) (hx : x 0 ∈ U) (i j : Index) :
    screenRicci γ x i j = if i = 0 ∧ j = 0 then screenDefectDensity γ (x 0) else 0 :=
  coordinateRicci_screen_eq_density γ U hU hγ hpos (WithLp.toLp 2 x) hx i j

theorem screenScalarCurvature_zero (γ : ℝ → Screen) (U : Set ℝ) (hU : IsOpen U)
    (hγ : ∀ i j, ContDiffOn ℝ 2 (fun t => γ t i j) U)
    (hpos : ∀ u ∈ U, (γ u).PosDef) (x : Coordinate) (hx : x 0 ∈ U) :
    screenScalarCurvature γ x = 0 := by
  have inverse_uu : inverseMetric (screenField γ x) 0 0 = 0 := by
    have inverse : inverseMetric (screenField γ x) = screenMetric (γ (x 0))⁻¹ :=
      screenMetric_inverse _ (isUnit_iff_ne_zero.mpr (hpos _ hx).det_pos.ne')
    rw [inverse]
    rfl
  unfold screenScalarCurvature
  simp only [screenRicci_entries γ U hU hγ hpos x hx, Fin.sum_univ_succ]
  simp [inverse_uu]

theorem screenEinstein_entries (γ : ℝ → Screen) (U : Set ℝ) (hU : IsOpen U)
    (hγ : ∀ i j, ContDiffOn ℝ 2 (fun t => γ t i j) U)
    (hpos : ∀ u ∈ U, (γ u).PosDef) (x : Coordinate) (hx : x 0 ∈ U) (i j : Index) :
    screenEinstein γ x i j = if i = 0 ∧ j = 0 then screenDefectDensity γ (x 0) else 0 := by
  simp [screenEinstein, screenScalarCurvature_zero γ U hU hγ hpos x hx,
    screenRicci_entries γ U hU hγ hpos x hx]

theorem screenDefectDensity_contDiffOn (γ : ℝ → Screen) (U : Set ℝ) (hU : IsOpen U)
    (hγ : ∀ i j, ContDiffOn ℝ ∞ (fun t => γ t i j) U) (hpos : ∀ u ∈ U, (γ u).PosDef) :
    ContDiffOn ℝ ∞ (screenDefectDensity γ) U := by
  have shear (i j : Fin 2) : ContDiffOn ℝ ∞ (fun u => screenShear γ u i j) U :=
    screenS_deriv_entry_contDiffOn γ U hU hγ hpos i j
  have trace : ContDiffOn ℝ ∞ (fun u => Matrix.trace (screenShear γ u)) U :=
    ContDiffOn.sum fun i _ => shear i i
  exact ((trace.deriv_of_isOpen hU (by simp)).neg).sub
    (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (shear i j).pow 2)

def screenKineticWeight (γ : ℝ → Screen) (u : ℝ) : ℝ :=
  screenDefectDensity γ u * Real.sqrt (γ u).det

theorem screenKineticWeight_continuousOn (γ : ℝ → Screen) (U : Set ℝ) (hU : IsOpen U)
    (hγ : ∀ i j, ContDiffOn ℝ ∞ (fun t => γ t i j) U) (hpos : ∀ u ∈ U, (γ u).PosDef) :
    ContinuousOn (screenKineticWeight γ) U := by
  have regular : ContinuousOn γ U := continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
    (hγ i j).continuousOn
  have determinant : ContinuousOn (fun u => (γ u).det) U :=
    continuous_id.matrix_det.comp_continuousOn regular
  exact (screenDefectDensity_contDiffOn γ U hU hγ hpos).continuousOn.mul determinant.sqrt

theorem screenKineticWeight_eq_geometric_density (γ : ℝ → Screen) (x : Coordinate)
    (hpos : (γ (x 0)).PosDef) :
    screenKineticWeight γ (x 0) =
      screenDefectDensity γ (x 0) * Real.sqrt |(screenField γ x).det| := by
  rw [screenKineticWeight, screenField, screenMetric_volumeDensity _ hpos.det_pos]

open MeasureTheory AnalysisFormalization.RosenGeneral.Transport

private theorem integrable_weighted_base_test (U : Set ℝ) (hU : IsOpen U)
    (w : ℝ → ℝ) (hw : ContinuousOn w U) (a : Coordinate → ℝ) (ha : Continuous a)
    (hc : HasCompactSupport a) (hsub : tsupport a ⊆ baseSlab U) :
    Integrable (fun x => w (x 0) * a x) (slabVolume U) := by
  have product_continuous : Continuous (fun x : Coordinate => w (x 0) * a x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ baseSlab U
    · have projection : ContinuousAt (fun y : Coordinate => y 0) x :=
        (continuous_apply 0).continuousAt
      exact ((hw.continuousAt (hU.mem_nhds hx)).comp' (f := fun y : Coordinate => y 0)
        projection).mul ha.continuousAt
    · have zero_test : a =ᶠ[𝓝 x] (fun _ => 0) :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hsub h))
      have zero_product : (fun y : Coordinate => w (y 0) * a y) =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [zero_test] with y hy
        simp only [hy, mul_zero]
      exact (continuousAt_const : ContinuousAt (fun _ : Coordinate => (0 : ℝ)) x).congr zero_product.symm
  exact (product_continuous.integrable_of_hasCompactSupport hc.mul_left).mono_measure Measure.restrict_le_self

def screenMomentPairing (S : Coordinate → CoordinateMetric) (p : Coordinate × Coordinate) : ℝ :=
  ∑ k : Index × Index, S p.1 k.1 k.2 * p.2 k.1 * p.2 k.2

def screenEinsteinPairing (γ : ℝ → Screen) (S : Coordinate → CoordinateMetric) (x : Coordinate) : ℝ :=
  ∑ k : Index × Index, S x k.1 k.2 * screenEinstein γ x k.1 k.2 * Real.sqrt |(screenField γ x).det|

theorem screenMomentPairing_at_du (S : Coordinate → CoordinateMetric) (x : Coordinate) :
    screenMomentPairing S (x, du) = S x 0 0 := by
  simp [screenMomentPairing, Fintype.sum_prod_type, du, RosenMultiscale.Transport.coordinateBasis,
    Fin.sum_univ_succ]

theorem screenEinsteinPairing_eq_weight (γ : ℝ → Screen) (U : Set ℝ) (hU : IsOpen U)
    (hγ : ∀ i j, ContDiffOn ℝ 2 (fun t => γ t i j) U) (hpos : ∀ u ∈ U, (γ u).PosDef)
    (S : Coordinate → CoordinateMetric) (x : Coordinate) (hx : x 0 ∈ U) :
    screenEinsteinPairing γ S x = screenKineticWeight γ (x 0) * S x 0 0 := by
  rw [screenKineticWeight_eq_geometric_density γ x (hpos _ hx)]
  simp [screenEinsteinPairing, Fintype.sum_prod_type, screenEinstein_entries γ U hU hγ hpos x hx,
    Fin.sum_univ_succ]
  ring

theorem screenEinstein_ambient_moment (γ : ℝ → Screen) (U : Set ℝ) (hU : IsOpen U)
    (hγ : ∀ i j, ContDiffOn ℝ ∞ (fun t => γ t i j) U) (hpos : ∀ u ∈ U, (γ u).PosDef)
    (hn : ∀ u ∈ U, 0 ≤ screenDefectDensity γ u)
    (S : Coordinate → CoordinateMetric) (hS : Continuous fun x => S x 0 0)
    (hc : HasCompactSupport fun x => S x 0 0) (hsub : tsupport (fun x => S x 0 0) ⊆ baseSlab U) :
    let μ := phaseMeasure U (screenKineticWeight γ)
    Integrable (fun p : phaseDomain U => screenMomentPairing S p.val) μ ∧
    Integrable (screenEinsteinPairing γ S) (slabVolume U) ∧
      (∫ p : phaseDomain U, screenMomentPairing S p.val ∂μ) =
        ∫ x, screenEinsteinPairing γ S x ∂slabVolume U := by
  have continuous_weight := screenKineticWeight_continuousOn γ U hU hγ hpos
  have nonnegative_weight (u : ℝ) (hu : u ∈ U) : 0 ≤ screenKineticWeight γ u :=
    mul_nonneg (hn u hu) (Real.sqrt_nonneg _)
  have formula := phaseMeasure_pairing U hU (screenKineticWeight γ) continuous_weight nonnegative_weight
    (screenMomentPairing S)
  simp_rw [screenMomentPairing_at_du] at formula
  have integrable := integrable_weighted_base_test U hU (screenKineticWeight γ) continuous_weight _ hS hc hsub
  have agrees : (fun x => screenKineticWeight γ (x 0) * S x 0 0) =ᵐ[slabVolume U]
      screenEinsteinPairing γ S := by
    filter_upwards [slabVolume_ae_mem U hU] with x hx
    exact (screenEinsteinPairing_eq_weight γ U hU (fun i j => (hγ i j).of_le (by simp))
      hpos S x hx).symm
  exact ⟨formula.1.mpr integrable, integrable.congr agrees,
    formula.2.trans (integral_congr_ae agrees)⟩

def HasLocalSmoothBaseTests {U : Set ℝ} (f : baseSlab U → ℝ) : Prop :=
  ∀ p : baseSlab U, ∃ (V : Set Coordinate) (F : Coordinate → ℝ),
    IsOpen V ∧ p.val ∈ V ∧ ContDiffOn ℝ ∞ F V ∧
      ∀ q : baseSlab U, q.val ∈ V → F q.val = f q

def screenBaseTestExtension {U : Set ℝ} (f : baseSlab U → ℝ) (x : Coordinate) : ℝ := by
  classical
  exact if hx : x ∈ baseSlab U then f ⟨x, hx⟩ else 0

private theorem screenBaseTestExtension_properties {U : Set ℝ} (hU : IsOpen U)
    (f : baseSlab U → ℝ) (hf : HasLocalSmoothBaseTests f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (screenBaseTestExtension f) ∧
      HasCompactSupport (screenBaseTestExtension f) ∧ tsupport (screenBaseTestExtension f) ⊆ baseSlab U := by
  have compact_image : IsCompact (Subtype.val '' tsupport f : Set Coordinate) :=
    hc.isCompact.image continuous_subtype_val
  have support_image : tsupport (screenBaseTestExtension f) ⊆ Subtype.val '' tsupport f := by
    apply closure_minimal _ compact_image.isClosed
    intro x hx
    by_cases inside : x ∈ baseSlab U
    · refine ⟨⟨x, inside⟩, subset_closure ?_, rfl⟩
      simpa only [Function.mem_support, screenBaseTestExtension, dite_eq_left inside] using hx
    · exact (hx (by simp [screenBaseTestExtension, inside])).elim
  have supported : tsupport (screenBaseTestExtension f) ⊆ baseSlab U := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := support_image hx
    exact y.property
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,
    compact_image.of_isClosed_subset isClosed_closure support_image, supported⟩
  intro x
  by_cases inside : x ∈ baseSlab U
  · obtain ⟨V, F, open_V, in_V, smooth, agrees⟩ := hf ⟨x, inside⟩
    apply (smooth.contDiffAt (open_V.mem_nhds in_V)).congr_of_eventuallyEq
    filter_upwards [(baseSlab_isOpen hU).mem_nhds inside, open_V.mem_nhds in_V] with y hy hyV
    rw [screenBaseTestExtension, dite_eq_left hy]
    exact (agrees ⟨y, hy⟩ hyV).symm
  · have zero_near := notMem_tsupport_iff_eventuallyEq.mp (fun h => inside (supported h))
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Coordinate => (0 : ℝ)) x)
      |>.congr_of_eventuallyEq zero_near

def screenSlabMeasure (U : Set ℝ) : Measure (baseSlab U) := (slabVolume U).comap Subtype.val

theorem screenSlabMeasure_map (U : Set ℝ) (hU : IsOpen U) :
    (screenSlabMeasure U).map Subtype.val = slabVolume U := by
  rw [screenSlabMeasure, map_comap_subtype_coe (baseSlab_isOpen hU).measurableSet]
  exact Measure.restrict_eq_self_of_ae_mem (slabVolume_ae_mem U hU)

def screenPhaseBase {U : Set ℝ} (p : phaseDomain U) : baseSlab U := ⟨p.val.1, p.property.1⟩

theorem screenEinstein_intrinsic_moment (γ : ℝ → Screen) (U : Set ℝ) (hU : IsOpen U)
    (hγ : ∀ i j, ContDiffOn ℝ ∞ (fun t => γ t i j) U) (hpos : ∀ u ∈ U, (γ u).PosDef)
    (hn : ∀ u ∈ U, 0 ≤ screenDefectDensity γ u) (S : baseSlab U → CoordinateMetric)
    (hS : ∀ i j, HasLocalSmoothBaseTests (fun x => S x i j)) (hc : HasCompactSupport S) :
    let μ := phaseMeasure U (screenKineticWeight γ)
    let l := fun p : phaseDomain U =>
      ∑ k : Index × Index, S (screenPhaseBase p) k.1 k.2 * p.val.2 k.1 * p.val.2 k.2
    let r := fun x : baseSlab U =>
      ∑ k : Index × Index, S x k.1 k.2 * screenEinstein γ x.val k.1 k.2 * Real.sqrt |(screenField γ x.val).det|
    Integrable l μ ∧ Integrable r (screenSlabMeasure U) ∧
      (∫ p, l p ∂μ) = ∫ x, r x ∂screenSlabMeasure U := by
  let E (x : Coordinate) (i j : Index) := screenBaseTestExtension (fun y => S y i j) x
  have compact_component : HasCompactSupport (fun x => S x 0 0) :=
    hc.comp_left (g := fun A : CoordinateMetric => A 0 0) rfl
  obtain ⟨regular, compact, inside⟩ :=
    screenBaseTestExtension_properties hU (fun x => S x 0 0) (hS 0 0) compact_component
  have moment := screenEinstein_ambient_moment γ U hU hγ hpos hn E regular.continuous compact inside
  have restrict_extension (x : baseSlab U) : E x.val = S x := by
    ext i j
    simp [E, screenBaseTestExtension, x.property]
  have left_eq : (fun p : phaseDomain U => screenMomentPairing E p.val) =
      (fun p : phaseDomain U => ∑ k : Index × Index,
        S (screenPhaseBase p) k.1 k.2 * p.val.2 k.1 * p.val.2 k.2) := by
    funext p
    unfold screenMomentPairing
    rw [show E p.val.1 = S (screenPhaseBase p) from restrict_extension (screenPhaseBase p)]
  have right_eq : (fun x : baseSlab U => screenEinsteinPairing γ E x.val) =
      (fun x : baseSlab U => ∑ k : Index × Index, S x k.1 k.2 * screenEinstein γ x.val k.1 k.2 *
        Real.sqrt |(screenField γ x.val).det|) := by
    funext x
    change (∑ k : Index × Index, E x.val k.1 k.2 * screenEinstein γ x.val k.1 k.2 *
      Real.sqrt |(screenField γ x.val).det|) = _
    rw [restrict_extension x]
  have embedding := MeasurableEmbedding.subtype_coe (baseSlab_isOpen hU).measurableSet
  have right_integrable : Integrable (screenEinsteinPairing γ E)
      ((screenSlabMeasure U).map Subtype.val) := by
    rw [screenSlabMeasure_map U hU]
    exact moment.2.1
  have integrable := embedding.integrable_map_iff.mp right_integrable
  have integral_eq := embedding.integral_map (μ := screenSlabMeasure U) (screenEinsteinPairing γ E)
  rw [screenSlabMeasure_map U hU, right_eq] at integral_eq
  change Integrable (fun x : baseSlab U => screenEinsteinPairing γ E x.val) (screenSlabMeasure U)
    at integrable
  rw [right_eq] at integrable
  dsimp only at moment ⊢
  rw [left_eq] at moment
  exact ⟨moment.1, integrable, moment.2.2.trans integral_eq⟩

end AnalysisFormalization.RosenPlaneWave
