module

public import AnalysisFormalization.Counterexamples.Rosen.Example
public import AnalysisFormalization.Geometry.AuxiliaryConnection
public import AnalysisFormalization.Geometry.CovariantTensorNorm

@[expose] public section

/-! # Compact bounds for derivatives in the flat auxiliary metric -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.RosenMultiscale

open Filter Set Matrix MeasureTheory AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry.ConnectionDifference AnalysisFormalization.Geometry.BackgroundConnection
open AnalysisFormalization.Geometry.CovariantTensorNorm AnalysisFormalization.Geometry.GramCoordinateBound
open AnalysisFormalization.Geometry.AuxiliaryConnection
open scoped BigOperators ContDiff Topology Kronecker ENNReal

def rosenEuclideanAuxiliary (_ : CoordinateSpace) : LinearMap.BilinForm ℝ CoordinateSpace :=
  Matrix.toBilin coordinateBasis (1 : Matrix Index Index ℝ)

theorem rosenEuclideanAuxiliary_eq_inner (x u v : CoordinateSpace) :
    rosenEuclideanAuxiliary x u v = @inner ℝ CoordinateSpace _ u v := by
  have repr (w : CoordinateSpace) (i : Index) : coordinateBasis.repr w i = w i := rfl
  rw [rosenEuclideanAuxiliary, Matrix.toBilin_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [repr, Matrix.one_apply, dotProduct, mul_comm]

theorem rosenEuclideanAuxiliary_components :
    metricComponents rosenEuclideanAuxiliary = fun _ => (1 : Matrix Index Index ℝ) := by
  funext x a b
  have matrix_eq : LinearMap.BilinForm.toMatrix coordinateBasis (rosenEuclideanAuxiliary x) =
      (1 : Matrix Index Index ℝ) :=
    LinearMap.BilinForm.toMatrix_toBilin coordinateBasis _
  simpa only [metricComponents, AnalysisFormalization.Geometry.FiberMetric.covariant,
    LinearMap.BilinForm.toMatrix_apply] using congrArg (fun M : Matrix Index Index ℝ => M a b) matrix_eq

theorem rosenEuclideanAuxiliary_posDef (x : CoordinateSpace) :
    Matrix.PosDef (metricComponents rosenEuclideanAuxiliary x) := by
  rw [rosenEuclideanAuxiliary_components]
  exact Matrix.PosDef.one

theorem rosenEuclideanAuxiliary_connection_zero (x : CoordinateSpace) :
    computedConnection rosenEuclideanAuxiliary x = 0 := by
  have jet : coordinateJet (fun _ => (1 : Matrix Index Index ℝ)) x = 0 := by
    funext k i j
    simp [coordinateJet]
  unfold computedConnection
  rw [rosenEuclideanAuxiliary_components, jet]
  funext i j k
  simp [christoffel, koszul]

def rosenBilinearInCoordinates (pulled : Bool) (B ψ : ℝ → ℝ) :
    CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace :=
  if pulled then
    pulledScreenBilinear B (fun u => screenX (B u) (ψ u)) (fun u => screenZ (B u) (ψ u))
  else originalRosenBilinear B ψ

theorem rosenBilinearInCoordinates_components (pulled : Bool) (B ψ : ℝ → ℝ) :
    metricComponents (rosenBilinearInCoordinates pulled B ψ) =
      fun x : CoordinateSpace => rosenMetricInCoordinates pulled B ψ (WithLp.ofLp x) := by
  funext x
  cases pulled
  · exact originalRosenBilinear_components B ψ x
  · exact pulledScreen_specialize B ψ x

theorem rosenCoordinateJet_eq_deriv_update (F : (Fin 4 → ℝ) → Tensor2)
    (x : CoordinateSpace) (k i j : Index)
    (hd : DifferentiableAt ℝ (fun y : CoordinateSpace => F (WithLp.ofLp y) i j) x) :
    coordinateJet (fun y : CoordinateSpace => F (WithLp.ofLp y)) x k i j =
      deriv (fun t => F (Function.update (WithLp.ofLp x) k t) i j) (x k) := by
  let e : CoordinateSpace := EuclideanSpace.single k 1
  let line (t : ℝ) := x + (t - x k) • e
  have line_deriv : HasDerivAt line e (x k) := by
    simpa only [line, id_eq, one_smul] using
      (((hasDerivAt_id (x k)).sub_const (x k)).smul_const e).const_add x
  have center : line (x k) = x := by simp [line]
  have line_eq (t : ℝ) : WithLp.ofLp (line t) = Function.update (WithLp.ofLp x) k t := by
    funext m
    change x m + (t - x k) * (EuclideanSpace.single k (1 : ℝ)) m =
      Function.update (WithLp.ofLp x) k t m
    by_cases h : m = k
    · subst m
      simp
    · simp [h]
  have component_eq : (fun t => F (WithLp.ofLp (line t)) i j) =
      fun t => F (Function.update (WithLp.ofLp x) k t) i j := by
    funext t
    rw [line_eq t]
  have component_deriv : HasFDerivAt (fun y : CoordinateSpace => F (WithLp.ofLp y) i j)
      (fderiv ℝ (fun y : CoordinateSpace => F (WithLp.ofLp y) i j) x) (line (x k)) := by
    rw [center]
    exact hd.hasFDerivAt
  rw [← component_eq]
  exact (component_deriv.comp_hasDerivAt (x k) line_deriv).deriv.symm

theorem rosenEuclidean_norm3_eq_sqrt_sum (T : FirstJet) :
    norm3 (1 : Matrix Index Index ℝ) T = Real.sqrt (∑ i, ∑ j, ∑ k, T i j k ^ 2) := by
  have gram : gram3 (1 : Matrix Index Index ℝ) = 1 := by
    simp only [gram3, gram2, inv_one, Matrix.one_kronecker_one]
  rw [norm3_eq_gramNorm, gram]
  simp [gramNorm, gramEnergy, flatten3, dotProduct, Fintype.sum_prod_type, pow_two]

theorem rosenEuclidean_norm3_le_of_entry_bound (T : FirstJet) {C : ℝ}
    (hC : 0 ≤ C) (hT : ∀ i j k, |T i j k| ≤ C) :
    norm3 (1 : Matrix Index Index ℝ) T ≤ 8 * C := by
  have square_sum : (∑ i, ∑ j, ∑ k, T i j k ^ 2) ≤ (8 * C)^2 := by
    calc
      _ ≤ ∑ _i : Index, ∑ _j : Index, ∑ _k : Index, C^2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (T i j k)) hC).mpr (hT i j k)
      _ = _ := by
        norm_num [Index, Finset.sum_const]
        ring
  rw [rosenEuclidean_norm3_eq_sqrt_sum]
  exact (Real.sqrt_le_sqrt square_sum).trans_eq (Real.sqrt_sq (by positivity))

def rosenEuclideanDh (pulled : Bool) (B : ℕ → ℝ → ℝ) (n : ℕ) (x : CoordinateSpace) : FirstJet :=
  auxiliaryPerturbationJet rosenEuclideanAuxiliary
    (rosenBilinearInCoordinates pulled Real.cos (fun _ => 0))
    (rosenBilinearInCoordinates pulled (B n) (rosenExamplePhase n)) x

private theorem rosen_covariantJet_zero_eq (G : Tensor2) (J : FirstJet) :
    covariantJet 0 G J = J := by
  funext k i j
  simp [covariantJet]

theorem rosenEuclideanDh_eq_coordinateJet (pulled : Bool) (B : ℕ → ℝ → ℝ) (n : ℕ)
    (x : CoordinateSpace) :
    rosenEuclideanDh pulled B n x =
      coordinateJet (fun y : CoordinateSpace =>
        rosenMetricInCoordinates pulled (B n) (rosenExamplePhase n) (WithLp.ofLp y) -
          rosenMetricInCoordinates pulled Real.cos (fun _ => 0) (WithLp.ofLp y)) x := by
  unfold rosenEuclideanDh auxiliaryPerturbationJet
  simp [rosenEuclideanAuxiliary_connection_zero, rosenBilinearInCoordinates_components,
    rosen_covariantJet_zero_eq]
  rfl

private abbrev rosenForgetLp : CoordinateSpace ≃L[ℝ] (Fin 4 → ℝ) :=
  PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 4 => ℝ)

theorem rosen_limit_components_contDiff (pulled : Bool) (i j : Index) :
    ContDiff ℝ ∞ (fun x : CoordinateSpace =>
      rosenMetricInCoordinates pulled Real.cos (fun _ => 0) (WithLp.ofLp x) i j) := by
  have smooth := rosenMetricFields_smooth Real.cos (fun _ => 0) (Set.univ : Set ℝ)
    isOpen_univ Real.contDiff_cos.contDiffOn contDiffOn_const
  have coordinate_smooth : ContDiff ℝ ∞
      (fun x : Fin 4 → ℝ => rosenMetricInCoordinates pulled Real.cos (fun _ => 0) x i j) := by
    apply contDiffOn_univ.mp
    cases pulled
    · simpa [rosenMetricInCoordinates] using smooth.1 i j
    · simpa [rosenMetricInCoordinates] using smooth.2 i j
  exact coordinate_smooth.comp rosenForgetLp.contDiff

private theorem rosen_limit_jet_continuous (pulled : Bool) :
    Continuous (coordinateJet (fun x : CoordinateSpace =>
      rosenMetricInCoordinates pulled Real.cos (fun _ => 0) (WithLp.ofLp x))) := by
  refine continuousOn_univ.mp (continuousOn_coordinateJet _ _ isOpen_univ ?_)
  intro i j
  exact ((rosen_limit_components_contDiff pulled i j).of_le (by simp)).contDiffOn

private theorem rosen_sequence_components_contDiffOn {B : ℕ → ℝ → ℝ} (h : RosenMultiscaleSequence B)
    (pulled : Bool) (n : ℕ) (i j : Index) :
    ContDiffOn ℝ ∞ (fun x : CoordinateSpace =>
      rosenMetricInCoordinates pulled (B n) (rosenExamplePhase n) (WithLp.ofLp x) i j)
      {x | x 0 ∈ rosenExampleOpenInterval} :=
  (h.metricSmooth n pulled i j).comp rosenForgetLp.contDiff.contDiffOn (fun _ hx => hx)

theorem RosenMultiscaleSequence.euclidean_metric_and_Dh_norm_on_compact
    {B : ℕ → ℝ → ℝ} (h : RosenMultiscaleSequence B) (pulled : Bool)
    {K : Set CoordinateSpace} (hK : IsCompact K)
    (hspace : K ⊆ {x | x 0 ∈ rosenExampleOpenInterval}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : CoordinateSpace), x ∈ K →
      let G := rosenBilinearInCoordinates pulled (B n) (rosenExamplePhase n)
      let r := rosenEuclideanAuxiliary
      norm3 (metricComponents r x)
          (covariantJet (computedConnection r x) (metricComponents G x)
            (coordinateJet (metricComponents G) x)) ≤ C ∧
      norm3 (metricComponents r x) (rosenEuclideanDh pulled B n x) ≤ C := by
  let G (n : ℕ) (x : CoordinateSpace) : Tensor2 :=
    rosenMetricInCoordinates pulled (B n) (rosenExamplePhase n) (WithLp.ofLp x)
  let G₀ (x : CoordinateSpace) : Tensor2 :=
    rosenMetricInCoordinates pulled Real.cos (fun _ => 0) (WithLp.ofLp x)
  let imageK : Set (Fin 4 → ℝ) := WithLp.ofLp '' K
  have compact_image : IsCompact imageK := hK.image rosenForgetLp.continuous
  have image_in_slab : imageK ⊆ {x | x 0 ∈ rosenExampleOpenInterval} := by
    rintro _ ⟨x, hx, rfl⟩
    exact hspace hx
  obtain ⟨C₁, nonneg_C₁, component_bound⟩ := (h.on_compact pulled compact_image image_in_slab).2
  obtain ⟨C₀, jet_bound⟩ := hK.bddAbove_image (rosen_limit_jet_continuous pulled).norm.continuousOn
  let C := max C₀ 0
  have nonneg_C : 0 ≤ C := le_max_right _ _
  refine ⟨8 * (C₁ + C), by positivity, ?_⟩
  intro n x hx
  have open_slab : IsOpen {y : CoordinateSpace | y 0 ∈ rosenExampleOpenInterval} :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Index)).continuous
  have derivative (i j : Index) : DifferentiableAt ℝ (fun y => G n y i j) x :=
    ((rosen_sequence_components_contDiffOn h pulled n i j).contDiffAt
      (open_slab.mem_nhds (hspace hx))).differentiableAt (by simp)
  have limit_derivative (i j : Index) : DifferentiableAt ℝ (fun y => G₀ y i j) x :=
    (rosen_limit_components_contDiff pulled i j).differentiable (by simp) x
  have first_bound (k i j : Index) : |coordinateJet (G n) x k i j| ≤ C₁ := by
    obtain ⟨d, line_derivative, bound⟩ := component_bound n (WithLp.ofLp x) (mem_image_of_mem _ hx) i j k
    change HasDerivAt _ d (x k) at line_derivative
    have coordinate_derivative := rosenCoordinateJet_eq_deriv_update
      (rosenMetricInCoordinates pulled (B n) (rosenExamplePhase n)) x k i j (derivative i j)
    change |coordinateJet (fun y => rosenMetricInCoordinates pulled (B n) (rosenExamplePhase n)
      (WithLp.ofLp y)) x k i j| ≤ C₁
    rw [coordinate_derivative, line_derivative.deriv]
    exact bound
  have limit_bound (k i j : Index) : |coordinateJet G₀ x k i j| ≤ C := by
    calc
      _ = ‖coordinateJet G₀ x k i j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖coordinateJet G₀ x k i‖ := norm_le_pi_norm _ j
      _ ≤ ‖coordinateJet G₀ x k‖ := norm_le_pi_norm _ i
      _ ≤ ‖coordinateJet G₀ x‖ := norm_le_pi_norm _ k
      _ ≤ C₀ := jet_bound (mem_image_of_mem _ hx)
      _ ≤ C := le_max_left _ _
  have difference : rosenEuclideanDh pulled B n x = coordinateJet (G n) x - coordinateJet G₀ x := by
    rw [rosenEuclideanDh_eq_coordinateJet]
    exact coordinateJet_sub (G n) G₀ x derivative limit_derivative
  dsimp only
  rw [rosenEuclideanAuxiliary_components, rosenEuclideanAuxiliary_connection_zero,
    rosenBilinearInCoordinates_components]
  change norm3 1 (covariantJet 0 (G n x) (coordinateJet (G n) x)) ≤ 8 * (C₁ + C) ∧
    norm3 1 (rosenEuclideanDh pulled B n x) ≤ 8 * (C₁ + C)
  rw [rosen_covariantJet_zero_eq]
  refine ⟨rosenEuclidean_norm3_le_of_entry_bound _ (by positivity) (fun k i j =>
    (first_bound k i j).trans (le_add_of_nonneg_right nonneg_C)), ?_⟩
  apply rosenEuclidean_norm3_le_of_entry_bound _ (by positivity)
  intro k i j
  rw [difference]
  exact (abs_sub _ _).trans (add_le_add (first_bound k i j) (limit_bound k i j))

theorem RosenMultiscaleSequence.euclideanDh_norm_on_compact {B : ℕ → ℝ → ℝ}
    (h : RosenMultiscaleSequence B) (pulled : Bool) {K : Set CoordinateSpace}
    (hK : IsCompact K) (hspace : K ⊆ {x | x 0 ∈ rosenExampleOpenInterval}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : CoordinateSpace), x ∈ K →
      norm3 (metricComponents rosenEuclideanAuxiliary x) (rosenEuclideanDh pulled B n x) ≤ C := by
  obtain ⟨C, nonneg, bounds⟩ := h.euclidean_metric_and_Dh_norm_on_compact pulled hK hspace
  exact ⟨C, nonneg, fun n x hx => (bounds n x hx).2⟩

theorem RosenMultiscaleSequence.euclideanDh_eLpNorm_on_compact {B : ℕ → ℝ → ℝ}
    (h : RosenMultiscaleSequence B) (pulled : Bool) {K : Set CoordinateSpace}
    (hK : IsCompact K) (hspace : K ⊆ {x | x 0 ∈ rosenExampleOpenInterval})
    (μ : Measure CoordinateSpace) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      eLpNorm (fun x =>
        norm3 (metricComponents rosenEuclideanAuxiliary x) (rosenEuclideanDh pulled B n x))
        ⊤ (μ.restrict K) ≤ ENNReal.ofReal C := by
  obtain ⟨C, nonneg, pointwise⟩ := h.euclideanDh_norm_on_compact pulled hK hspace
  refine ⟨C, nonneg, fun n => ?_⟩
  let U : Set CoordinateSpace := {x | x 0 ∈ rosenExampleOpenInterval}
  let diff (x : CoordinateSpace) :=
    rosenMetricInCoordinates pulled (B n) (rosenExamplePhase n) (WithLp.ofLp x) -
      rosenMetricInCoordinates pulled Real.cos (fun _ => 0) (WithLp.ofLp x)
  have open_U : IsOpen U := isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Index)).continuous
  have jet : ContinuousOn (coordinateJet diff) U := by
    apply continuousOn_coordinateJet diff U open_U
    intro i j
    change ContDiffOn ℝ 1 (fun x : CoordinateSpace =>
      rosenMetricInCoordinates pulled (B n) (rosenExamplePhase n) (WithLp.ofLp x) i j -
        rosenMetricInCoordinates pulled Real.cos (fun _ => 0) (WithLp.ofLp x) i j) U
    exact ((rosen_sequence_components_contDiffOn h pulled n i j).sub
      (rosen_limit_components_contDiff pulled i j).contDiffOn).of_le (by simp)
  have component (k i j : Index) :
      ContinuousOn (fun x => coordinateJet diff x k i j) U :=
    continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_pi.mp jet k) i) j
  have continuous_norm : ContinuousOn (fun x =>
      norm3 (metricComponents rosenEuclideanAuxiliary x) (rosenEuclideanDh pulled B n x)) U := by
    simp_rw [rosenEuclideanAuxiliary_components, rosenEuclideanDh_eq_coordinateJet,
      rosenEuclidean_norm3_eq_sqrt_sum]
    exact Real.continuous_sqrt.comp_continuousOn
      (continuousOn_finsetSum Finset.univ fun k _ =>
        continuousOn_finsetSum Finset.univ fun i _ =>
          continuousOn_finsetSum Finset.univ fun j _ => (component k i j).pow 2)
  have measured := (continuous_norm.mono hspace).aestronglyMeasurable (μ := μ) hK.isClosed.measurableSet
  rw [eLpNorm_exponent_top measured]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
  have norm_nonnegative : 0 ≤ norm3 (metricComponents rosenEuclideanAuxiliary x)
      (rosenEuclideanDh pulled B n x) := Real.sqrt_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg norm_nonnegative]
  exact pointwise n x hx

end AnalysisFormalization.RosenMultiscale
