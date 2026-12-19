module

public import AnalysisFormalization.Rosen.Geometry
public import AnalysisFormalization.Geometry.AuxiliaryPhysicalBound
public import AnalysisFormalization.Analysis.PositiveDensity
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

/-! # Local bounds for the screen metric of a plane wave -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.RosenPlaneWave.AdmissibleLocal

open Set Filter MeasureTheory AnalysisFormalization.RicciSymbol
open AnalysisFormalization.RosenPlaneWave
open AnalysisFormalization.Geometry.ConnectionDifference AnalysisFormalization.Geometry.BackgroundConnection
open AnalysisFormalization.Geometry.AuxiliaryConnection AnalysisFormalization.Geometry.AuxiliaryPhysicalBound
open AnalysisFormalization.Geometry.CovariantTensorNorm
open scoped Topology ContDiff ENNReal BigOperators Matrix.Norms.Elementwise

def screenSlab (I : Set ℝ) : Set CoordinateSpace := {x | x 0 ∈ I}

theorem screenSlab_isOpen {I : Set ℝ} (hI : IsOpen I) : IsOpen (screenSlab I) :=
  hI.preimage (EuclideanSpace.proj (0 : Index)).continuous

def screenAxis (u : ℝ) : CoordinateSpace := EuclideanSpace.single 0 u

theorem screenAxis_zero (u : ℝ) : screenAxis u 0 = u := by
  simp [screenAxis]

theorem screenAxis_continuous : Continuous screenAxis := by
  have axis_eq : screenAxis = fun u : ℝ => u • (EuclideanSpace.single 0 1 : CoordinateSpace) := by
    funext u
    ext k
    by_cases hk : k = 0 <;> simp [screenAxis, hk, PiLp.smul_apply, smul_eq_mul]
  rw [axis_eq]
  exact continuous_id.smul continuous_const

def screenIndex (i : Fin 2) : Index := ⟨i.val + 2, by omega⟩

theorem screenMetric_screenEntry (M : Screen) (i j : Fin 2) :
    screenMetric M (screenIndex i) (screenIndex j) = M i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem screenJet_u_screenEntry (M : Screen) (i j : Fin 2) :
    screenJet M 0 (screenIndex i) (screenIndex j) = M i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem screen_sub_norm_le (A B : Screen) :
    ‖A - B‖ ≤ ‖screenMetric A - screenMetric B‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg _)).2
  intro i j
  have component :
      (screenMetric A - screenMetric B) (screenIndex i) (screenIndex j) = (A - B) i j := by
    change screenMetric A (screenIndex i) (screenIndex j) -
      screenMetric B (screenIndex i) (screenIndex j) = A i j - B i j
    rw [screenMetric_screenEntry, screenMetric_screenEntry]
  rw [← component]
  exact (norm_le_pi_norm _ (screenIndex j)).trans (norm_le_pi_norm _ (screenIndex i))

theorem screenBilinear_components_contDiffOn (I : Set ℝ) (γ : ℝ → Screen)
    (hγ : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun u => γ u i j) I) (a b : Index) :
    ContDiffOn ℝ ∞ (fun x => metricComponents (screenBilinear γ) x a b) (screenSlab I) := by
  let projection : CoordinateSpace →L[ℝ] ℝ := EuclideanSpace.proj 0
  have regular (i j : Fin 2) :
      ContDiffOn ℝ ∞ (fun x : CoordinateSpace => γ (x 0) i j) (screenSlab I) :=
    (hγ i j).comp projection.contDiff.contDiffOn (fun _ hx => hx)
  rw [screenBilinear_components]
  fin_cases a <;> fin_cases b <;> simp [screenMetric]
  all_goals first | exact contDiffOn_const | apply regular

theorem screenDerivative_continuousOn (I : Set ℝ) (hI : IsOpen I) (γ : ℝ → Screen)
    (hγ : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun u => γ u i j) I) :
    ContinuousOn (screenDerivative γ) I := by
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  exact (hγ i j).continuousOn_deriv_of_isOpen hI (by simp)

theorem screenDerivative_entry_abs_le (γ : ℝ → Screen) (u : ℝ) (i j : Fin 2) :
    |deriv (fun t => γ t i j) u| ≤ ‖screenDerivative γ u‖ := by
  simpa only [screenDerivative, Real.norm_eq_abs] using
    (Matrix.norm_apply_le_norm (screenDerivative γ u) (i := i) (j := j))

theorem screenBilinear_rawJet_sub_screenEntry (I : Set ℝ) (hI : IsOpen I)
    (γ₁ γ₀ : ℝ → Screen)
    (hγ₁ : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun u => γ₁ u i j) I)
    (hγ₀ : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun u => γ₀ u i j) I)
    (x : CoordinateSpace) (hx : x ∈ screenSlab I) (i j : Fin 2) :
    coordinateJet (fun y => metricComponents (screenBilinear γ₁) y -
      metricComponents (screenBilinear γ₀) y) x 0 (screenIndex i) (screenIndex j) =
      screenDerivative γ₁ (x 0) i j - screenDerivative γ₀ (x 0) i j := by
  have on_slab {δ : ℝ → Screen}
      (hδ : ∀ a b, ContDiffOn ℝ ∞ (fun t => δ t a b) I) (a b : Index) :
      DifferentiableAt ℝ (fun y => metricComponents (screenBilinear δ) y a b) x :=
    ((screenBilinear_components_contDiffOn I δ hδ a b).contDiffAt
      ((screenSlab_isOpen hI).mem_nhds hx)).differentiableAt (by simp)
  have on_axis {δ : ℝ → Screen}
      (hδ : ∀ a b, ContDiffOn ℝ ∞ (fun t => δ t a b) I) (a b : Fin 2) :
      DifferentiableAt ℝ (fun t => δ t a b) (x 0) :=
    ((hδ a b).contDiffAt (hI.mem_nhds hx)).differentiableAt (by simp)
  rw [coordinateJet_sub _ _ x (on_slab hγ₁) (on_slab hγ₀),
    screenBilinear_coordinateJet γ₁ x (on_axis hγ₁),
    screenBilinear_coordinateJet γ₀ x (on_axis hγ₀)]
  simp only [Pi.sub_apply, screenJet_u_screenEntry]

private theorem screenDerivative_bound_all {I K : Set ℝ} (hI : IsOpen I)
    (hK : IsCompact K) (hKI : K ⊆ I) (γn : ℕ → ℝ → Screen)
    (hγn : ∀ n (i j : Fin 2), ContDiffOn ℝ ∞ (fun u => γn n u i j) I)
    {C : ℝ} (hC : 0 ≤ C)
    (htail : ∀ᶠ n in atTop, ∀ u ∈ K, ‖screenDerivative (γn n) u‖ ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n u, u ∈ K → ‖screenDerivative (γn n) u‖ ≤ B := by
  obtain ⟨N, tail⟩ := eventually_atTop.1 htail
  have early (k : Fin N) : ∃ A : ℝ, 0 ≤ A ∧ ∀ u ∈ K, ‖screenDerivative (γn k) u‖ ≤ A := by
    obtain ⟨A, bound⟩ := hK.bddAbove_image
      ((screenDerivative_continuousOn I hI (γn k) (hγn k)).norm.mono hKI)
    exact ⟨max A 0, le_max_right _ _, fun u hu =>
      (bound (mem_image_of_mem _ hu)).trans (le_max_left _ _)⟩
  choose A nonnegative bound using early
  have sum_nonnegative : 0 ≤ ∑ k : Fin N, A k := Finset.sum_nonneg fun k _ => nonnegative k
  refine ⟨C + ∑ k : Fin N, A k, add_nonneg hC sum_nonnegative, fun n u hu => ?_⟩
  by_cases hn : N ≤ n
  · exact (tail n hn u hu).trans (le_add_of_nonneg_right sum_nonnegative)
  · let k : Fin N := ⟨n, Nat.lt_of_not_ge hn⟩
    have term_le_sum := Finset.single_le_sum (fun j _ => nonnegative j) (Finset.mem_univ k)
    exact (bound k u hu).trans (term_le_sum.trans (le_add_of_nonneg_left hC))

theorem screen_local_controls_of_chart_auxiliary_admissible
    (I : Set ℝ) (hI : IsOpen I) (γ : ℝ → Screen) (γn : ℕ → ℝ → Screen)
    (hγ : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun u => γ u i j) I)
    (hγn : ∀ n (i j : Fin 2), ContDiffOn ℝ ∞ (fun u => γn n u i j) I)
    (r : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hrc : ∀ a b, ContDiffOn ℝ 1 (fun x => metricComponents r x a b) (screenSlab I))
    (hrp : ∀ x ∈ screenSlab I, Matrix.PosDef (metricComponents r x))
    (μ : Measure CoordinateSpace)
    (hpos : ∀ V : Set CoordinateSpace, IsOpen V → V ⊆ screenSlab I → V.Nonempty → μ V ≠ 0)
    (hconv : ∀ L : Set CoordinateSpace, IsCompact L → L ⊆ screenSlab I →
      TendstoUniformlyOn (fun n => metricComponents (screenBilinear (γn n)))
        (metricComponents (screenBilinear γ)) atTop L)
    (hb : ∀ L : Set CoordinateSpace, IsCompact L → L ⊆ screenSlab I →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ n,
        eLpNorm (fun x => norm3 (metricComponents r x)
          (auxiliaryPerturbationJet r (screenBilinear γ) (screenBilinear (γn n)) x))
          ⊤ (μ.restrict L) ≤ ENNReal.ofReal D)
    (K : Set ℝ) (hK : IsCompact K) (hKI : K ⊆ I) :
    TendstoUniformlyOn γn γ atTop K ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n u, u ∈ K → ‖screenDerivative (γn n) u‖ ≤ C := by
  let U := screenSlab I
  let L := screenAxis '' K
  have open_U : IsOpen U := screenSlab_isOpen hI
  have compact_L : IsCompact L := hK.image screenAxis_continuous
  have inside : L ⊆ U := by
    rintro _ ⟨u, hu, rfl⟩
    change screenAxis u 0 ∈ I
    simpa only [screenAxis_zero] using hKI hu
  obtain ⟨S, compact_S, neighborhood, inside_S⟩ := exists_compact_between compact_L open_U inside
  obtain ⟨D, nonneg_D, bound_S⟩ := hb S compact_S inside_S
  have regular {δ : ℝ → Screen}
      (hδ : ∀ i j, ContDiffOn ℝ ∞ (fun t => δ t i j) I) (a b : Index) :
      ContDiffOn ℝ 1 (fun x => metricComponents (screenBilinear δ) x a b) U :=
    (screenBilinear_components_contDiffOn I δ hδ a b).of_le (by simp)
  obtain ⟨D₀, nonneg_D₀, covariant⟩ := exists_auxiliary_coordinate_bound_of_physical_LInfinity
    μ U L S open_U compact_S neighborhood inside_S hpos r (screenBilinear γ)
    (fun n => screenBilinear (γn n)) hrc (fun x hx => hrp x (inside_S hx))
    (regular hγ) (fun n => regular (hγn n)) nonneg_D
    (fun n => eLpNormEssSup_le_eLpNorm_top.trans (bound_S n))
  have uniform := hconv L compact_L inside
  obtain ⟨D₁, nonneg_D₁, raw⟩ := exists_eventual_rawJet_bound_of_auxiliary_bound
    U L open_U inside compact_L r (screenBilinear γ) (fun n => screenBilinear (γn n)) hrc
    (fun x hx => nondegenerate_of_posDef_components r x (hrp x (inside hx)))
    (fun x hx => symmetric_of_posDef_components r x (hrp x (inside hx)))
    nonneg_D₀ (Eventually.of_forall covariant) uniform
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp uniform ε hε] with n hn
    intro u hu
    have distance := hn (screenAxis u) (mem_image_of_mem screenAxis hu)
    rw [dist_comm, dist_eq_norm] at distance ⊢
    exact (screen_sub_norm_le _ _).trans_lt (by
      simpa only [screenBilinear_components, screenAxis_zero] using distance)
  · obtain ⟨M, bound_M⟩ := hK.bddAbove_image
      ((screenDerivative_continuousOn I hI γ hγ).norm.mono hKI)
    let M₀ := max M 0
    have nonneg_M₀ : 0 ≤ M₀ := le_max_right _ _
    apply screenDerivative_bound_all hI hK hKI γn hγn (add_nonneg nonneg_D₁ nonneg_M₀)
    filter_upwards [raw] with n hn
    intro u hu
    let x := screenAxis u
    have on_axis : x ∈ L := mem_image_of_mem screenAxis hu
    let J := coordinateJet (fun y =>
      metricComponents (screenBilinear (γn n)) y - metricComponents (screenBilinear γ) y) x
    have difference : ‖screenDerivative (γn n) u - screenDerivative γ u‖ ≤ D₁ := by
      apply (Matrix.norm_le_iff nonneg_D₁).2
      intro i j
      have component : J 0 (screenIndex i) (screenIndex j) =
          (screenDerivative (γn n) u - screenDerivative γ u) i j := by
        simpa only [J, x, screenAxis_zero, Matrix.sub_apply] using
          screenBilinear_rawJet_sub_screenEntry I hI (γn n) γ (hγn n) hγ x (inside on_axis) i j
      rw [← component]
      exact ((norm_le_pi_norm (J 0 (screenIndex i)) (screenIndex j)).trans
        ((norm_le_pi_norm (J 0) (screenIndex i)).trans (norm_le_pi_norm J 0))).trans (hn x on_axis)
    calc
      ‖screenDerivative (γn n) u‖ =
          ‖(screenDerivative (γn n) u - screenDerivative γ u) + screenDerivative γ u‖ := by
            rw [sub_add_cancel]
      _ ≤ ‖screenDerivative (γn n) u - screenDerivative γ u‖ + ‖screenDerivative γ u‖ :=
        norm_add_le _ _
      _ ≤ D₁ + M₀ := add_le_add difference
        ((bound_M (mem_image_of_mem _ hu)).trans (le_max_left _ _))

def screenLimitDensity (γ : ℝ → Screen) (x : CoordinateSpace) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt |Matrix.det (metricComponents (screenBilinear γ) x)|)

def screenLimitMeasure (γ : ℝ → Screen) : Measure CoordinateSpace :=
  volume.withDensity (screenLimitDensity γ)

theorem screenLimitDensity_eq (γ : ℝ → Screen) (x : CoordinateSpace) (hp : Matrix.PosDef (γ (x 0))) :
    screenLimitDensity γ x = ENNReal.ofReal (Real.sqrt (γ (x 0)).det) := by
  rw [screenLimitDensity, screenBilinear_components, screenMetric_volumeDensity _ hp.det_pos]

theorem screenLimitDensity_continuousOn (I : Set ℝ) (γ : ℝ → Screen)
    (hγ : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun u => γ u i j) I) :
    ContinuousOn (screenLimitDensity γ) (screenSlab I) := by
  have metric_continuous : ContinuousOn (metricComponents (screenBilinear γ)) (screenSlab I) :=
    continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b =>
      (screenBilinear_components_contDiffOn I γ hγ a b).continuousOn
  have determinant :
      ContinuousOn (fun x => Matrix.det (metricComponents (screenBilinear γ) x)) (screenSlab I) :=
    continuous_id.matrix_det.comp_continuousOn metric_continuous
  exact ENNReal.continuous_ofReal.comp_continuousOn determinant.abs.sqrt

theorem screenLimitMeasure_open_pos (I : Set ℝ) (hI : IsOpen I) (γ : ℝ → Screen)
    (hγ : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun u => γ u i j) I)
    (hγp : ∀ u ∈ I, Matrix.PosDef (γ u)) :
    ∀ V : Set CoordinateSpace, IsOpen V → V ⊆ screenSlab I → V.Nonempty →
      screenLimitMeasure γ V ≠ 0 := by
  have measurable_slab := (screenSlab_isOpen hI).measurableSet
  have density_measurable : AEMeasurable (screenLimitDensity γ) (volume.restrict (screenSlab I)) :=
    (screenLimitDensity_continuousOn I γ hγ).aemeasurable measurable_slab
  have density_positive : ∀ x ∈ screenSlab I, 0 < screenLimitDensity γ x := by
    intro x hx
    rw [screenLimitDensity_eq γ x (hγp (x 0) hx)]
    exact ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (hγp (x 0) hx).det_pos)
  intro V hV inside nonempty
  exact (AnalysisFormalization.Analysis.PositiveDensity.withDensity_open_pos_of_forall
    measurable_slab density_measurable density_positive hV nonempty inside).ne'

theorem screen_coordinate_uniform_of_physical_C0loc
    (I : Set ℝ) (γ : ℝ → Screen) (γn : ℕ → ℝ → Screen)
    (r : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hrc : ∀ a b, ContDiffOn ℝ 1 (fun x => metricComponents r x a b) (screenSlab I))
    (hrp : ∀ x ∈ screenSlab I, Matrix.PosDef (metricComponents r x))
    (hconv : ∀ L : Set CoordinateSpace, IsCompact L → L ⊆ screenSlab I →
      TendstoUniformlyOn (fun n x => norm2 (metricComponents r x)
        (metricComponents (screenBilinear (γn n)) x - metricComponents (screenBilinear γ) x))
        (fun _ => 0) atTop L)
    (L : Set CoordinateSpace) (hL : IsCompact L) (hLI : L ⊆ screenSlab I) :
    TendstoUniformlyOn (fun n => metricComponents (screenBilinear (γn n)))
      (metricComponents (screenBilinear γ)) atTop L := by
  obtain ⟨C, positive, comparison⟩ := exists_uniform_norm2_control (metricComponents r) L hL
    (fun i => (hrc i i).continuousOn.mono hLI) (fun x hx => hrp x (hLI hx))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hconv L hL hLI) (ε / C) (div_pos hε positive)]
    with n hn
  intro x hx
  let T := metricComponents (screenBilinear (γn n)) x - metricComponents (screenBilinear γ) x
  have nonnegative : 0 ≤ norm2 (metricComponents r x) T := Real.sqrt_nonneg _
  have small : norm2 (metricComponents r x) T < ε / C := by
    simpa only [T, dist_zero_left, Real.norm_eq_abs, abs_of_nonneg nonnegative] using hn x hx
  rw [dist_comm, dist_eq_norm]
  change ‖T‖ < ε
  calc
    ‖T‖ ≤ C * norm2 (metricComponents r x) T := comparison x hx T
    _ = norm2 (metricComponents r x) T * C := mul_comm _ _
    _ < ε := (lt_div_iff₀ positive).1 small

theorem screen_local_controls_of_physical_admissible
    (I : Set ℝ) (hI : IsOpen I) (γ : ℝ → Screen) (γn : ℕ → ℝ → Screen)
    (hγ : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun u => γ u i j) I)
    (hγn : ∀ n (i j : Fin 2), ContDiffOn ℝ ∞ (fun u => γn n u i j) I)
    (hγp : ∀ u ∈ I, Matrix.PosDef (γ u))
    (r : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hrc : ∀ a b, ContDiffOn ℝ 1 (fun x => metricComponents r x a b) (screenSlab I))
    (hrp : ∀ x ∈ screenSlab I, Matrix.PosDef (metricComponents r x))
    (hconv : ∀ L : Set CoordinateSpace, IsCompact L → L ⊆ screenSlab I →
      TendstoUniformlyOn (fun n x => norm2 (metricComponents r x)
        (metricComponents (screenBilinear (γn n)) x - metricComponents (screenBilinear γ) x))
        (fun _ => 0) atTop L)
    (hb : ∀ L : Set CoordinateSpace, IsCompact L → L ⊆ screenSlab I →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ n,
        eLpNorm (fun x => norm3 (metricComponents r x)
          (auxiliaryPerturbationJet r (screenBilinear γ) (screenBilinear (γn n)) x))
          ⊤ ((screenLimitMeasure γ).restrict L) ≤ ENNReal.ofReal D)
    (K : Set ℝ) (hK : IsCompact K) (hKI : K ⊆ I) :
    TendstoUniformlyOn γn γ atTop K ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n u, u ∈ K → ‖screenDerivative (γn n) u‖ ≤ C :=
  screen_local_controls_of_chart_auxiliary_admissible I hI γ γn hγ hγn r hrc hrp
    (screenLimitMeasure γ) (screenLimitMeasure_open_pos I hI γ hγ hγp)
    (screen_coordinate_uniform_of_physical_C0loc I γ γn r hrc hrp hconv) hb K hK hKI

end AnalysisFormalization.RosenPlaneWave.AdmissibleLocal
