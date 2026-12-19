module

public import AnalysisFormalization.Rosen.Geometry
public import AnalysisFormalization.Rosen.Screen

@[expose] public section

/-! # Lorentz signature and a smooth timelike direction -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.RosenPlaneWave

open Matrix Set AnalysisFormalization.RicciSymbol AnalysisFormalization.Geometry.ConnectionDifference
open AnalysisFormalization.RosenMultiscale AnalysisFormalization.RosenScreen
open scoped Matrix BigOperators ContDiff Topology

theorem screenInverseSqrt_congr_identity (γ : Screen) (hγ : γ.PosDef) :
    (screenInverseSqrt γ).transpose * γ * screenInverseSqrt γ = 1 := by
  let R := screenInverseSqrt γ
  have square : R * R = γ⁻¹ := screenInverseSqrt_mul_self γ hγ
  have symmetric : R.transpose = R := (screenInverseSqrt_isSymm γ hγ).eq
  have left_inverse : γ * R * R = 1 := by
    rw [mul_assoc, square, Matrix.mul_nonsing_inv γ (isUnit_iff_ne_zero.mpr hγ.det_pos.ne')]
  have inverse : γ * R = R⁻¹ := (Matrix.inv_eq_left_inv left_inverse).symm
  change R.transpose * γ * R = 1
  rw [symmetric, mul_assoc, inverse, Matrix.mul_nonsing_inv R
    (isUnit_iff_ne_zero.mpr (screenInverseSqrt_posDef γ hγ).det_pos.ne')]

def screenLorentzFrame (γ : Screen) : Matrix Index Index ℝ :=
  let R := screenInverseSqrt γ
  let k := (Real.sqrt 2)⁻¹
  !![k, k, 0, 0;
     k, -k, 0, 0;
     0, 0, R 0 0, R 0 1;
     0, 0, R 1 0, R 1 1]

theorem screenLorentzFrame_congr (γ : Screen) (hγ : γ.PosDef) :
    let G : Matrix Index Index ℝ := screenMetric γ
    (screenLorentzFrame γ).transpose * G * screenLorentzFrame γ = rosenStandardLorentz := by
  dsimp only
  let R := screenInverseSqrt γ
  have screen_block (i j : Fin 2) : (R.transpose * γ * R) i j = if i = j then 1 else 0 := by
    change ((screenInverseSqrt γ).transpose * γ * screenInverseSqrt γ) i j = _
    rw [screenInverseSqrt_congr_identity γ hγ, Matrix.one_apply]
  have scalar_sq : ((Real.sqrt 2)⁻¹)^2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [screenLorentzFrame, screenMetric, rosenStandardLorentz, Matrix.mul_apply,
      Fin.sum_univ_succ]
  all_goals
    first
    | nlinarith only [scalar_sq]
    | simpa [R, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply] using screen_block 0 0
    | simpa [R, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply] using screen_block 0 1
    | simpa [R, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply] using screen_block 1 0
    | simpa [R, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply] using screen_block 1 1

theorem screenBilinear_lorentz_frame (γ : ℝ → Screen) (x : CoordinateSpace)
    (hγ : (γ (x 0)).PosDef) :
    let G : Matrix Index Index ℝ := metricComponents (screenBilinear γ) x
    ∃ E : Matrix Index Index ℝ, E.det ≠ 0 ∧ E.transpose * G * E = rosenStandardLorentz := by
  dsimp only
  let E := screenLorentzFrame (γ (x 0))
  let G : Matrix Index Index ℝ := screenMetric (γ (x 0))
  have congruence : E.transpose * G * E = rosenStandardLorentz :=
    screenLorentzFrame_congr _ hγ
  refine ⟨E, determinant_ne_zero_of_rosenLorentz_congr _ _ congruence, ?_⟩
  rw [screenBilinear_components]
  exact congruence

theorem screenMetric_isSymm (γ : Screen) (hγ : γ.IsSymm) :
    Matrix.IsSymm (screenMetric γ) := by
  change Matrix.transpose (screenMetric γ) = screenMetric γ
  have off_diagonal : γ 1 0 = γ 0 1 := hγ.apply 0 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [screenMetric, Matrix.transpose_apply, off_diagonal]

theorem screenBilinear_isSymm (γ : ℝ → Screen) (x : CoordinateSpace)
    (hγ : (γ (x 0)).PosDef) : (screenBilinear γ x).IsSymm := by
  have symmetric_screen : (γ (x 0)).IsSymm := by
    change (γ (x 0))ᵀ = γ (x 0)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hγ.isHermitian.eq
  apply (LinearMap.BilinForm.isSymm_iff_basis coordinateBasis).mpr
  intro i j
  have components (a b : Index) :
      screenBilinear γ x (coordinateBasis a) (coordinateBasis b) = screenMetric (γ (x 0)) a b := by
    change metricComponents (screenBilinear γ) x a b = _
    rw [screenBilinear_components]
  rw [components, components]
  exact (screenMetric_isSymm _ symmetric_screen).apply j i

theorem screenBilinear_nondegenerate (γ : ℝ → Screen) (x : CoordinateSpace)
    (hγ : (γ (x 0)).PosDef) : (screenBilinear γ x).Nondegenerate := by
  have matrix_eq : LinearMap.BilinForm.toMatrix coordinateBasis (screenBilinear γ x) =
      screenMetric (γ (x 0)) := LinearMap.BilinForm.toMatrix_toBilin coordinateBasis _
  apply LinearMap.BilinForm.nondegenerate_of_det_ne_zero (screenBilinear γ x) coordinateBasis
  rw [matrix_eq, screenMetric_det]
  exact neg_ne_zero.mpr hγ.det_pos.ne'

theorem screenField_eq_metricComponents (γ : ℝ → Screen) (p : Transport.Coordinate) :
    screenField γ p = metricComponents (screenBilinear γ) (WithLp.toLp 2 p) := by
  rw [screenBilinear_components]
  rfl

theorem screenBilinear_smooth_components (U : Set ℝ) (γ : ℝ → Screen)
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun u => γ u i j) U) (i j : Index) :
    ContDiffOn ℝ ∞ (fun x : CoordinateSpace => metricComponents (screenBilinear γ) x i j)
      {x | x 0 ∈ U} := by
  let projection : CoordinateSpace →L[ℝ] ℝ := EuclideanSpace.proj 0
  have screen_entry (a b : Fin 2) : ContDiffOn ℝ ∞
      (fun x : CoordinateSpace => γ (x 0) a b) {x | x 0 ∈ U} :=
    (hs a b).comp projection.contDiff.contDiffOn (fun _ hx => hx)
  rw [screenBilinear_components]
  fin_cases i <;> fin_cases j <;> simp [screenMetric]
  all_goals first | exact contDiffOn_const | apply screen_entry

def screenTimeDirection : CoordinateSpace :=
  EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

theorem screenTimeDirection_coord (i : Index) :
    screenTimeDirection i = originalRosenTimeDirection i := by
  fin_cases i <;> simp [screenTimeDirection, originalRosenTimeDirection, PiLp.add_apply]

theorem screenBilinear_timeDirection_square (γ : ℝ → Screen) (x : CoordinateSpace) :
    screenBilinear γ x screenTimeDirection screenTimeDirection = -2 := by
  let G : Matrix Index Index ℝ := screenMetric (γ (x 0))
  change Matrix.toBilin coordinateBasis G screenTimeDirection screenTimeDirection = -2
  rw [Matrix.toBilin_apply]
  have representation (i : Index) : coordinateBasis.repr screenTimeDirection i = originalRosenTimeDirection i :=
    screenTimeDirection_coord i
  norm_num [representation, G, originalRosenTimeDirection, screenMetric, Fin.sum_univ_succ]

theorem screenTimeDirection_ne_zero : screenTimeDirection ≠ 0 := by
  intro zero
  have zero_first := congrArg (fun v : CoordinateSpace => v 0) zero
  simp [screenTimeDirection, PiLp.add_apply] at zero_first

theorem screenBilinear_has_smooth_timelike_direction (γ : ℝ → Screen) :
    ∃ T : CoordinateSpace → CoordinateSpace, ContDiff ℝ ∞ T ∧
      ∀ x, T x ≠ 0 ∧ screenBilinear γ x (T x) (T x) = -2 :=
  ⟨fun _ => screenTimeDirection, contDiff_const,
    fun x => ⟨screenTimeDirection_ne_zero, screenBilinear_timeDirection_square γ x⟩⟩

theorem screenBilinear_lorentz_on (U : Set ℝ) (γ : ℝ → Screen)
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun u => γ u i j) U)
    (hp : ∀ u ∈ U, (γ u).PosDef) :
    (∀ i j, ContDiffOn ℝ ∞ (fun x : CoordinateSpace =>
      metricComponents (screenBilinear γ) x i j) {x | x 0 ∈ U}) ∧
    (∀ x : CoordinateSpace, x 0 ∈ U →
      (screenBilinear γ x).IsSymm ∧ (screenBilinear γ x).Nondegenerate ∧
      (let G : Matrix Index Index ℝ := metricComponents (screenBilinear γ) x
       ∃ E : Matrix Index Index ℝ, E.det ≠ 0 ∧ E.transpose * G * E = rosenStandardLorentz)) ∧
    ∃ T : CoordinateSpace → CoordinateSpace, ContDiff ℝ ∞ T ∧
      ∀ x, T x ≠ 0 ∧ screenBilinear γ x (T x) (T x) = -2 := by
  refine ⟨screenBilinear_smooth_components U γ hs, ?_, screenBilinear_has_smooth_timelike_direction γ⟩
  intro x hx
  have positive := hp (x 0) hx
  exact ⟨screenBilinear_isSymm γ x positive, screenBilinear_nondegenerate γ x positive,
    screenBilinear_lorentz_frame γ x positive⟩

end AnalysisFormalization.RosenPlaneWave
