module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Mathlib.Order.Filter.Finite
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Positive screen matrices and weak convergence of their derivative terms -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.RosenScreen

open Matrix Set Filter
open scoped BigOperators ContDiff MatrixOrder Topology

section FiniteMatrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def screenInverseSqrt (γ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt γ⁻¹

theorem screenInverseSqrt_eq_inv_sqrt (γ : Matrix ι ι ℝ) (hγ : γ.PosDef) :
    screenInverseSqrt γ = (CFC.sqrt γ)⁻¹ :=
  hγ.posSemidef.inv_sqrt.symm

theorem screenInverseSqrt_mul_self (γ : Matrix ι ι ℝ) (hγ : γ.PosDef) :
    screenInverseSqrt γ * screenInverseSqrt γ = γ⁻¹ :=
  CFC.sqrt_mul_sqrt_self _ hγ.inv.posSemidef.nonneg

theorem screenInverseSqrt_posDef (γ : Matrix ι ι ℝ) (hγ : γ.PosDef) :
    (screenInverseSqrt γ).PosDef := by
  have semidefinite : (screenInverseSqrt γ).PosSemidef :=
    (CFC.sqrt_nonneg γ⁻¹).posSemidef
  apply semidefinite.posDef_iff_det_ne_zero.mpr
  have determinant := congrArg Matrix.det (screenInverseSqrt_mul_self γ hγ)
  rw [Matrix.det_mul] at determinant
  exact fun h => hγ.inv.det_pos.ne' (by simpa only [h, mul_zero, eq_comm] using determinant)

theorem screenInverseSqrt_isSymm (γ : Matrix ι ι ℝ) (hγ : γ.PosDef) :
    (screenInverseSqrt γ).IsSymm := by
  change (screenInverseSqrt γ)ᵀ = screenInverseSqrt γ
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (screenInverseSqrt_posDef γ hγ).isHermitian.eq

def screenL (γ D : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  γ⁻¹ * ((1 / 2 : ℝ) • D)

def screenS (γ D : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  screenInverseSqrt γ * ((1 / 2 : ℝ) • D) * screenInverseSqrt γ

theorem screenL_eq_half_mul (γ D : Matrix ι ι ℝ) :
    screenL γ D = (1 / 2 : ℝ) • (γ⁻¹ * D) := by
  rw [screenL, Matrix.mul_smul]

theorem screenS_eq_half_mul (γ D : Matrix ι ι ℝ) :
    screenS γ D = (1 / 2 : ℝ) • (screenInverseSqrt γ * D * screenInverseSqrt γ) := by
  rw [screenS, Matrix.mul_smul, Matrix.smul_mul]

theorem screenS_isSymm (γ D : Matrix ι ι ℝ) (hγ : γ.PosDef) (hD : D.IsSymm) :
    (screenS γ D).IsSymm := by
  change (screenS γ D)ᵀ = screenS γ D
  simp only [screenS, Matrix.transpose_mul, Matrix.transpose_smul,
    (screenInverseSqrt_isSymm γ hγ).eq, hD.eq, Matrix.mul_assoc]

theorem trace_screenL_sq_eq_trace_screenS_sq (γ D : Matrix ι ι ℝ) (hγ : γ.PosDef) :
    Matrix.trace (screenL γ D ^ 2) = Matrix.trace (screenS γ D ^ 2) := by
  let R := screenInverseSqrt γ
  let A := (1 / 2 : ℝ) • D
  change Matrix.trace ((γ⁻¹ * A)^2) = Matrix.trace ((R * A * R)^2)
  rw [← screenInverseSqrt_mul_self γ hγ]
  change Matrix.trace (((R * R) * A)^2) = _
  calc
    _ = Matrix.trace (R * (R * A * R * R * A)) := by
      congr 1
      noncomm_ring
    _ = Matrix.trace ((R * A * R * R * A) * R) := Matrix.trace_mul_comm _ _
    _ = _ := by
      congr 1
      noncomm_ring

theorem trace_screenL_sq_eq_sum_screenS_sq (γ D : Matrix ι ι ℝ)
    (hγ : γ.PosDef) (hD : D.IsSymm) :
    Matrix.trace (screenL γ D ^ 2) = ∑ i, ∑ j, screenS γ D i j ^ 2 := by
  rw [trace_screenL_sq_eq_trace_screenS_sq γ D hγ, pow_two]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [(screenS_isSymm γ D hγ hD).apply i j, pow_two]

theorem trace_screenL_sq_nonneg (γ D : Matrix ι ι ℝ) (hγ : γ.PosDef) (hD : D.IsSymm) :
    0 ≤ Matrix.trace (screenL γ D ^ 2) := by
  rw [trace_screenL_sq_eq_sum_screenS_sq γ D hγ hD]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem trace_screenL_eq_trace_screenS (γ D : Matrix ι ι ℝ) (hγ : γ.PosDef) :
    Matrix.trace (screenL γ D) = Matrix.trace (screenS γ D) := by
  let R := screenInverseSqrt γ
  let A := (1 / 2 : ℝ) • D
  change Matrix.trace (γ⁻¹ * A) = Matrix.trace (R * A * R)
  have square : R * R = γ⁻¹ := screenInverseSqrt_mul_self γ hγ
  rw [← square, Matrix.mul_assoc, Matrix.trace_mul_comm R (R * A)]

end FiniteMatrices

abbrev Screen2 := Matrix (Fin 2) (Fin 2) ℝ

def screenDetSqrt2 (γ : Screen2) : ℝ := Real.sqrt γ.det

def screenTraceExpression2 (γ : Screen2) : ℝ := γ.trace + 2 * screenDetSqrt2 γ

def screenRoot2Formula (γ : Screen2) : Screen2 :=
  (Real.sqrt (screenTraceExpression2 γ))⁻¹ • (γ + screenDetSqrt2 γ • (1 : Screen2))

def screenInverseSqrt2Formula (γ : Screen2) : Screen2 :=
  (Real.sqrt (screenTraceExpression2 γ))⁻¹ •
    ((1 : Screen2) + (screenDetSqrt2 γ)⁻¹ • γ.adjugate)

def screenInverseSqrt2Domain : Set Screen2 :=
  {γ | 0 < γ.det ∧ 0 < screenTraceExpression2 γ}

theorem screenInverseSqrt2Domain_of_posDef (γ : Screen2) (hγ : γ.PosDef) :
    γ ∈ screenInverseSqrt2Domain :=
  ⟨hγ.det_pos, add_pos_of_pos_of_nonneg hγ.trace_pos (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))⟩

private theorem screenRoot2Numerator_mul_self (γ : Screen2) (d : ℝ) (hd : d^2 = γ.det) :
    (γ + d • (1 : Screen2)) * (γ + d • (1 : Screen2)) =
      (γ.trace + 2 * d) • γ := by
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.trace_fin_two] <;>
    nlinarith only [hd]

theorem screenRoot2Formula_posDef (γ : Screen2) (hγ : γ.PosDef) :
    (screenRoot2Formula γ).PosDef := by
  have domain := screenInverseSqrt2Domain_of_posDef γ hγ
  have identity_pos : (1 : Screen2).PosDef := Matrix.PosDef.one
  exact (hγ.add (identity_pos.smul (Real.sqrt_pos.mpr domain.1))).smul
    (inv_pos.mpr (Real.sqrt_pos.mpr domain.2))

theorem screenRoot2Formula_mul_self (γ : Screen2) (hγ : γ.PosDef) :
    screenRoot2Formula γ * screenRoot2Formula γ = γ := by
  let c := Real.sqrt (screenTraceExpression2 γ)
  let d := screenDetSqrt2 γ
  let N := γ + d • (1 : Screen2)
  have domain := screenInverseSqrt2Domain_of_posDef γ hγ
  have positive_c : 0 < c := Real.sqrt_pos.mpr domain.2
  have square_c : c^2 = screenTraceExpression2 γ := Real.sq_sqrt domain.2.le
  have square_d : d^2 = γ.det := Real.sq_sqrt domain.1.le
  have numerator : N * N = screenTraceExpression2 γ • γ := screenRoot2Numerator_mul_self γ d square_d
  change (c⁻¹ • N) * (c⁻¹ • N) = γ
  rw [Matrix.smul_mul, Matrix.mul_smul, numerator, ← square_c, smul_smul, smul_smul]
  have scalar : c⁻¹ * c⁻¹ * c^2 = 1 := by field_simp
  rw [scalar, one_smul]

theorem screenRoot2Formula_eq_sqrt (γ : Screen2) (hγ : γ.PosDef) :
    screenRoot2Formula γ = CFC.sqrt γ :=
  (CFC.sqrt_unique (screenRoot2Formula_mul_self γ hγ)
    (screenRoot2Formula_posDef γ hγ).posSemidef.nonneg).symm

theorem screenInverseSqrt_eq_screenInverseSqrt2Formula (γ : Screen2) (hγ : γ.PosDef) :
    screenInverseSqrt γ = screenInverseSqrt2Formula γ := by
  let P := screenRoot2Formula γ
  let d := screenDetSqrt2 γ
  have unit := isUnit_iff_ne_zero.mpr hγ.det_pos.ne'
  have inverse : P⁻¹ = P * γ⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc, screenRoot2Formula_mul_self γ hγ, Matrix.mul_nonsing_inv _ unit]
  have positive_d : 0 < d := Real.sqrt_pos.mpr hγ.det_pos
  have square_d : d^2 = γ.det := Real.sq_sqrt hγ.det_pos.le
  calc
    screenInverseSqrt γ = P⁻¹ := by
      rw [screenInverseSqrt_eq_inv_sqrt γ hγ, ← screenRoot2Formula_eq_sqrt γ hγ]
    _ = P * γ⁻¹ := inverse
    _ = screenInverseSqrt2Formula γ := by
      change ((Real.sqrt (screenTraceExpression2 γ))⁻¹ • (γ + d • (1 : Screen2))) * γ⁻¹ =
        (Real.sqrt (screenTraceExpression2 γ))⁻¹ • ((1 : Screen2) + d⁻¹ • γ.adjugate)
      rw [Matrix.smul_mul, Matrix.add_mul, Matrix.mul_nonsing_inv _ unit,
        Matrix.smul_mul, Matrix.one_mul, Matrix.inv_def, Ring.inverse_eq_inv', smul_smul]
      have scalar : d * (γ.det)⁻¹ = d⁻¹ := by rw [← square_d]; field_simp
      rw [scalar]

open scoped Matrix.Norms.Elementwise

theorem isOpen_screenInverseSqrt2Domain : IsOpen screenInverseSqrt2Domain := by
  have determinant : Continuous (fun A : Screen2 => A.det) := continuous_id.matrix_det
  have diagonal (i : Fin 2) : Continuous (fun A : Screen2 => A i i) :=
    (continuous_apply i).comp (continuous_apply i)
  have trace : Continuous (fun A : Screen2 => A.trace) := by
    rw [show (fun A : Screen2 => A.trace) = (fun A => A 0 0 + A 1 1) from
      funext Matrix.trace_fin_two]
    exact (diagonal 0).add (diagonal 1)
  have trace_expression : Continuous screenTraceExpression2 :=
    trace.add (continuous_const.mul determinant.sqrt)
  have zero : Continuous (fun _ : Screen2 => (0 : ℝ)) := continuous_const
  exact (isOpen_lt zero determinant).inter (isOpen_lt zero trace_expression)

section Parameters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem screenInverseSqrt2Formula_entry_contDiffOn (A : E → Screen2) (U : Set E)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) U)
    (hdom : MapsTo A U screenInverseSqrt2Domain) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => screenInverseSqrt2Formula (A x) i j) U := by
  have determinant : ContDiffOn ℝ ∞ (fun x => (A x).det) U := by
    rw [show (fun x => (A x).det) = (fun x => A x 0 0 * A x 1 1 - A x 0 1 * A x 1 0) from
      funext (fun x => Matrix.det_fin_two (A x))]
    exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))
  have trace : ContDiffOn ℝ ∞ (fun x => (A x).trace) U := by
    simpa only [Matrix.trace_fin_two] using (hA 0 0).add (hA 1 1)
  have det_root : ContDiffOn ℝ ∞ (fun x => screenDetSqrt2 (A x)) U :=
    determinant.sqrt fun x hx => (hdom hx).1.ne'
  have expression : ContDiffOn ℝ ∞ (fun x => screenTraceExpression2 (A x)) U :=
    trace.add (contDiffOn_const.mul det_root)
  have trace_root := expression.sqrt fun x hx => (hdom hx).2.ne'
  have inv_det_root : ContDiffOn ℝ ∞ (fun x => (screenDetSqrt2 (A x))⁻¹) U :=
    det_root.inv fun x hx => (Real.sqrt_pos.mpr (hdom hx).1).ne'
  have inv_trace_root : ContDiffOn ℝ ∞ (fun x => (Real.sqrt (screenTraceExpression2 (A x)))⁻¹) U :=
    trace_root.inv fun x hx => (Real.sqrt_pos.mpr (hdom hx).2).ne'
  have adjugate : ContDiffOn ℝ ∞ (fun x => (A x).adjugate i j) U := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;>
      first | exact hA _ _ | exact (hA _ _).neg
  have entry_one : ContDiffOn ℝ ∞ (fun _ : E => (1 : Screen2) i j) U := contDiffOn_const
  simp only [screenInverseSqrt2Formula, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  exact inv_trace_root.mul (entry_one.add (inv_det_root.mul adjugate))

theorem screenInverseSqrt_entry_contDiffOn (A : E → Screen2) (U : Set E)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) U)
    (hpos : ∀ x ∈ U, (A x).PosDef) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => screenInverseSqrt (A x) i j) U := by
  have regular := screenInverseSqrt2Formula_entry_contDiffOn A U hA
    (fun x hx => screenInverseSqrt2Domain_of_posDef (A x) (hpos x hx)) i j
  exact regular.congr fun x hx => congrFun (congrFun
    (screenInverseSqrt_eq_screenInverseSqrt2Formula (A x) (hpos x hx)) i) j

theorem screenS_entry_contDiffOn (γ D : E → Screen2) (U : Set E)
    (hγ : ∀ i j, ContDiffOn ℝ ∞ (fun x => γ x i j) U)
    (hD : ∀ i j, ContDiffOn ℝ ∞ (fun x => D x i j) U)
    (hpos : ∀ x ∈ U, (γ x).PosDef) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => screenS (γ x) (D x) i j) U := by
  have root := screenInverseSqrt_entry_contDiffOn γ U hγ hpos
  simp only [screenS, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  apply ContDiffOn.sum
  intro k _
  exact (ContDiffOn.sum (fun l _ => (root i l).mul (contDiffOn_const.mul (hD l k)))).mul (root k j)

end Parameters

theorem screenInverseSqrt2Formula_contDiffOn_domain :
    ContDiffOn ℝ ∞ screenInverseSqrt2Formula screenInverseSqrt2Domain := by
  refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
  apply screenInverseSqrt2Formula_entry_contDiffOn id screenInverseSqrt2Domain _ (fun _ hx => hx) i j
  intro a b
  change ContDiffOn ℝ ∞ (fun A : Screen2 => A a b) screenInverseSqrt2Domain
  fun_prop

theorem screenS_deriv_entry_contDiffOn (γ : ℝ → Screen2) (U : Set ℝ) (hU : IsOpen U)
    (hγ : ∀ i j, ContDiffOn ℝ ∞ (fun u => γ u i j) U)
    (hpos : ∀ u ∈ U, (γ u).PosDef) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun u =>
      screenS (γ u) (fun a b => deriv (fun t => γ t a b) u) i j) U :=
  screenS_entry_contDiffOn γ (fun u a b => deriv (fun t => γ t a b) u) U hγ
    (fun a b => (hγ a b).deriv_of_isOpen hU (by simp)) hpos i j

theorem screenDeriv2_isSymm (γ : ℝ → Screen2) (U : Set ℝ) (hU : IsOpen U)
    (hpos : ∀ u ∈ U, (γ u).PosDef) (u : ℝ) (hu : u ∈ U) :
    Matrix.IsSymm (fun i j => deriv (fun t => γ t i j) u : Screen2) := by
  refine Matrix.IsSymm.ext fun i j => ?_
  have germ : (fun t => γ t j i) =ᶠ[𝓝 u] (fun t => γ t i j) := by
    filter_upwards [hU.mem_nhds hu] with t ht
    have hermitian := (hpos t ht).isHermitian
    exact (show (γ t).IsSymm from by simpa only [Matrix.IsHermitian, Matrix.IsSymm,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hermitian).apply i j
  exact germ.deriv_eq

private theorem compactUniformComp {X E F : Type*} [TopologicalSpace X]
    [PseudoMetricSpace E] [ProperSpace E] [PseudoMetricSpace F]
    {K : Set X} (hK : IsCompact K) {V : Set E} (hV : IsOpen V)
    {G : E → F} (hG : ContinuousOn G V)
    {Aₙ : ℕ → X → E} {A : X → E} (hA : ContinuousOn A K) (hAV : MapsTo A K V)
    (h : TendstoUniformlyOn Aₙ A atTop K) :
    TendstoUniformlyOn (fun n x => G (Aₙ n x)) (fun x => G (A x)) atTop K := by
  have image_compact := hK.image_of_continuousOn hA
  obtain ⟨δ, positive, thickening⟩ :=
    image_compact.exists_cthickening_subset_open hV (image_subset_iff.mpr hAV)
  apply (image_compact.cthickening.uniformContinuousOn_of_continuous
    (hG.mono thickening)).comp_tendstoUniformlyOn_eventually
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ positive] with n hn x hx
    apply Metric.thickening_subset_cthickening _ _
    apply Metric.ball_subset_thickening (mem_image_of_mem A hx) δ
    exact Metric.mem_ball.mpr ((dist_comm _ _).trans_lt (hn x hx))
  · exact fun x hx => Metric.self_subset_cthickening (A '' K) (mem_image_of_mem A hx)
  · exact h

theorem tendstoUniformlyOn_screen2_iff_entries {X : Type*} {K : Set X}
    {Aₙ : ℕ → X → Screen2} {A : X → Screen2} :
    TendstoUniformlyOn Aₙ A atTop K ↔ ∀ i j,
      TendstoUniformlyOn (fun n x => Aₙ n x i j) (fun x => A x i j) atTop K := by
  constructor
  · intro h i j
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn x hx
    exact ((dist_le_pi_dist (A x i) (Aₙ n x i) j).trans
      (dist_le_pi_dist (A x) (Aₙ n x) i)).trans_lt (hn x hx)
  · intro h
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have positive := half_pos hε
    have all_entries : ∀ᶠ n : ℕ in atTop, ∀ i j : Fin 2, ∀ x ∈ K,
        dist (A x i j) (Aₙ n x i j) < ε / 2 := by
      exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
        Metric.tendstoUniformlyOn_iff.mp (h i j) _ positive
    filter_upwards [all_entries] with n hn x hx
    exact ((dist_pi_le_iff positive.le).mpr fun i =>
      (dist_pi_le_iff positive.le).mpr fun j => (hn i j x hx).le).trans_lt (half_lt_self hε)

theorem screenInverseSqrt_tendstoUniformlyOn_of_compact {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {Aₙ : ℕ → X → Screen2} {A : X → Screen2}
    (hA : ContinuousOn A K) (hPos : ∀ x ∈ K, (A x).PosDef)
    (hPosₙ : ∀ n x, x ∈ K → (Aₙ n x).PosDef)
    (h : TendstoUniformlyOn Aₙ A atTop K) :
    TendstoUniformlyOn (fun n x => screenInverseSqrt (Aₙ n x))
      (fun x => screenInverseSqrt (A x)) atTop K := by
  have uniform := compactUniformComp hK isOpen_screenInverseSqrt2Domain
    screenInverseSqrt2Formula_contDiffOn_domain.continuousOn hA
    (fun x hx => screenInverseSqrt2Domain_of_posDef (A x) (hPos x hx)) h
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp uniform ε hε] with n hn x hx
  rw [screenInverseSqrt_eq_screenInverseSqrt2Formula _ (hPos x hx),
    screenInverseSqrt_eq_screenInverseSqrt2Formula _ (hPosₙ n x hx)]
  exact hn x hx

open MeasureTheory
open scoped Interval

private theorem intervalIntegral_uniform_error {l r C : ℝ} (hlr : l ≤ r) (hC : 0 ≤ C)
    {fₙ gₙ : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : TendstoUniformlyOn fₙ f atTop (Icc l r))
    (hg : ∀ n u, u ∈ Icc l r → ‖gₙ n u‖ ≤ C) :
    Tendsto (fun n => ∫ u in l..r, (fₙ n u - f u) * gₙ n u) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have length_nonneg := sub_nonneg.mpr hlr
  have denominator : 0 < C * (r - l) + 1 := by positivity
  let δ := ε / (C * (r - l) + 1)
  have positive := div_pos hε denominator
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf δ positive] with n hn
  rw [dist_zero_right]
  have bound (u : ℝ) (hu : u ∈ uIoc l r) : ‖(fₙ n u - f u) * gₙ n u‖ ≤ δ * C := by
    have inside : u ∈ Icc l r := Ioc_subset_Icc_self (uIoc_of_le hlr ▸ hu)
    have difference : ‖fₙ n u - f u‖ ≤ δ := by
      rw [← dist_eq_norm, dist_comm]
      exact (hn u inside).le
    rw [norm_mul]
    exact mul_le_mul difference (hg n u inside) (norm_nonneg _) positive.le
  calc
    ‖∫ u in l..r, (fₙ n u - f u) * gₙ n u‖ ≤ δ * C * |r - l| :=
      intervalIntegral.norm_integral_le_of_norm_le_const bound
    _ = δ * (C * (r - l)) := by rw [abs_of_nonneg length_nonneg, mul_assoc]
    _ < δ * (C * (r - l) + 1) := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) positive
    _ = ε := div_mul_cancel₀ _ denominator.ne'

private theorem deriv_continuousOn_of_contDiffOn_one {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) : ContinuousOn (deriv f) U :=
  hf.continuousOn_deriv_of_isOpen hU le_rfl

private theorem intervalIntegral_mul_deriv_eq_of_contDiffOn_one {l r : ℝ} (hlr : l ≤ r)
    {U : Set ℝ} (hU : IsOpen U) (hJ : Icc l r ⊆ U)
    {f w : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U) (hw : ContDiffOn ℝ 1 w U) :
    (∫ u in l..r, w u * deriv f u) =
      w r * f r - w l * f l - ∫ u in l..r, deriv w u * f u := by
  have inside : uIcc l r ⊆ U := (uIcc_of_le hlr).symm ▸ hJ
  have regular {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g U) (u : ℝ) (hu : u ∈ uIcc l r) :
      HasDerivAt g (deriv g u) u :=
    ((hg.differentiableOn_one u (inside hu)).differentiableAt (hU.mem_nhds (inside hu))).hasDerivAt
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul (regular hw) (regular hf)
    ((deriv_continuousOn_of_contDiffOn_one hU hw).mono inside).intervalIntegrable
    ((deriv_continuousOn_of_contDiffOn_one hU hf).mono inside).intervalIntegrable

theorem tendsto_intervalIntegral_mul_deriv_of_uniform {l r : ℝ} (hlr : l ≤ r)
    {U : Set ℝ} (hU : IsOpen U) (hJ : Icc l r ⊆ U)
    {fₙ : ℕ → ℝ → ℝ} {f w : ℝ → ℝ} (hfₙ : ∀ n, ContDiffOn ℝ 1 (fₙ n) U)
    (hf : ContDiffOn ℝ 1 f U) (hw : ContDiffOn ℝ 1 w U)
    (h : TendstoUniformlyOn fₙ f atTop (Icc l r)) :
    Tendsto (fun n => ∫ u in l..r, w u * deriv (fₙ n) u) atTop
      (𝓝 (∫ u in l..r, w u * deriv f u)) := by
  have regular_weight := (deriv_continuousOn_of_contDiffOn_one hU hw).mono hJ
  obtain ⟨C, bound⟩ := isCompact_Icc.bddAbove_image regular_weight.norm
  have derivative_bound (_ : ℕ) (u : ℝ) (hu : u ∈ Icc l r) : ‖deriv w u‖ ≤ max C 0 :=
    (bound (mem_image_of_mem _ hu)).trans (le_max_left _ _)
  have error := intervalIntegral_uniform_error hlr (le_max_right C 0) h derivative_bound
  have integrable {g : ℝ → ℝ} (hg : ContinuousOn g U) :
      IntervalIntegrable (fun u => deriv w u * g u) volume l r :=
    (regular_weight.mul (hg.mono hJ)).intervalIntegrable_of_Icc hlr
  have integral_difference (n : ℕ) :
      (∫ u in l..r, (fₙ n u - f u) * deriv w u) =
        (∫ u in l..r, deriv w u * fₙ n u) - ∫ u in l..r, deriv w u * f u := by
    rw [← intervalIntegral.integral_sub (integrable (hfₙ n).continuousOn) (integrable hf.continuousOn)]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  simp only [integral_difference] at error
  have interior_limit : Tendsto (fun n => ∫ u in l..r, deriv w u * fₙ n u) atTop
      (𝓝 (∫ u in l..r, deriv w u * f u)) := by
    simpa only [Pi.add_apply, sub_add_cancel, zero_add] using
      error.add_const (∫ u in l..r, deriv w u * f u)
  have right_limit := (h.tendsto_at (right_mem_Icc.mpr hlr)).const_mul (w r)
  have left_limit := (h.tendsto_at (left_mem_Icc.mpr hlr)).const_mul (w l)
  simpa only [intervalIntegral_mul_deriv_eq_of_contDiffOn_one hlr hU hJ hf hw,
    intervalIntegral_mul_deriv_eq_of_contDiffOn_one hlr hU hJ (hfₙ _) hw] using
    (right_limit.sub left_limit).sub interior_limit

theorem rosen_intervalIntegral_eq_restrict_Icc {l r : ℝ} (hlr : l ≤ r) (f : ℝ → ℝ) :
    (∫ u in l..r, f u) = ∫ u, f u ∂(volume.restrict (Icc l r)) := by
  rw [intervalIntegral.integral_of_le hlr, integral_Icc_eq_integral_Ioc]

private theorem compactUniformRealMul {K : Set ℝ} (hK : IsCompact K)
    {Fₙ Gₙ : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} (hF : ContinuousOn F K) (hG : ContinuousOn G K)
    (huf : TendstoUniformlyOn Fₙ F atTop K) (hug : TendstoUniformlyOn Gₙ G atTop K) :
    TendstoUniformlyOn (fun n u => Fₙ n u * Gₙ n u) (fun u => F u * G u) atTop K := by
  have pair : TendstoUniformlyOn (fun n u => (Fₙ n u, Gₙ n u)) (fun u => (F u, G u)) atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp huf ε hε,
      Metric.tendstoUniformlyOn_iff.mp hug ε hε] with n hnF hnG u hu
    exact max_lt (hnF u hu) (hnG u hu)
  have multiply : Continuous (fun p : ℝ × ℝ => p.1 * p.2) := continuous_fst.mul continuous_snd
  exact compactUniformComp hK isOpen_univ multiply.continuousOn
    (hF.prodMk hG) (fun _ _ => mem_univ _) pair

private theorem tendsto_intervalIntegral_mul_deriv_of_uniform_both {l r C : ℝ}
    (hlr : l ≤ r) (hC : 0 ≤ C) {U : Set ℝ} (hU : IsOpen U) (hJ : Icc l r ⊆ U)
    {fₙ wₙ : ℕ → ℝ → ℝ} {f w : ℝ → ℝ} (hfₙ : ∀ n, ContDiffOn ℝ 1 (fₙ n) U)
    (hf : ContDiffOn ℝ 1 f U) (hwₙ : ∀ n, ContinuousOn (wₙ n) (Icc l r))
    (hw : ContDiffOn ℝ 1 w U) (hfLim : TendstoUniformlyOn fₙ f atTop (Icc l r))
    (hwLim : TendstoUniformlyOn wₙ w atTop (Icc l r))
    (hDb : ∀ n u, u ∈ Icc l r → ‖deriv (fₙ n) u‖ ≤ C) :
    Tendsto (fun n => ∫ u in l..r, wₙ n u * deriv (fₙ n) u) atTop
      (𝓝 (∫ u in l..r, w u * deriv f u)) := by
  have error := intervalIntegral_uniform_error hlr hC hwLim hDb
  have fixed_weight := tendsto_intervalIntegral_mul_deriv_of_uniform hlr hU hJ hfₙ hf hw hfLim
  have difference (n : ℕ) :
      (∫ u in l..r, (wₙ n u - w u) * deriv (fₙ n) u) =
        (∫ u in l..r, wₙ n u * deriv (fₙ n) u) - ∫ u in l..r, w u * deriv (fₙ n) u := by
    have derivative := (deriv_continuousOn_of_contDiffOn_one hU (hfₙ n)).mono hJ
    have integrableₙ : IntervalIntegrable (fun u => wₙ n u * deriv (fₙ n) u) volume l r :=
      ((hwₙ n).mul derivative).intervalIntegrable_of_Icc hlr
    have integrable : IntervalIntegrable (fun u => w u * deriv (fₙ n) u) volume l r :=
      ((hw.continuousOn.mono hJ).mul derivative).intervalIntegrable_of_Icc hlr
    rw [← intervalIntegral.integral_sub integrableₙ integrable]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  simp only [difference] at error
  simpa only [sub_add_cancel, zero_add] using error.add fixed_weight

private theorem screenS_mul_entry_eq_sum (γ D : Screen2) (w : ℝ) (i j : Fin 2) :
    w * screenS γ D i j = ∑ p : Fin 2 × Fin 2,
      (w / 2 * screenInverseSqrt γ i p.2 * screenInverseSqrt γ p.1 j) * D p.2 p.1 := by
  simp only [screenS, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

private theorem intervalIntegral_screenS_mul_entry_eq_sum {l r : ℝ} (hlr : l ≤ r)
    {U : Set ℝ} (hU : IsOpen U) (hJ : Icc l r ⊆ U)
    (γ : ℝ → Screen2) (hγ : ∀ i j, ContDiffOn ℝ ∞ (fun u => γ u i j) U)
    (hPos : ∀ u ∈ U, (γ u).PosDef) {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w U) (i j : Fin 2) :
    (∫ u in l..r, w u * screenS (γ u) (fun a b => deriv (fun t => γ t a b) u) i j) =
      ∑ p : Fin 2 × Fin 2, ∫ u in l..r,
        (w u / 2 * screenInverseSqrt (γ u) i p.2 * screenInverseSqrt (γ u) p.1 j) *
          deriv (fun t => γ t p.2 p.1) u := by
  calc
    _ = ∫ u in l..r, ∑ p : Fin 2 × Fin 2,
        (w u / 2 * screenInverseSqrt (γ u) i p.2 * screenInverseSqrt (γ u) p.1 j) *
          deriv (fun t => γ t p.2 p.1) u := by
      apply intervalIntegral.integral_congr
      intro u _
      exact screenS_mul_entry_eq_sum (γ u) (fun a b => deriv (fun t => γ t a b) u) (w u) i j
    _ = _ := ?_
  apply intervalIntegral.integral_finsetSum
  intro p _
  have left_root := (screenInverseSqrt_entry_contDiffOn γ U hγ hPos i p.2).continuousOn
  have right_root := (screenInverseSqrt_entry_contDiffOn γ U hγ hPos p.1 j).continuousOn
  have derivative := deriv_continuousOn_of_contDiffOn_one hU ((hγ p.2 p.1).of_le (by simp))
  have product := (((hw.continuousOn.div_const 2).mul left_root).mul right_root).mul derivative
  exact (product.mono hJ).intervalIntegrable_of_Icc hlr

theorem tendsto_intervalIntegral_screenS_deriv_mul_test {l r C : ℝ} (hlr : l ≤ r)
    {U : Set ℝ} (hU : IsOpen U) (hJ : Icc l r ⊆ U)
    {γₙ : ℕ → ℝ → Screen2} {γ : ℝ → Screen2}
    (hγₙ : ∀ n i j, ContDiffOn ℝ ∞ (fun u => γₙ n u i j) U)
    (hγ : ∀ i j, ContDiffOn ℝ ∞ (fun u => γ u i j) U)
    (hPosₙ : ∀ n u, u ∈ U → (γₙ n u).PosDef) (hPos : ∀ u ∈ U, (γ u).PosDef)
    (h : ∀ i j, TendstoUniformlyOn (fun n u => γₙ n u i j) (fun u => γ u i j) atTop (Icc l r))
    (hC : 0 ≤ C) (hD : ∀ n i j u, u ∈ Icc l r → ‖deriv (fun t => γₙ n t i j) u‖ ≤ C)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w U) (i j : Fin 2) :
    Tendsto (fun n => ∫ u in l..r,
      w u * screenS (γₙ n u) (fun a b => deriv (fun t => γₙ n t a b) u) i j) atTop
      (𝓝 (∫ u in l..r, w u * screenS (γ u) (fun a b => deriv (fun t => γ t a b) u) i j)) := by
  have continuous_γ : ContinuousOn γ (Icc l r) :=
    continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => (hγ a b).continuousOn.mono hJ
  have uniform_roots := screenInverseSqrt_tendstoUniformlyOn_of_compact isCompact_Icc continuous_γ
    (fun u hu => hPos u (hJ hu)) (fun n u hu => hPosₙ n u (hJ hu))
    (tendstoUniformlyOn_screen2_iff_entries.mpr h)
  have entries := tendstoUniformlyOn_screen2_iff_entries.mp uniform_roots
  have fixed : TendstoUniformlyOn (fun (_ : ℕ) u => w u / 2) (fun u => w u / 2)
      atTop (Icc l r) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε
  simp_rw [intervalIntegral_screenS_mul_entry_eq_sum hlr hU hJ _ (hγₙ _) (hPosₙ _) hw i j,
    intervalIntegral_screenS_mul_entry_eq_sum hlr hU hJ γ hγ hPos hw i j]
  apply tendsto_finsetSum
  intro p _
  let Rₙ (n : ℕ) (a b : Fin 2) (u : ℝ) := screenInverseSqrt (γₙ n u) a b
  let R (a b : Fin 2) (u : ℝ) := screenInverseSqrt (γ u) a b
  have continuous_Rₙ (n : ℕ) (a b : Fin 2) : ContinuousOn (Rₙ n a b) U :=
    (screenInverseSqrt_entry_contDiffOn (γₙ n) U (hγₙ n) (hPosₙ n) a b).continuousOn
  have regular_R (a b : Fin 2) : ContDiffOn ℝ 1 (R a b) U :=
    (screenInverseSqrt_entry_contDiffOn γ U hγ hPos a b).of_le (by simp)
  have first_factor : TendstoUniformlyOn (fun n u => w u / 2 * Rₙ n i p.2 u)
      (fun u => w u / 2 * R i p.2 u) atTop (Icc l r) :=
    compactUniformRealMul isCompact_Icc ((hw.continuousOn.div_const 2).mono hJ)
      ((regular_R i p.2).continuousOn.mono hJ) fixed (entries i p.2)
  have weights := compactUniformRealMul isCompact_Icc
    (((hw.continuousOn.div_const 2).mul (regular_R i p.2).continuousOn).mono hJ)
    ((regular_R p.1 j).continuousOn.mono hJ) first_factor (entries p.1 j)
  have continuous_weight (n : ℕ) :
      ContinuousOn (fun u => w u / 2 * Rₙ n i p.2 u * Rₙ n p.1 j u) (Icc l r) :=
    (((hw.continuousOn.div_const 2).mul (continuous_Rₙ n i p.2)).mul
      (continuous_Rₙ n p.1 j)).mono hJ
  exact tendsto_intervalIntegral_mul_deriv_of_uniform_both hlr hC hU hJ
    (fun n => (hγₙ n p.2 p.1).of_le (by simp)) ((hγ p.2 p.1).of_le (by simp))
    continuous_weight
    (((hw.div_const 2).mul (regular_R i p.2)).mul (regular_R p.1 j))
    (h p.2 p.1) weights (fun n => hD n p.2 p.1)

theorem tendsto_restrict_Icc_screenS_deriv_mul_test {l r C : ℝ} (hlr : l ≤ r)
    {U : Set ℝ} (hU : IsOpen U) (hJ : Icc l r ⊆ U)
    {γₙ : ℕ → ℝ → Screen2} {γ : ℝ → Screen2}
    (hγₙ : ∀ n i j, ContDiffOn ℝ ∞ (fun u => γₙ n u i j) U)
    (hγ : ∀ i j, ContDiffOn ℝ ∞ (fun u => γ u i j) U)
    (hPosₙ : ∀ n u, u ∈ U → (γₙ n u).PosDef) (hPos : ∀ u ∈ U, (γ u).PosDef)
    (h : ∀ i j, TendstoUniformlyOn (fun n u => γₙ n u i j) (fun u => γ u i j) atTop (Icc l r))
    (hC : 0 ≤ C) (hD : ∀ n i j u, u ∈ Icc l r → ‖deriv (fun t => γₙ n t i j) u‖ ≤ C)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w U) (i j : Fin 2) :
    Tendsto (fun n => ∫ u,
      w u * screenS (γₙ n u) (fun a b => deriv (fun t => γₙ n t a b) u) i j
        ∂(volume.restrict (Icc l r))) atTop
      (𝓝 (∫ u, w u * screenS (γ u) (fun a b => deriv (fun t => γ t a b) u) i j
        ∂(volume.restrict (Icc l r)))) := by
  simpa only [rosen_intervalIntegral_eq_restrict_Icc hlr] using
    tendsto_intervalIntegral_screenS_deriv_mul_test hlr hU hJ hγₙ hγ hPosₙ hPos h hC hD hw i j

open scoped ENNReal

theorem exists_smooth_L1_approx_Icc {l r : ℝ} (hlr : l ≤ r) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc l r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ IntegrableOn g (Icc l r) ∧
      (∫ u in Icc l r, ‖f u - g u‖) ≤ ε := by
  let J := Icc l r
  let μ : Measure ℝ := volume.restrict J
  let f₀ := J.indicator f
  have integrable_zero_extension : Integrable f₀ (volume : Measure ℝ) :=
    hf.integrable_indicator measurableSet_Icc
  obtain ⟨g₀, compact, approximation, continuous, integrable₀⟩ :=
    integrable_zero_extension.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  have approximation_J : (∫ u, ‖f u - g₀ u‖ ∂μ) ≤ ε / 2 := by
    have agrees : (fun u => ‖f u - g₀ u‖) =ᵐ[μ] (fun u => ‖f₀ u - g₀ u‖) := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with u hu
      simp only [f₀, indicator_of_mem hu]
    rw [integral_congr_ae agrees]
    exact (setIntegral_le_integral (integrable_zero_extension.sub integrable₀).norm
      (Eventually.of_forall fun _ => norm_nonneg _)).trans approximation
  let δ := (ε / 2) / (r - l + 1)
  have length_nonneg := sub_nonneg.mpr hlr
  have denominator : 0 < r - l + 1 := by positivity
  have positive := div_pos (half_pos hε) denominator
  obtain ⟨g, smooth, close⟩ := (compact.uniformContinuous_of_continuous continuous).exists_contDiff_dist_le positive
  have integrable : Integrable g μ := smooth.continuous.integrableOn_Icc
  have integrable₀_J : Integrable g₀ μ := integrable₀.mono_measure Measure.restrict_le_self
  have mass : μ.real univ = r - l := by
    rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
    exact Real.volume_real_Icc_of_le hlr
  have smooth_error : (∫ u, ‖g₀ u - g u‖ ∂μ) ≤ ε / 2 := by
    let _ : IsFiniteMeasure μ := by dsimp [μ, J]; infer_instance
    have pointwise (u : ℝ) : ‖g₀ u - g u‖ ≤ δ := by
      rw [← dist_eq_norm, dist_comm]
      exact (close u).le
    calc
      (∫ u, ‖g₀ u - g u‖ ∂μ) ≤ ∫ _ : ℝ, δ ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const _) (Eventually.of_forall pointwise)
      _ = (r - l) * δ := by rw [integral_const, mass, smul_eq_mul]
      _ ≤ (r - l + 1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) positive.le
      _ = ε / 2 := by rw [mul_comm]; exact div_mul_cancel₀ _ denominator.ne'
  refine ⟨g, smooth, integrable, ?_⟩
  change (∫ u, ‖f u - g u‖ ∂μ) ≤ ε
  have errors : (∫ u, ‖f u - g u‖ ∂μ) ≤
      (∫ u, ‖f u - g₀ u‖ ∂μ) + ∫ u, ‖g₀ u - g u‖ ∂μ := by
    have f_error : Integrable (fun u => ‖f u - g₀ u‖) μ := (hf.sub integrable₀_J).norm
    have g_error : Integrable (fun u => ‖g₀ u - g u‖) μ := (integrable₀_J.sub integrable).norm
    rw [← integral_add f_error g_error]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (f_error.add g_error) (Eventually.of_forall fun u => by
        simpa only [← dist_eq_norm] using dist_triangle (f u) (g₀ u) (g u))
  linarith

private theorem testIntegral_sub_le_of_bounded {μ : Measure ℝ} {f g q : ℝ → ℝ}
    {C : ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hqm : AEStronglyMeasurable q μ) (hqb : ∀ᵐ u ∂μ, ‖q u‖ ≤ C) :
    dist (∫ u, f u * q u ∂μ) (∫ u, g u * q u ∂μ) ≤ C * ∫ u, ‖f u - g u‖ ∂μ := by
  have integrable_f : Integrable (fun u => f u * q u) μ := hf.mul_bdd hqm hqb
  have integrable_g : Integrable (fun u => g u * q u) μ := hg.mul_bdd hqm hqb
  rw [dist_eq_norm, ← integral_sub integrable_f integrable_g, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hf.sub hg).norm.const_mul C)
  filter_upwards [hqb] with u hu
  rw [← sub_mul, norm_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)

theorem tendsto_Icc_pairings_all_L1_of_smooth {l r C : ℝ} (hlr : l ≤ r) (hC : 0 ≤ C)
    {qₙ : ℕ → ℝ → ℝ} {q : ℝ → ℝ}
    (hmₙ : ∀ n, AEStronglyMeasurable (qₙ n) (volume.restrict (Icc l r)))
    (hm : AEStronglyMeasurable q (volume.restrict (Icc l r)))
    (hBₙ : ∀ n, ∀ᵐ u ∂(volume.restrict (Icc l r)), ‖qₙ n u‖ ≤ C)
    (hB : ∀ᵐ u ∂(volume.restrict (Icc l r)), ‖q u‖ ≤ C)
    (hSmooth : ∀ w : ℝ → ℝ, ContDiff ℝ ∞ w →
      Tendsto (fun n => ∫ u in Icc l r, w u * qₙ n u) atTop (𝓝 (∫ u in Icc l r, w u * q u)))
    (w : ℝ → ℝ) (hw : IntegrableOn w (Icc l r)) :
    Tendsto (fun n => ∫ u in Icc l r, w u * qₙ n u) atTop (𝓝 (∫ u in Icc l r, w u * q u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := (ε / 8) / (C + 1)
  have denominator : 0 < C + 1 := by positivity
  have positive : 0 < δ := by positivity
  obtain ⟨g, smooth, integrable, close⟩ := exists_smooth_L1_approx_Icc hlr hw positive
  have error_bound : C * (∫ u in Icc l r, ‖w u - g u‖) ≤ ε / 8 := by
    calc
      _ ≤ C * δ := mul_le_mul_of_nonneg_left close hC
      _ ≤ (C + 1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) positive.le
      _ = ε / 8 := by rw [mul_comm]; exact div_mul_cancel₀ _ denominator.ne'
  filter_upwards [Metric.tendsto_nhds.mp (hSmooth g smooth) (ε / 2) (half_pos hε)] with n hn
  have sequence_error := (testIntegral_sub_le_of_bounded hw integrable (hmₙ n) (hBₙ n)).trans error_bound
  have limit_error := (testIntegral_sub_le_of_bounded hw integrable hm hB).trans error_bound
  calc
    _ ≤ dist (∫ u in Icc l r, w u * qₙ n u) (∫ u in Icc l r, g u * qₙ n u) +
        (dist (∫ u in Icc l r, g u * qₙ n u) (∫ u in Icc l r, g u * q u) +
          dist (∫ u in Icc l r, g u * q u) (∫ u in Icc l r, w u * q u)) :=
      (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    _ < ε := by rw [dist_comm (∫ u in Icc l r, g u * q u)]; linarith

private theorem compact_uniform_sequence_bound {E : Type*} [NormedAddCommGroup E]
    {K : Set ℝ} (hK : IsCompact K) {Fₙ : ℕ → ℝ → E} {F : ℝ → E}
    (hFₙ : ∀ n, ContinuousOn (Fₙ n) K) (hF : ContinuousOn F K)
    (h : TendstoUniformlyOn Fₙ F atTop K) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ n u, u ∈ K → ‖Fₙ n u‖ ≤ B) ∧ ∀ u ∈ K, ‖F u‖ ≤ B := by
  obtain ⟨b, bound⟩ := hK.bddAbove_image hF.norm
  have limit_bound (u : ℝ) (hu : u ∈ K) : ‖F u‖ ≤ max b 0 :=
    (bound (mem_image_of_mem _ hu)).trans (le_max_left _ _)
  have term_bound (n : ℕ) : ∃ bₙ : ℝ, 0 ≤ bₙ ∧ ∀ u ∈ K, ‖Fₙ n u‖ ≤ bₙ := by
    obtain ⟨A, hA⟩ := hK.bddAbove_image (hFₙ n).norm
    exact ⟨max A 0, le_max_right _ _, fun u hu => (hA (mem_image_of_mem _ hu)).trans (le_max_left _ _)⟩
  choose bₙ nonnegative bounded using term_bound
  obtain ⟨N, tail⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one)
  let B := max b 0 + 1 + ∑ n ∈ Finset.range N, bₙ n
  have early_nonneg : 0 ≤ ∑ n ∈ Finset.range N, bₙ n :=
    Finset.sum_nonneg fun n _ => nonnegative n
  have tail_le : max b 0 + 1 ≤ B := le_add_of_nonneg_right early_nonneg
  have early_le : (∑ n ∈ Finset.range N, bₙ n) ≤ B := le_add_of_nonneg_left (by positivity)
  refine ⟨B, by positivity, ?_, fun u hu =>
    (limit_bound u hu).trans ((le_add_of_nonneg_right zero_le_one).trans tail_le)⟩
  intro n u hu
  by_cases hn : N ≤ n
  · have close : ‖Fₙ n u - F u‖ ≤ 1 := by
      rw [← dist_eq_norm, dist_comm]
      exact (tail n hn u hu).le
    calc
      ‖Fₙ n u‖ = ‖Fₙ n u - F u + F u‖ := by rw [sub_add_cancel]
      _ ≤ ‖Fₙ n u - F u‖ + ‖F u‖ := norm_add_le _ _
      _ ≤ max b 0 + 1 := by rw [add_comm (max b 0) 1]; exact add_le_add close (limit_bound u hu)
      _ ≤ B := tail_le
  · have early : n ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
    exact (bounded n u hu).trans ((Finset.single_le_sum (fun k _ => nonnegative k) early).trans early_le)

private theorem screenS_norm_le_of_inverse_root_and_derivative {γ D : Screen2} {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hRoot : ‖screenInverseSqrt γ‖ ≤ B) (hD : ‖D‖ ≤ C) :
    ‖screenS γ D‖ ≤ 2 * B * B * C := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [← one_mul (screenS γ D i j), screenS_mul_entry_eq_sum]
  calc
    _ ≤ ∑ p : Fin 2 × Fin 2, ‖((1 : ℝ) / 2 * screenInverseSqrt γ i p.2 *
        screenInverseSqrt γ p.1 j) * D p.2 p.1‖ := norm_sum_le _ _
    _ ≤ ∑ _p : Fin 2 × Fin 2, (1 / 2 : ℝ) * B * B * C := by
      apply Finset.sum_le_sum
      intro p _
      simp only [norm_mul, show ‖(1 : ℝ) / 2‖ = 1 / 2 by norm_num]
      gcongr
      · exact (Matrix.norm_apply_le_norm _).trans hRoot
      · exact (Matrix.norm_apply_le_norm _).trans hRoot
      · exact (Matrix.norm_apply_le_norm _).trans hD
    _ = 2 * B * B * C := by norm_num [Fintype.card_prod]; ring

theorem screenS_deriv_LInf_weakStar_Icc {l r C : ℝ} (hlr : l ≤ r)
    {U : Set ℝ} (hU : IsOpen U) (hJ : Icc l r ⊆ U)
    {γₙ : ℕ → ℝ → Screen2} {γ : ℝ → Screen2}
    (hγₙ : ∀ n i j, ContDiffOn ℝ ∞ (fun u => γₙ n u i j) U)
    (hγ : ∀ i j, ContDiffOn ℝ ∞ (fun u => γ u i j) U)
    (hPosₙ : ∀ n u, u ∈ U → (γₙ n u).PosDef) (hPos : ∀ u ∈ U, (γ u).PosDef)
    (h : ∀ i j, TendstoUniformlyOn (fun n u => γₙ n u i j) (fun u => γ u i j) atTop (Icc l r))
    (hC : 0 ≤ C) (hD : ∀ n i j u, u ∈ Icc l r → ‖deriv (fun t => γₙ n t i j) u‖ ≤ C) :
    let μ : Measure ℝ := volume.restrict (Icc l r)
    let Sₙ := fun (n : ℕ) u => screenS (γₙ n u) (fun a b => deriv (fun t => γₙ n t a b) u)
    let S := fun u => screenS (γ u) (fun a b => deriv (fun t => γ t a b) u)
    ∃ M : ℝ, 0 ≤ M ∧ (∀ n, eLpNorm (Sₙ n) ⊤ μ ≤ ENNReal.ofReal M) ∧
      eLpNorm S ⊤ μ ≤ ENNReal.ofReal M ∧
      ∀ w : ℝ → ℝ, Integrable w μ → ∀ i j,
        (∀ n, Integrable (fun u => w u * Sₙ n u i j) μ) ∧
        Integrable (fun u => w u * S u i j) μ ∧
        Tendsto (fun n => ∫ u, w u * Sₙ n u i j ∂μ) atTop (𝓝 (∫ u, w u * S u i j ∂μ)) := by
  dsimp only
  let J := Icc l r
  let μ : Measure ℝ := volume.restrict J
  let Dₙ (n : ℕ) (u : ℝ) : Screen2 := fun a b => deriv (fun t => γₙ n t a b) u
  let D (u : ℝ) : Screen2 := fun a b => deriv (fun t => γ t a b) u
  let Sₙ (n : ℕ) (u : ℝ) := screenS (γₙ n u) (Dₙ n u)
  let S (u : ℝ) := screenS (γ u) (D u)
  have continuous_γ : ContinuousOn γ J := continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b =>
    (hγ a b).continuousOn.mono hJ
  have continuous_root {A : ℝ → Screen2} (hA : ∀ a b, ContDiffOn ℝ ∞ (fun u => A u a b) U)
      (pos : ∀ u ∈ U, (A u).PosDef) : ContinuousOn (fun u => screenInverseSqrt (A u)) J :=
    continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b =>
      (screenInverseSqrt_entry_contDiffOn A U hA pos a b).continuousOn.mono hJ
  have uniform_root := screenInverseSqrt_tendstoUniformlyOn_of_compact isCompact_Icc continuous_γ
    (fun u hu => hPos u (hJ hu)) (fun n u hu => hPosₙ n u (hJ hu))
    (tendstoUniformlyOn_screen2_iff_entries.mpr h)
  obtain ⟨B, nonneg_B, root_boundₙ, root_bound⟩ := compact_uniform_sequence_bound isCompact_Icc
    (fun n => continuous_root (hγₙ n) (hPosₙ n)) (continuous_root hγ hPos) uniform_root
  have continuous_D : ContinuousOn D J := continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b =>
    (deriv_continuousOn_of_contDiffOn_one hU ((hγ a b).of_le (by simp))).mono hJ
  obtain ⟨b, bound_D⟩ := isCompact_Icc.bddAbove_image continuous_D.norm
  let C' := max C b
  have nonneg_C' : 0 ≤ C' := hC.trans (le_max_left _ _)
  let M := 2 * B * B * C'
  have nonneg_M : 0 ≤ M := by positivity
  have bound_Sₙ (n : ℕ) (u : ℝ) (hu : u ∈ J) : ‖Sₙ n u‖ ≤ M :=
    screenS_norm_le_of_inverse_root_and_derivative nonneg_B nonneg_C' (root_boundₙ n u hu)
      ((Matrix.norm_le_iff nonneg_C').mpr fun i j => (hD n i j u hu).trans (le_max_left _ _))
  have bound_S (u : ℝ) (hu : u ∈ J) : ‖S u‖ ≤ M :=
    screenS_norm_le_of_inverse_root_and_derivative nonneg_B nonneg_C' (root_bound u hu)
      ((bound_D (mem_image_of_mem _ hu)).trans (le_max_right _ _))
  have continuous_entry {A : ℝ → Screen2}
      (hA : ∀ a b, ContDiffOn ℝ ∞ (fun u => A u a b) U)
      (pos : ∀ u ∈ U, (A u).PosDef) (i j : Fin 2) :
      ContinuousOn (fun u => screenS (A u) (fun a b => deriv (fun t => A t a b) u) i j) J :=
    (screenS_deriv_entry_contDiffOn A U hU hA pos i j).continuousOn.mono hJ
  have ae_mem : ∀ᵐ u ∂μ, u ∈ J := ae_restrict_mem measurableSet_Icc
  have bound_LInf {F : ℝ → Screen2} (regular : ContinuousOn F J)
      (bound : ∀ u ∈ J, ‖F u‖ ≤ M) : eLpNorm F ⊤ μ ≤ ENNReal.ofReal M := by
    let _ : TopologicalSpace.PseudoMetrizableSpace Screen2 :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℝ))
    rw [eLpNorm_exponent_top (regular.aestronglyMeasurable measurableSet_Icc)]
    exact eLpNormEssSup_le_of_ae_bound (ae_mem.mono bound)
  have continuous_Sₙ (n : ℕ) : ContinuousOn (Sₙ n) J :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => continuous_entry (hγₙ n) (hPosₙ n) i j
  have continuous_S : ContinuousOn S J :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => continuous_entry hγ hPos i j
  refine ⟨M, nonneg_M, fun n => bound_LInf (continuous_Sₙ n) (bound_Sₙ n),
    bound_LInf continuous_S bound_S, ?_⟩
  intro w hw i j
  have measurableₙ (n : ℕ) : AEStronglyMeasurable (fun u => Sₙ n u i j) μ :=
    (continuous_entry (hγₙ n) (hPosₙ n) i j).aestronglyMeasurable measurableSet_Icc
  have measurable : AEStronglyMeasurable (fun u => S u i j) μ :=
    (continuous_entry hγ hPos i j).aestronglyMeasurable measurableSet_Icc
  have boundedₙ (n : ℕ) : ∀ᵐ u ∂μ, ‖Sₙ n u i j‖ ≤ M :=
    ae_mem.mono fun u hu => (Matrix.norm_apply_le_norm _).trans (bound_Sₙ n u hu)
  have bounded : ∀ᵐ u ∂μ, ‖S u i j‖ ≤ M :=
    ae_mem.mono fun u hu => (Matrix.norm_apply_le_norm _).trans (bound_S u hu)
  refine ⟨fun n => hw.mul_bdd (measurableₙ n) (boundedₙ n), hw.mul_bdd measurable bounded, ?_⟩
  apply tendsto_Icc_pairings_all_L1_of_smooth hlr nonneg_M measurableₙ measurable boundedₙ bounded _ w hw
  intro g hg
  have first_order : ContDiff ℝ 1 g := hg.of_le (by simp)
  exact tendsto_restrict_Icc_screenS_deriv_mul_test hlr hU hJ hγₙ hγ hPosₙ hPos h hC hD
    first_order.contDiffOn i j

end AnalysisFormalization.RosenScreen
