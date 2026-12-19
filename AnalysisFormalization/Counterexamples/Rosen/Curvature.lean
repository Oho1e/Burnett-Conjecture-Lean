module

public import AnalysisFormalization.Counterexamples.Rosen.Scale
public import AnalysisFormalization.Geometry.BackgroundConnection
public import AnalysisFormalization.Geometry.CurvatureDifference
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-! # Connection and curvature of the two-coordinate metric model -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.RosenMultiscale

open Matrix Set Filter MeasureTheory
open scoped BigOperators Topology ContDiff
open AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry.ConnectionDifference AnalysisFormalization.Geometry.InverseField
open AnalysisFormalization.Geometry.BackgroundConnection AnalysisFormalization.Geometry.CurvatureDifference

def originalScreenMatrix (s t : ℝ) : CoordinateMetric :=
  !![0, -1, 0, 0;
     -1, 0, 0, 0;
     0, 0, s, 0;
     0, 0, 0, t]

def originalScreenBilinear (s t : ℝ → ℝ) (x : CoordinateSpace) :
    LinearMap.BilinForm ℝ CoordinateSpace :=
  Matrix.toBilin coordinateBasis (originalScreenMatrix (s (x 0)) (t (x 0)))

theorem originalScreen_components (s t : ℝ → ℝ) :
    metricComponents (originalScreenBilinear s t) =
      fun x => originalScreenMatrix (s (x 0)) (t (x 0)) := by
  funext x a b
  have matrix_eq : LinearMap.BilinForm.toMatrix coordinateBasis (originalScreenBilinear s t x) =
      originalScreenMatrix (s (x 0)) (t (x 0)) := by
    unfold originalScreenBilinear
    exact LinearMap.BilinForm.toMatrix_toBilin coordinateBasis _
  simpa only [metricComponents, AnalysisFormalization.Geometry.FiberMetric.covariant,
    LinearMap.BilinForm.toMatrix_apply] using
    congrArg (fun M : CoordinateMetric => M a b) matrix_eq

theorem originalScreen_specialize (B ψ : ℝ → ℝ) (x : CoordinateSpace) :
    metricComponents (originalScreenBilinear
      (fun u => screenX (B u) (ψ u)) (fun u => screenZ (B u) (ψ u))) x =
      originalRosenField B ψ x := by
  rw [originalScreen_components]
  rfl

private theorem originalScreen_inverse (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    matrixInverse (originalScreenMatrix s t) = originalScreenMatrix s⁻¹ t⁻¹ := by
  have inverse := pulledMetricAt_inv 1 0 0 s t one_ne_zero hs ht
  have metric : pulledMetricAt 1 0 0 s t = originalScreenMatrix s t := by
    simp [pulledMetricAt, originalScreenMatrix]
  have matrix_inv : inversePulledMetricAt 1 0 0 s t = originalScreenMatrix s⁻¹ t⁻¹ := by
    simp [inversePulledMetricAt, originalScreenMatrix]
  rwa [metric, matrix_inv] at inverse

private theorem fderiv_univariate_at_basis (f : ℝ → ℝ) (x : CoordinateSpace)
    (hf : DifferentiableAt ℝ f (x 0)) (d : Index) :
    fderiv ℝ (fun y : CoordinateSpace => f (y 0)) x (EuclideanSpace.single d 1) =
      if d = 0 then deriv f (x 0) else 0 := by
  let π : CoordinateSpace →L[ℝ] ℝ := EuclideanSpace.proj 0
  have chain := hf.hasDerivAt.hasFDerivAt.comp x π.hasFDerivAt
  change fderiv ℝ (f ∘ π) x _ = _
  rw [chain.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  change (EuclideanSpace.single d (1 : ℝ)) 0 * deriv f (x 0) = _
  by_cases hd : d = 0
  · subst d
    simp
  · simp [hd, Ne.symm hd]

private def screenMetricJet (sd td : ℝ) : FirstJet := fun d a b =>
  if d = 0 then (!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, sd, 0; 0, 0, 0, td] : CoordinateMetric) a b else 0

private theorem originalScreen_jet (s t : ℝ → ℝ) (x : CoordinateSpace)
    (hs : DifferentiableAt ℝ s (x 0)) (ht : DifferentiableAt ℝ t (x 0)) :
    coordinateJet (metricComponents (originalScreenBilinear s t)) x =
      screenMetricJet (deriv s (x 0)) (deriv t (x 0)) := by
  rw [originalScreen_components]
  funext d a b
  have s_derivative := fderiv_univariate_at_basis s x hs d
  have t_derivative := fderiv_univariate_at_basis t x ht d
  fin_cases a <;> fin_cases b <;>
    simp [coordinateJet, screenMetricJet, originalScreenMatrix, s_derivative, t_derivative]

def explicitScreenConnection (sx sz lx lz : ℝ) : Connection := fun a b c =>
  if a = 1 ∧ b = 2 ∧ c = 2 then sx
  else if a = 1 ∧ b = 3 ∧ c = 3 then sz
  else if a = 2 ∧ ((b = 0 ∧ c = 2) ∨ (b = 2 ∧ c = 0)) then lx
  else if a = 3 ∧ ((b = 0 ∧ c = 3) ∨ (b = 3 ∧ c = 0)) then lz
  else 0

def originalScreenConnection (s t : ℝ → ℝ) (x : CoordinateSpace) : Connection :=
  explicitScreenConnection (deriv s (x 0) / 2) (deriv t (x 0) / 2)
    ((s (x 0))⁻¹ * (deriv s (x 0) / 2)) ((t (x 0))⁻¹ * (deriv t (x 0) / 2))

theorem computedConnection_originalScreen (s t : ℝ → ℝ) (x : CoordinateSpace)
    (hsd : DifferentiableAt ℝ s (x 0)) (htd : DifferentiableAt ℝ t (x 0))
    (hs : s (x 0) ≠ 0) (ht : t (x 0) ≠ 0) :
    computedConnection (originalScreenBilinear s t) x = originalScreenConnection s t x := by
  unfold computedConnection originalScreenConnection
  rw [originalScreen_jet s t x hsd htd, originalScreen_components, originalScreen_inverse _ _ hs ht]
  funext a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [christoffel, koszul, originalScreenMatrix, screenMetricJet, explicitScreenConnection, Fin.sum_univ_succ]
  all_goals ring

private theorem local_CD2_deriv {f : ℝ → ℝ} {u : ℝ} (hf : ContDiffAt ℝ 2 f u) :
    DifferentiableAt ℝ (deriv f) u := by
  have regular : ContDiffAt ℝ 1 (deriv f) u := hf.derivWithin (by norm_num)
  exact regular.differentiableAt_one

private theorem screenConnectionJet_eq (s t : ℝ → ℝ) (x : CoordinateSpace)
    (hs : ContDiffAt ℝ 2 s (x 0)) (ht : ContDiffAt ℝ 2 t (x 0))
    (hsnz : s (x 0) ≠ 0) (htnz : t (x 0) ≠ 0) :
    coordinateConnectionJet (originalScreenConnection s t) x = fun d a b c =>
      if d = 0 then explicitScreenConnection
        (deriv (fun u => deriv s u / 2) (x 0)) (deriv (fun u => deriv t u / 2) (x 0))
        (deriv (fun u => (s u)⁻¹ * (deriv s u / 2)) (x 0))
        (deriv (fun u => (t u)⁻¹ * (deriv t u / 2)) (x 0)) a b c else 0 := by
  have first_s := (local_CD2_deriv hs).div_const 2
  have first_t := (local_CD2_deriv ht).div_const 2
  have log_s : DifferentiableAt ℝ (fun u => (s u)⁻¹ * (deriv s u / 2)) (x 0) :=
    ((hs.differentiableAt (by norm_num)).inv hsnz).mul first_s
  have log_t : DifferentiableAt ℝ (fun u => (t u)⁻¹ * (deriv t u / 2)) (x 0) :=
    ((ht.differentiableAt (by norm_num)).inv htnz).mul first_t
  funext d a b c
  by_cases h₁ : a = 1 ∧ b = 2 ∧ c = 2
  · simp [coordinateConnectionJet, originalScreenConnection, explicitScreenConnection, h₁,
      fderiv_univariate_at_basis _ x first_s d]
  by_cases h₂ : a = 1 ∧ b = 3 ∧ c = 3
  · simp [coordinateConnectionJet, originalScreenConnection, explicitScreenConnection, h₂,
      fderiv_univariate_at_basis _ x first_t d]
  by_cases h₃ : a = 2 ∧ ((b = 0 ∧ c = 2) ∨ (b = 2 ∧ c = 0))
  · simp [coordinateConnectionJet, originalScreenConnection, explicitScreenConnection, h₃,
      fderiv_univariate_at_basis _ x log_s d]
  by_cases h₄ : a = 3 ∧ ((b = 0 ∧ c = 3) ∨ (b = 3 ∧ c = 0))
  · simp [coordinateConnectionJet, originalScreenConnection, explicitScreenConnection, h₄,
      fderiv_univariate_at_basis _ x log_t d]
  simp [coordinateConnectionJet, originalScreenConnection, explicitScreenConnection, h₁, h₂, h₃, h₄]

private theorem ricci_explicitScreen (sx sz lx lz dx dz dlx dlz : ℝ) (b c : Index) :
    ricci (explicitScreenConnection sx sz lx lz)
      (fun d a j k => if d = 0 then explicitScreenConnection dx dz dlx dlz a j k else 0) b c =
      if b = 0 ∧ c = 0 then -(dlx + dlz + lx^2 + lz^2) else 0 := by
  fin_cases b <;> fin_cases c <;> simp [ricci, explicitScreenConnection, Fin.sum_univ_succ]
  ring

private theorem coordinateConnectionJet_congr {F G : CoordinateSpace → Connection} {x : CoordinateSpace}
    (same : F =ᶠ[𝓝 x] G) : coordinateConnectionJet F x = coordinateConnectionJet G x := by
  funext d a i j
  have component : (fun p => F p a i j) =ᶠ[𝓝 x] (fun p => G p a i j) :=
    same.mono fun p hp => congrFun (congrFun (congrFun hp a) i) j
  simp only [coordinateConnectionJet, component.fderiv_eq]

theorem coordinateRicci_originalScreen (s t : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hs : ContDiffOn ℝ 2 s U) (ht : ContDiffOn ℝ 2 t U)
    (hsnz : ∀ u ∈ U, s u ≠ 0) (htnz : ∀ u ∈ U, t u ≠ 0)
    (x : CoordinateSpace) (hx : x 0 ∈ U) (b c : Index) :
    coordinateRicci (computedConnection (originalScreenBilinear s t)) x b c =
    if b = 0 ∧ c = 0 then
      -(deriv (fun u => (s u)⁻¹ * (deriv s u / 2)) (x 0) +
        deriv (fun u => (t u)⁻¹ * (deriv t u / 2)) (x 0) +
        ((s (x 0))⁻¹ * (deriv s (x 0) / 2))^2 + ((t (x 0))⁻¹ * (deriv t (x 0) / 2))^2)
      else 0 := by
  let F := computedConnection (originalScreenBilinear s t)
  let G := originalScreenConnection s t
  have at_point (p : CoordinateSpace) (hp : p 0 ∈ U) : F p = G p :=
    computedConnection_originalScreen s t p
      ((hs.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num))
      ((ht.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)) (hsnz _ hp) (htnz _ hp)
  have near : ∀ᶠ p in 𝓝 x, p 0 ∈ U :=
    (EuclideanSpace.proj 0 : CoordinateSpace →L[ℝ] ℝ).continuous.continuousAt (hU.mem_nhds hx)
  have same : F =ᶠ[𝓝 x] G := near.mono at_point
  change coordinateRicci F x b c = _
  unfold coordinateRicci
  rw [same.eq_of_nhds, coordinateConnectionJet_congr same, screenConnectionJet_eq s t x
    (hs.contDiffAt (hU.mem_nhds hx)) (ht.contDiffAt (hU.mem_nhds hx)) (hsnz _ hx) (htnz _ hx)]
  exact ricci_explicitScreen _ _ _ _ _ _ _ _ b c

private def scaledScreen (c : ℝ) (B ψ : ℝ → ℝ) (u : ℝ) : ℝ :=
  (B u)^2 * Real.exp (2 * c * ψ u)

private theorem scaledScreen_logDerivative (c : ℝ) (B ψ : ℝ → ℝ) (u : ℝ)
    (hB : DifferentiableAt ℝ B u) (hψ : DifferentiableAt ℝ ψ u) (hb : B u ≠ 0) :
    (scaledScreen c B ψ u)⁻¹ * (deriv (scaledScreen c B ψ) u / 2) =
      deriv B u / B u + c * deriv ψ u := by
  have exponential := (hψ.hasDerivAt.const_mul (2 * c)).exp
  have product := ((hB.hasDerivAt.pow 2).mul exponential).deriv
  change deriv (scaledScreen c B ψ) u = _ at product
  rw [product]
  simp only [scaledScreen, Pi.pow_apply, Nat.reduceSub, pow_one]
  field_simp [hb, Real.exp_ne_zero]
  ring

private theorem scaledScreen_logDerivative_germ (c : ℝ) (B ψ : ℝ → ℝ)
    (U : Set ℝ) (hU : IsOpen U) (hB : ContDiffOn ℝ 2 B U) (hψ : ContDiffOn ℝ 2 ψ U)
    (hb : ∀ v ∈ U, B v ≠ 0) (u : ℝ) (hu : u ∈ U) :
    (fun v => (scaledScreen c B ψ v)⁻¹ * (deriv (scaledScreen c B ψ) v / 2)) =ᶠ[𝓝 u]
      (fun v => deriv B v / B v + c * deriv ψ v) := by
  filter_upwards [hU.mem_nhds hu] with v hv
  exact scaledScreen_logDerivative c B ψ v
    ((hB.contDiffAt (hU.mem_nhds hv)).differentiableAt (by norm_num))
    ((hψ.contDiffAt (hU.mem_nhds hv)).differentiableAt (by norm_num)) (hb v hv)

def originalRosenBilinear (B ψ : ℝ → ℝ) : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace :=
  originalScreenBilinear (fun u => screenX (B u) (ψ u)) (fun u => screenZ (B u) (ψ u))

theorem originalRosenBilinear_components (B ψ : ℝ → ℝ) (x : CoordinateSpace) :
    metricComponents (originalRosenBilinear B ψ) x = originalRosenField B ψ x :=
  originalScreen_specialize B ψ x

theorem coordinateRicci_originalRosen (B ψ : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hB : ContDiffOn ℝ 2 B U) (hψ : ContDiffOn ℝ 2 ψ U)
    (hnz : ∀ u ∈ U, B u ≠ 0) (x : CoordinateSpace) (hx : x 0 ∈ U) (b c : Index) :
    coordinateRicci (computedConnection (originalRosenBilinear B ψ)) x b c =
      if b = 0 ∧ c = 0 then -2 * (deriv (deriv B) (x 0) / B (x 0) + (deriv ψ (x 0))^2)
      else 0 := by
  let u := x 0
  let s := scaledScreen 1 B ψ
  let t := scaledScreen (-1) B ψ
  have screen_plus : s = fun v => screenX (B v) (ψ v) := by
    funext v
    simp [s, scaledScreen, screenX]
  have screen_minus : t = fun v => screenZ (B v) (ψ v) := by
    funext v
    simp [t, scaledScreen, screenZ]
  have smooth (k : ℝ) : ContDiffOn ℝ 2 (scaledScreen k B ψ) U :=
    (hB.pow 2).mul ((contDiffOn_const.mul hψ).exp)
  have nonzero (k v : ℝ) (hv : v ∈ U) : scaledScreen k B ψ v ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (hnz v hv)) (Real.exp_ne_zero _)
  unfold originalRosenBilinear
  rw [← screen_plus, ← screen_minus, coordinateRicci_originalScreen s t U hU
    (smooth 1) (smooth (-1)) (nonzero 1) (nonzero (-1)) x hx b c]
  split_ifs
  · have log_plus :
        (fun v => (s v)⁻¹ * (deriv s v / 2)) =ᶠ[𝓝 u]
          (fun v => deriv B v / B v + deriv ψ v) := by
      simpa [s] using scaledScreen_logDerivative_germ 1 B ψ U hU hB hψ hnz u hx
    have log_minus :
        (fun v => (t v)⁻¹ * (deriv t v / 2)) =ᶠ[𝓝 u]
          (fun v => deriv B v / B v - deriv ψ v) := by
      simpa [t, sub_eq_add_neg] using scaledScreen_logDerivative_germ (-1) B ψ U hU hB hψ hnz u hx
    have local_B := hB.contDiffAt (hU.mem_nhds hx)
    have local_ψ := hψ.contDiffAt (hU.mem_nhds hx)
    have Bu : B u ≠ 0 := hnz u hx
    have ratio := (local_CD2_deriv local_B).hasDerivAt.div
      (local_B.differentiableAt (by norm_num)).hasDerivAt Bu
    have polarization := (local_CD2_deriv local_ψ).hasDerivAt
    have sum_deriv := (ratio.add polarization).deriv
    have diff_deriv := (ratio.sub polarization).deriv
    change deriv (fun v => deriv B v / B v + deriv ψ v) u = _ at sum_deriv
    change deriv (fun v => deriv B v / B v - deriv ψ v) u = _ at diff_deriv
    change -(deriv (fun v => (s v)⁻¹ * (deriv s v / 2)) u +
        deriv (fun v => (t v)⁻¹ * (deriv t v / 2)) u +
        ((s u)⁻¹ * (deriv s u / 2))^2 + ((t u)⁻¹ * (deriv t u / 2))^2) =
      -2 * (deriv (deriv B) u / B u + (deriv ψ u)^2)
    rw [log_plus.deriv_eq, log_minus.deriv_eq, log_plus.eq_of_nhds, log_minus.eq_of_nhds]
    rw [sum_deriv, diff_deriv]
    dsimp only [u] at Bu ⊢
    field_simp [Bu]
    ring
  · rfl

theorem coordinateRicci_originalRosen_vacuum (B ψ : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hB : ContDiffOn ℝ 2 B U) (hψ : ContDiffOn ℝ 2 ψ U) (hnz : ∀ u ∈ U, B u ≠ 0)
    (hODE : ∀ u ∈ U, deriv (deriv B) u = -((deriv ψ u)^2 * B u))
    (x : CoordinateSpace) (hx : x 0 ∈ U) (b c : Index) :
    coordinateRicci (computedConnection (originalRosenBilinear B ψ)) x b c = 0 := by
  rw [coordinateRicci_originalRosen B ψ U hU hB hψ hnz x hx b c]
  split_ifs
  · rw [hODE (x 0) hx]
    field_simp [hnz _ hx]
    ring
  · rfl

theorem coordinateRicci_originalRosen_cos (U : Set ℝ) (hU : IsOpen U)
    (hnz : ∀ u ∈ U, Real.cos u ≠ 0) (x : CoordinateSpace) (hx : x 0 ∈ U) (b c : Index) :
    coordinateRicci (computedConnection (originalRosenBilinear Real.cos (fun _ => 0))) x b c =
      if b = 0 ∧ c = 0 then 2 else 0 := by
  rw [coordinateRicci_originalRosen Real.cos (fun _ => 0) U hU
    Real.contDiff_cos.contDiffOn contDiffOn_const hnz x hx b c]
  split_ifs
  · simp [Real.deriv_cos', deriv.fun_neg, Real.deriv_sin, hnz _ hx]
  · rfl

def pulledScreenMetricJet (B' B'' V s' t' : ℝ) : FirstJet := fun d =>
  if d = 0 then
    !![-2 * B'' * V, -B', 0, 0;
       -B',          0, 0, 0;
       0,            0, s', 0;
       0,            0, 0, t']
  else if d = 1 then
    !![-2 * B', 0, 0, 0;
       0,       0, 0, 0;
       0,       0, 0, 0;
       0,       0, 0, 0]
  else 0

def explicitPulledScreenConnection (f q sx sz lx lz : ℝ) : Connection := fun a b c =>
  if a = 1 ∧ b = 0 ∧ c = 0 then f
  else if a = 1 ∧ ((b = 0 ∧ c = 1) ∨ (b = 1 ∧ c = 0)) then q
  else explicitScreenConnection sx sz lx lz a b c

theorem christoffel_pulledScreenMetricJet (B B' B'' V s t s' t' : ℝ) :
    christoffel (inversePulledMetricAt B B' V s t) (pulledScreenMetricJet B' B'' V s' t') =
      explicitPulledScreenConnection (B⁻¹ * (B'' * V)) (B⁻¹ * B')
        (B⁻¹ * (s' / 2)) (B⁻¹ * (t' / 2)) (s⁻¹ * (s' / 2)) (t⁻¹ * (t' / 2)) := by
  funext a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [christoffel, koszul, pulledScreenMetricJet, inversePulledMetricAt,
      explicitPulledScreenConnection, explicitScreenConnection, Fin.sum_univ_succ]
  all_goals ring_nf
  exact Or.inr trivial

theorem ricci_explicitPulledScreen (f q sx sz lx lz fu fv qu sxu szu lxu lzu : ℝ) (b c : Index) :
    ricci (explicitPulledScreenConnection f q sx sz lx lz)
      (fun d a j k =>
        if d = 0 then explicitPulledScreenConnection fu qu sxu szu lxu lzu a j k
        else if d = 1 then explicitPulledScreenConnection fv 0 0 0 0 0 a j k
        else 0) b c =
      if b = 0 ∧ c = 0 then fv - qu - q^2 - (lxu + lzu + lx^2 + lz^2) else 0 := by
  fin_cases b <;> fin_cases c <;>
    simp [ricci, explicitPulledScreenConnection, explicitScreenConnection, Fin.sum_univ_succ]
  ring

private theorem fderiv_univariate_mul_secondary (f : ℝ → ℝ) (x : CoordinateSpace)
    (hf : DifferentiableAt ℝ f (x 0)) (d : Index) :
    fderiv ℝ (fun y : CoordinateSpace => f (y 0) * y 1) x (EuclideanSpace.single d 1) =
      if d = 0 then deriv f (x 0) * x 1 else if d = 1 then f (x 0) else 0 := by
  let u : CoordinateSpace →L[ℝ] ℝ := EuclideanSpace.proj 0
  let v : CoordinateSpace →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hu := hf.hasDerivAt.hasFDerivAt.comp x u.hasFDerivAt
  have hv := v.hasFDerivAt (x := x)
  change fderiv ℝ (fun y => (f ∘ u) y * v y) x _ = _
  rw [(hu.fun_mul hv).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  change f (x 0) * (EuclideanSpace.single d (1 : ℝ)) 1 +
    x 1 * ((EuclideanSpace.single d (1 : ℝ)) 0 * deriv f (x 0)) = _
  fin_cases d <;> simp [mul_comm]

theorem coordinateConnectionJet_explicitPulledScreen (f q sx sz lx lz : ℝ → ℝ)
    (x : CoordinateSpace) (hf : DifferentiableAt ℝ f (x 0)) (hq : DifferentiableAt ℝ q (x 0))
    (hsx : DifferentiableAt ℝ sx (x 0)) (hsz : DifferentiableAt ℝ sz (x 0))
    (hlx : DifferentiableAt ℝ lx (x 0)) (hlz : DifferentiableAt ℝ lz (x 0)) :
    coordinateConnectionJet (fun p => explicitPulledScreenConnection (f (p 0) * p 1) (q (p 0))
      (sx (p 0)) (sz (p 0)) (lx (p 0)) (lz (p 0))) x = fun d a b c =>
      if d = 0 then explicitPulledScreenConnection (deriv f (x 0) * x 1) (deriv q (x 0))
        (deriv sx (x 0)) (deriv sz (x 0)) (deriv lx (x 0)) (deriv lz (x 0)) a b c
      else if d = 1 then explicitPulledScreenConnection (f (x 0)) 0 0 0 0 0 a b c else 0 := by
  funext d a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [coordinateConnectionJet, explicitPulledScreenConnection, explicitScreenConnection,
      fderiv_univariate_mul_secondary f x hf d, fderiv_univariate_at_basis q x hq d,
      fderiv_univariate_at_basis sx x hsx d, fderiv_univariate_at_basis sz x hsz d,
      fderiv_univariate_at_basis lx x hlx d, fderiv_univariate_at_basis lz x hlz d]

theorem deriv_rosen_inverse_mul_first (B : ℝ → ℝ) (u : ℝ) (hb : B u ≠ 0)
    (hB : DifferentiableAt ℝ B u) (hB' : DifferentiableAt ℝ (deriv B) u) :
    deriv (fun w => (B w)⁻¹ * deriv B w) u + ((B u)⁻¹ * deriv B u)^2 =
      (B u)⁻¹ * deriv (deriv B) u := by
  have product := (hB.hasDerivAt.inv hb).mul hB'.hasDerivAt
  change deriv (B⁻¹ * deriv B) u + ((B u)⁻¹ * deriv B u)^2 = _
  rw [product.deriv]
  change -deriv B u / (B u)^2 * deriv B u + (B u)⁻¹ * deriv (deriv B) u +
    ((B u)⁻¹ * deriv B u)^2 = _
  field_simp [hb]
  ring

def pulledScreenBilinear (B s t : ℝ → ℝ) (x : CoordinateSpace) :
    LinearMap.BilinForm ℝ CoordinateSpace :=
  Matrix.toBilin coordinateBasis
    (pulledMetricAt (B (x 0)) (deriv B (x 0)) (x 1) (s (x 0)) (t (x 0)))

theorem pulledScreen_components (B s t : ℝ → ℝ) :
    metricComponents (pulledScreenBilinear B s t) =
      fun x => pulledMetricAt (B (x 0)) (deriv B (x 0)) (x 1) (s (x 0)) (t (x 0)) := by
  funext x a b
  have matrix_eq : LinearMap.BilinForm.toMatrix coordinateBasis (pulledScreenBilinear B s t x) =
      pulledMetricAt (B (x 0)) (deriv B (x 0)) (x 1) (s (x 0)) (t (x 0)) := by
    unfold pulledScreenBilinear
    exact LinearMap.BilinForm.toMatrix_toBilin coordinateBasis _
  simpa only [metricComponents, AnalysisFormalization.Geometry.FiberMetric.covariant,
    LinearMap.BilinForm.toMatrix_apply] using
    congrArg (fun M : CoordinateMetric => M a b) matrix_eq

theorem pulledScreen_specialize (B ψ : ℝ → ℝ) (x : CoordinateSpace) :
    metricComponents (pulledScreenBilinear B
      (fun u => screenX (B u) (ψ u)) (fun u => screenZ (B u) (ψ u))) x =
      pulledRosenField B ψ x := by
  rw [pulledScreen_components]
  rfl

private theorem fderiv_pulled_entry_zero_zero (B : ℝ → ℝ) (x : CoordinateSpace)
    (hBdd : DifferentiableAt ℝ (deriv B) (x 0)) (d : Index) :
    fderiv ℝ (fun y : CoordinateSpace => -2 * deriv B (y 0) * y 1) x (EuclideanSpace.single d 1) =
      if d = 0 then -2 * deriv (deriv B) (x 0) * x 1
      else if d = 1 then -2 * deriv B (x 0) else 0 := by
  have scaled := hBdd.hasDerivAt.const_mul (-2 : ℝ)
  have value : deriv (fun v => -2 * deriv B v) (x 0) = -2 * deriv (deriv B) (x 0) := scaled.deriv
  simpa only [value] using
    fderiv_univariate_mul_secondary (fun v => -2 * deriv B v) x scaled.differentiableAt d

theorem pulledScreen_jet (B s t : ℝ → ℝ) (x : CoordinateSpace)
    (hBd : DifferentiableAt ℝ B (x 0)) (hBdd : DifferentiableAt ℝ (deriv B) (x 0))
    (hsd : DifferentiableAt ℝ s (x 0)) (htd : DifferentiableAt ℝ t (x 0)) :
    coordinateJet (metricComponents (pulledScreenBilinear B s t)) x =
      pulledScreenMetricJet (deriv B (x 0)) (deriv (deriv B) (x 0)) (x 1)
        (deriv s (x 0)) (deriv t (x 0)) := by
  rw [pulledScreen_components]
  funext d a b
  have hneg :
      fderiv ℝ (fun y : CoordinateSpace => -B (y 0)) x (EuclideanSpace.single d 1) =
        if d = 0 then -deriv B (x 0) else 0 := by
    simpa using fderiv_univariate_at_basis (fun u => -B u) x hBd.neg d
  have hs := fderiv_univariate_at_basis s x hsd d
  have ht := fderiv_univariate_at_basis t x htd d
  have huu := fderiv_pulled_entry_zero_zero B x hBdd d
  fin_cases a <;> fin_cases b <;>
    by_cases h0 : d = 0 <;> by_cases h1 : d = 1 <;>
    simp [coordinateJet, pulledScreenMetricJet, pulledMetricAt, h0, h1] <;>
    first | simpa [h0, h1] using huu | simpa [h0, h1] using hneg
          | simpa [h0, h1] using hs | simpa [h0, h1] using ht

def pulledScreenConnection (B s t : ℝ → ℝ) (x : CoordinateSpace) : Connection :=
  explicitPulledScreenConnection
    ((B (x 0))⁻¹ * (deriv (deriv B) (x 0) * x 1)) ((B (x 0))⁻¹ * deriv B (x 0))
    ((B (x 0))⁻¹ * (deriv s (x 0) / 2)) ((B (x 0))⁻¹ * (deriv t (x 0) / 2))
    ((s (x 0))⁻¹ * (deriv s (x 0) / 2)) ((t (x 0))⁻¹ * (deriv t (x 0) / 2))

theorem computedConnection_pulledScreen (B s t : ℝ → ℝ) (x : CoordinateSpace)
    (hBd : DifferentiableAt ℝ B (x 0)) (hBdd : DifferentiableAt ℝ (deriv B) (x 0))
    (hsd : DifferentiableAt ℝ s (x 0)) (htd : DifferentiableAt ℝ t (x 0))
    (hb : B (x 0) ≠ 0) (hs : s (x 0) ≠ 0) (ht : t (x 0) ≠ 0) :
    computedConnection (pulledScreenBilinear B s t) x = pulledScreenConnection B s t x := by
  unfold computedConnection pulledScreenConnection matrixInverse
  rw [pulledScreen_jet B s t x hBd hBdd hsd htd, pulledScreen_components,
    pulledMetricAt_inv _ _ _ _ _ hb hs ht, christoffel_pulledScreenMetricJet]

theorem coordinateRicci_pulledScreen_eq_originalScreen (B s t : ℝ → ℝ)
    (U : Set ℝ) (hU : IsOpen U) (hB : ContDiffOn ℝ 3 B U)
    (hs : ContDiffOn ℝ 2 s U) (ht : ContDiffOn ℝ 2 t U)
    (hb : ∀ u ∈ U, B u ≠ 0) (hsn : ∀ u ∈ U, s u ≠ 0) (htn : ∀ u ∈ U, t u ≠ 0)
    (x : CoordinateSpace) (hx : x 0 ∈ U) (i j : Index) :
    coordinateRicci (computedConnection (pulledScreenBilinear B s t)) x i j =
      coordinateRicci (computedConnection (originalScreenBilinear s t)) x i j := by
  let f := fun u => (B u)⁻¹ * deriv (deriv B) u
  let q := fun u => (B u)⁻¹ * deriv B u
  let sx := fun u => (B u)⁻¹ * (deriv s u / 2)
  let sz := fun u => (B u)⁻¹ * (deriv t u / 2)
  let lx := fun u => (s u)⁻¹ * (deriv s u / 2)
  let lz := fun u => (t u)⁻¹ * (deriv t u / 2)
  let F := computedConnection (pulledScreenBilinear B s t)
  let G := fun p : CoordinateSpace => explicitPulledScreenConnection (f (p 0) * p 1) (q (p 0))
    (sx (p 0)) (sz (p 0)) (lx (p 0)) (lz (p 0))
  have smooth_B' : ContDiffOn ℝ 2 (deriv B) U := hB.deriv_of_isOpen hU (by norm_num)
  have smooth_B'' : ContDiffOn ℝ 1 (deriv (deriv B)) U := smooth_B'.deriv_of_isOpen hU (by norm_num)
  have same_at (p : CoordinateSpace) (hp : p 0 ∈ U) : F p = G p := by
    have local_U := hU.mem_nhds hp
    change computedConnection (pulledScreenBilinear B s t) p = _
    rw [computedConnection_pulledScreen B s t p
      ((hB.contDiffAt local_U).differentiableAt (by norm_num))
      ((smooth_B'.contDiffAt local_U).differentiableAt (by norm_num))
      ((hs.contDiffAt local_U).differentiableAt (by norm_num))
      ((ht.contDiffAt local_U).differentiableAt (by norm_num)) (hb _ hp) (hsn _ hp) (htn _ hp)]
    simp only [G, f, q, sx, sz, lx, lz, pulledScreenConnection, mul_assoc]
  have near : ∀ᶠ p in 𝓝 x, p 0 ∈ U :=
    (EuclideanSpace.proj 0 : CoordinateSpace →L[ℝ] ℝ).continuous.continuousAt (hU.mem_nhds hx)
  have same : F =ᶠ[𝓝 x] G := near.mono same_at
  have local_U := hU.mem_nhds hx
  have dB := (hB.contDiffAt local_U).differentiableAt (by norm_num)
  have dB' := (smooth_B'.contDiffAt local_U).differentiableAt (by norm_num)
  have dB'' := (smooth_B''.contDiffAt local_U).differentiableAt_one
  have ds := (hs.contDiffAt local_U).differentiableAt (by norm_num)
  have dt := (ht.contDiffAt local_U).differentiableAt (by norm_num)
  have ds' := (local_CD2_deriv (hs.contDiffAt local_U)).div_const 2
  have dt' := (local_CD2_deriv (ht.contDiffAt local_U)).div_const 2
  have dInvB := dB.inv (hb _ hx)
  have G_jet := coordinateConnectionJet_explicitPulledScreen f q sx sz lx lz x
    (dInvB.mul dB'') (dInvB.mul dB') (dInvB.mul ds') (dInvB.mul dt')
    ((ds.inv (hsn _ hx)).mul ds') ((dt.inv (htn _ hx)).mul dt')
  have cancels : f (x 0) - deriv q (x 0) - (q (x 0))^2 = 0 := by
    have derivative := deriv_rosen_inverse_mul_first B (x 0) (hb _ hx) dB dB'
    change deriv q (x 0) + (q (x 0))^2 = f (x 0) at derivative
    linarith only [derivative]
  change ricci (F x) (coordinateConnectionJet F x) i j = _
  rw [same.eq_of_nhds, coordinateConnectionJet_congr same]
  change ricci (explicitPulledScreenConnection (f (x 0) * x 1) (q (x 0))
    (sx (x 0)) (sz (x 0)) (lx (x 0)) (lz (x 0))) (coordinateConnectionJet G x) i j = _
  rw [show coordinateConnectionJet G x = _ from G_jet, ricci_explicitPulledScreen,
    coordinateRicci_originalScreen s t U hU hs ht hsn htn x hx i j, cancels, zero_sub]

theorem coordinateRicci_pulledRosen_eq_originalRosen (B ψ : ℝ → ℝ)
    (U : Set ℝ) (hU : IsOpen U) (hB : ContDiffOn ℝ 3 B U) (hψ : ContDiffOn ℝ 2 ψ U)
    (hb : ∀ u ∈ U, B u ≠ 0) (x : CoordinateSpace) (hx : x 0 ∈ U) (i j : Index) :
    coordinateRicci (computedConnection (pulledScreenBilinear B
      (fun u => screenX (B u) (ψ u)) (fun u => screenZ (B u) (ψ u)))) x i j =
      coordinateRicci (computedConnection (originalRosenBilinear B ψ)) x i j := by
  have smooth_B : ContDiffOn ℝ 2 B U := hB.of_le (by norm_num)
  have smooth_s : ContDiffOn ℝ 2 (fun u => screenX (B u) (ψ u)) U :=
    (smooth_B.pow 2).mul ((contDiffOn_const.mul hψ).exp)
  have smooth_t : ContDiffOn ℝ 2 (fun u => screenZ (B u) (ψ u)) U :=
    (smooth_B.pow 2).mul ((contDiffOn_const.mul hψ).exp)
  exact coordinateRicci_pulledScreen_eq_originalScreen B _ _ U hU hB smooth_s smooth_t
    hb (fun u hu => mul_ne_zero (pow_ne_zero _ (hb u hu)) (Real.exp_ne_zero _))
    (fun u hu => mul_ne_zero (pow_ne_zero _ (hb u hu)) (Real.exp_ne_zero _)) x hx i j

theorem coordinateRicci_pulledRosen_cos (x : CoordinateSpace)
    (hx : x 0 ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) (i j : Index) :
    coordinateRicci (computedConnection (pulledScreenBilinear Real.cos
      (fun u => screenX (Real.cos u) 0) (fun u => screenZ (Real.cos u) 0))) x i j =
      if i = 0 ∧ j = 0 then 2 else 0 := by
  have cos_nonzero (u : ℝ) (hu : u ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) : Real.cos u ≠ 0 := by
    apply (Real.cos_pos_of_mem_Ioo ?_).ne'
    exact ⟨by linarith [hu.1, Real.two_le_pi], by linarith [hu.2, Real.two_le_pi]⟩
  have ricci_eq := coordinateRicci_pulledRosen_eq_originalRosen Real.cos (fun _ => 0) _ isOpen_Ioo
    Real.contDiff_cos.contDiffOn contDiffOn_const cos_nonzero x hx i j
  exact ricci_eq.trans (coordinateRicci_originalRosen_cos _ isOpen_Ioo cos_nonzero x hx i j)

theorem exists_rosen_multiscale_vacuum_geometry :
    ∃ B : ℕ → ℝ → ℝ,
      (∀ n, B n 0 = 1) ∧ (∀ n, deriv (B n) 0 = 0) ∧
      (∀ n, ContDiffOn ℝ ∞ (B n) (Ioo (-(1 / 3) : ℝ) (1 / 3))) ∧
      (∀ n t, t ∈ Ioo (-(1 / 3) : ℝ) (1 / 3) →
        deriv (deriv (B n)) t =
          -((deriv (phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))) t)^2 * B n t)) ∧
      (∀ n u, u ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
        0 < Real.cos (2 * u) ∧ Real.cos (2 * u) ≤ B n u ∧ B n u ≤ 1 ∧
        |deriv (B n) u| ≤ 1 ∧ |deriv (deriv (B n)) u| ≤ 4) ∧
      TendstoUniformlyOn B Real.cos atTop (Icc (-(1 / 4) : ℝ) (1 / 4)) ∧
      TendstoUniformlyOn (fun n => deriv (B n)) (deriv Real.cos) atTop
        (Icc (-(1 / 4) : ℝ) (1 / 4)) ∧
      let ψ := fun n : ℕ => phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))
      (∀ (n : ℕ) (point : Fin 4 → ℝ), point 0 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
        let J := coordinateJacobian (rosenCoordinates (B n)) point
        (J.transpose * originalRosenField (B n) (ψ n) (rosenCoordinates (B n) point) * J =
          pulledRosenField (B n) (ψ n) point) ∧ ∀ i, contractedSource (B n) (ψ n) point i = 0) ∧
      TendstoUniformlyOn
        (fun n (point : Fin 4 → ℝ) (i j : Fin 4) => originalRosenField (B n) (ψ n) point i j)
        (fun (point : Fin 4 → ℝ) (i j : Fin 4) => originalRosenField Real.cos (fun _ => 0) point i j)
        atTop {point | point 0 ∈ Icc (-(1 / 4) : ℝ) (1 / 4)} ∧
      (∀ (n : ℕ) (point : Fin 4 → ℝ), point 0 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) →
        ∀ i j k : Fin 4, ∃ d : ℝ,
          HasDerivAt (fun t => originalRosenField (B n) (ψ n) (Function.update point k t) i j)
            d (point k) ∧ |d| ≤ 6 * Real.exp 4) ∧
      (∀ R ≥ 0,
        TendstoUniformlyOn
          (fun n (point : Fin 4 → ℝ) (i j : Fin 4) => pulledRosenField (B n) (ψ n) point i j)
          (fun (point : Fin 4 → ℝ) (i j : Fin 4) => pulledRosenField Real.cos (fun _ => 0) point i j)
          atTop {point | point 0 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) ∧ |point 1| ≤ R} ∧
        ∀ (n : ℕ) (point : Fin 4 → ℝ), point 0 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) → |point 1| ≤ R →
          ∀ i j k : Fin 4, ∃ d : ℝ,
            HasDerivAt (fun t => pulledRosenField (B n) (ψ n) (Function.update point k t) i j)
              d (point k) ∧ |d| ≤ 8 * R + 2 + 6 * Real.exp 4) ∧
      (∀ (n : ℕ) (x : CoordinateSpace), x 0 ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) →
        ∀ i j : Index,
          coordinateRicci (computedConnection (originalRosenBilinear (B n) (ψ n))) x i j = 0 ∧
          coordinateRicci (computedConnection (pulledScreenBilinear (B n)
            (fun u => screenX (B n u) (ψ n u)) (fun u => screenZ (B n u) (ψ n u)))) x i j = 0) ∧
      ∀ (pulled : Bool) (left right : ℝ), left < 0 → 0 < right →
        Icc left right ⊆ Icc (-(1 / 4) : ℝ) (1 / 4) →
        let F := rosenMetricInCoordinates pulled
        let μ := volume.restrict (rosenScaleBox left right)
        ¬ ∃ δ : ℕ → ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
          0 < δ n ∧
          eLpNormEssSup (fun point =>
            max |F (B n) (ψ n) point 2 2 - F Real.cos (fun _ => 0) point 2 2|
                |F (B n) (ψ n) point 3 3 - F Real.cos (fun _ => 0) point 3 3|) μ ≤ ENNReal.ofReal (δ n) ∧
          eLpNormEssSup (fun point => deriv (deriv (fun t =>
            F (B n) (ψ n) (Function.update point 0 t) 2 2)) (point 0)) μ ≤ ENNReal.ofReal (C / δ n) := by
  obtain ⟨B, value, first, smooth, ode, bounds, limit, first_limit, coordinates,
    uniform_original, derivatives_original, uniform_pulled⟩ :=
    exists_smooth_rosen_sequence_c1_zero_source_and_both_metrics
  refine ⟨B, value, first, smooth, ode, bounds, limit, first_limit, coordinates,
    uniform_original, derivatives_original, uniform_pulled, ?_, ?_⟩
  · intro n x hx i j
    let ψ := phase ((n : ℝ) + 1) (Real.exp ((n : ℝ) + 1))
    have smooth_ψ : ContDiff ℝ 2 ψ := by
      unfold ψ phase scaledSine
      fun_prop
    have smaller : Ioo (-(1 / 4) : ℝ) (1 / 4) ⊆ Ioo (-(1 / 3) : ℝ) (1 / 3) := by
      intro u hu
      exact ⟨lt_trans (by norm_num) hu.1, lt_trans hu.2 (by norm_num)⟩
    have nonzero (u : ℝ) (hu : u ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) : B n u ≠ 0 := by
      obtain ⟨positive_cos, cos_le, _⟩ := bounds n u ⟨hu.1.le, hu.2.le⟩
      exact (positive_cos.trans_le cos_le).ne'
    have original_vacuum := coordinateRicci_originalRosen_vacuum (B n) ψ _ isOpen_Ioo
      (((contDiffOn_infty.mp (smooth n)) 2).mono smaller) smooth_ψ.contDiffOn nonzero
      (fun u hu => ode n u (smaller hu)) x hx i j
    have pulled_eq := coordinateRicci_pulledRosen_eq_originalRosen (B n) ψ _ isOpen_Ioo
      (((contDiffOn_infty.mp (smooth n)) 3).mono smaller) smooth_ψ.contDiffOn nonzero x hx i j
    exact ⟨original_vacuum, pulled_eq.trans original_vacuum⟩
  · intro pulled left right hl hr subset
    exact rosen_no_common_essential_metric_scale B (fun n => (contDiffOn_infty.mp (smooth n)) 2)
      (fun n u hu => (bounds n u hu).2) pulled left right hl hr subset

end AnalysisFormalization.RosenMultiscale
