module

public import AnalysisFormalization.Geometry.InversePerturbation
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

@[expose] public section

/-! # Inverse metric fields on a fixed compact set -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Geometry.InverseField

open scoped Topology
open Filter Module
open AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry.FiberMetric
open AnalysisFormalization.Geometry.InversePerturbation

def matrixInverse (A : Tensor2) : Tensor2 :=
  @Inv.inv (Matrix Index Index ℝ) Matrix.inv A

theorem matrixInverse_eq_of_right_inverse (A inv : Tensor2)
    (hi : compose A inv = identity) : matrixInverse A = inv :=
  Matrix.inv_eq_right_inv (A := A) (B := inv) hi

theorem det_ne_zero_of_right_inverse (A inv : Tensor2)
    (hi : compose A inv = identity) : Matrix.det A ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (A := A) (B := inv) hi

theorem continuousAt_matrixInverse (A : Tensor2) (hA : Matrix.det A ≠ 0) : ContinuousAt matrixInverse A :=
  continuousAt_matrix_inv A (by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hA)

theorem continuousOn_matrixInverse {X : Type*} [TopologicalSpace X]
    (A : X → Tensor2) (K : Set X) (hc : ContinuousOn A K)
    (hn : ∀ x ∈ K, Matrix.det (A x) ≠ 0) : ContinuousOn (fun x => matrixInverse (A x)) K :=
  fun x hx => (continuousAt_matrixInverse (A x) (hn x hx)).comp_continuousWithinAt (hc x hx)

theorem exists_pos_bound_matrixInverse {X : Type*} [TopologicalSpace X]
    (A : X → Tensor2) (K : Set X) (hK : IsCompact K) (hc : ContinuousOn A K)
    (hn : ∀ x ∈ K, Matrix.det (A x) ≠ 0) :
    ∃ B > 0, ∀ x ∈ K, ‖matrixInverse (A x)‖ ≤ B := by
  have compact := hK.image_of_continuousOn (continuousOn_matrixInverse A K hc hn)
  obtain ⟨B, positive, bound⟩ := compact.isBounded.exists_pos_norm_le
  exact ⟨B, positive, fun x hx => bound _ (Set.mem_image_of_mem _ hx)⟩

theorem compose_matrixInverse (A : Tensor2) (hn : Matrix.det A ≠ 0) :
    compose A (matrixInverse A) = identity :=
  Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hn)

theorem matrixInverse_compose (A : Tensor2) (hn : Matrix.det A ≠ 0) :
    compose (matrixInverse A) A = identity :=
  Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hn)

theorem eventually_small_perturbation {ι X : Type*} (p : Filter ι)
    (A : X → Tensor2) (Aₙ : ι → X → Tensor2) (K : Set X)
    {B : ℝ} (hB : 0 < B) (hu : TendstoUniformlyOn Aₙ A p K) :
    ∀ᶠ n in p, ∀ x ∈ K, 16 * ‖Aₙ n x - A x‖ * B ≤ 1 / 2 := by
  have positive : 0 < 32 * B := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ (div_pos zero_lt_one positive)] with n near x hx
  have bound : ‖Aₙ n x - A x‖ < 1 / (32 * B) := by
    simpa only [dist_eq_norm, norm_sub_rev] using near x hx
  nlinarith only [(lt_div_iff₀ positive).mp bound]

theorem eventually_matrixInverse_estimates {ι X : Type*} (p : Filter ι)
    (A : X → Tensor2) (Aₙ : ι → X → Tensor2) (K : Set X)
    (hn : ∀ x ∈ K, Matrix.det (A x) ≠ 0)
    (hnₙ : ∀ n x, x ∈ K → Matrix.det (Aₙ n x) ≠ 0)
    {B : ℝ} (hB : 0 < B) (hb : ∀ x ∈ K, ‖matrixInverse (A x)‖ ≤ B)
    (hu : TendstoUniformlyOn Aₙ A p K) :
    ∀ᶠ n in p, ∀ x ∈ K,
      ‖matrixInverse (Aₙ n x)‖ ≤ 2 * B ∧
      ‖matrixInverse (Aₙ n x) - matrixInverse (A x)‖ ≤
        32 * B ^ 2 * ‖Aₙ n x - A x‖ := by
  filter_upwards [eventually_small_perturbation p A Aₙ K hB hu] with n small x hx
  have baseBound := hb x hx
  have pointwiseSmall : 16 * ‖Aₙ n x - A x‖ * ‖matrixInverse (A x)‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left baseBound (by positivity)).trans (small x hx)
  have background := compose_matrixInverse (A x) (hn x hx)
  have perturbed := matrixInverse_compose (Aₙ n x) (hnₙ n x hx)
  refine ⟨(norm_inverse_le_of_small _ _ _ _ background perturbed pointwiseSmall).trans ?_,
    (norm_inverse_sub_le_of_small _ _ _ _ background perturbed pointwiseSmall).trans ?_⟩
  · exact mul_le_mul_of_nonneg_left baseBound (by norm_num)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) baseBound 2) (by norm_num))
      (norm_nonneg _)

theorem tendstoUniformlyOn_matrixInverse_of_bound {ι X : Type*} (p : Filter ι)
    (A : X → Tensor2) (Aₙ : ι → X → Tensor2) (K : Set X)
    (hn : ∀ x ∈ K, Matrix.det (A x) ≠ 0)
    (hnₙ : ∀ n x, x ∈ K → Matrix.det (Aₙ n x) ≠ 0)
    {B : ℝ} (hB : 0 < B) (hb : ∀ x ∈ K, ‖matrixInverse (A x)‖ ≤ B)
    (hu : TendstoUniformlyOn Aₙ A p K) :
    TendstoUniformlyOn (fun n x => matrixInverse (Aₙ n x))
      (fun x => matrixInverse (A x)) p K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have positive : 0 < 32 * B ^ 2 := by positivity
  filter_upwards [eventually_matrixInverse_estimates p A Aₙ K hn hnₙ hB hb hu,
    Metric.tendstoUniformlyOn_iff.mp hu _ (div_pos hε positive)] with n inverse near x hx
  have difference : ‖Aₙ n x - A x‖ < ε / (32 * B ^ 2) := by
    simpa only [dist_eq_norm, norm_sub_rev] using near x hx
  calc
    _ = ‖matrixInverse (Aₙ n x) - matrixInverse (A x)‖ := by rw [dist_eq_norm, norm_sub_rev]
    _ ≤ 32 * B ^ 2 * ‖Aₙ n x - A x‖ := (inverse x hx).2
    _ < ε := by
      rw [mul_comm]
      exact (lt_div_iff₀ positive).mp difference

theorem compact_uniform_inverse {ι X : Type*} [TopologicalSpace X] (p : Filter ι)
    (A : X → Tensor2) (Aₙ : ι → X → Tensor2) (K : Set X)
    (hK : IsCompact K) (hc : ContinuousOn A K)
    (hn : ∀ x ∈ K, Matrix.det (A x) ≠ 0)
    (hnₙ : ∀ n x, x ∈ K → Matrix.det (Aₙ n x) ≠ 0)
    (hu : TendstoUniformlyOn Aₙ A p K) :
    ∃ B > 0, (∀ x ∈ K, ‖matrixInverse (A x)‖ ≤ B) ∧
      (∀ᶠ n in p, ∀ x ∈ K,
        ‖matrixInverse (Aₙ n x)‖ ≤ 2 * B ∧
        ‖matrixInverse (Aₙ n x) - matrixInverse (A x)‖ ≤
          32 * B ^ 2 * ‖Aₙ n x - A x‖) ∧
      TendstoUniformlyOn (fun n x => matrixInverse (Aₙ n x))
        (fun x => matrixInverse (A x)) p K := by
  obtain ⟨B, positive, bound⟩ := exists_pos_bound_matrixInverse A K hK hc hn
  exact ⟨B, positive, bound,
    eventually_matrixInverse_estimates p A Aₙ K hn hnₙ positive bound hu,
    tendstoUniformlyOn_matrixInverse_of_bound p A Aₙ K hn hnₙ positive bound hu⟩

section MetricFibers

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem matrixInverse_covariant (g : LinearMap.BilinForm ℝ V)
    (hn : g.Nondegenerate) (hs : g.IsSymm) (b : Basis Index ℝ V) :
    matrixInverse (covariant g b) = contravariant g hn b :=
  matrixInverse_eq_of_right_inverse _ _ (covariant_compose_contravariant g hn hs b)

theorem det_covariant_ne_zero (g : LinearMap.BilinForm ℝ V)
    (hn : g.Nondegenerate) (hs : g.IsSymm) (b : Basis Index ℝ V) :
    Matrix.det (covariant g b) ≠ 0 :=
  det_ne_zero_of_right_inverse _ _ (covariant_compose_contravariant g hn hs b)

theorem continuousOn_inverseMetric {X : Type*} [TopologicalSpace X]
    (g : X → LinearMap.BilinForm ℝ V) (b : Basis Index ℝ V) (K : Set X)
    (hc : ContinuousOn (fun x => covariant (g x) b) K)
    (hn : ∀ x ∈ K, (g x).Nondegenerate) (hs : ∀ x ∈ K, (g x).IsSymm) :
    ContinuousOn (fun x => matrixInverse (covariant (g x) b)) K :=
  continuousOn_matrixInverse _ K hc (fun x hx => det_covariant_ne_zero _ (hn x hx) (hs x hx) b)

theorem exists_pos_bound_inverseMetric {X : Type*} [TopologicalSpace X]
    (g : X → LinearMap.BilinForm ℝ V) (b : Basis Index ℝ V) (K : Set X)
    (hK : IsCompact K) (hc : ContinuousOn (fun x => covariant (g x) b) K)
    (hn : ∀ x ∈ K, (g x).Nondegenerate) (hs : ∀ x ∈ K, (g x).IsSymm) :
    ∃ B > 0, ∀ x (hx : x ∈ K), ‖contravariant (g x) (hn x hx) b‖ ≤ B := by
  obtain ⟨B, positive, bound⟩ := exists_pos_bound_matrixInverse _ K hK hc
    (fun x hx => det_covariant_ne_zero _ (hn x hx) (hs x hx) b)
  refine ⟨B, positive, fun x hx => ?_⟩
  rw [← matrixInverse_covariant (g x) (hn x hx) (hs x hx) b]
  exact bound x hx

end MetricFibers

end AnalysisFormalization.Geometry.InverseField
