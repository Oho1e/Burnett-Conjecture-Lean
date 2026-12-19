module

public import AnalysisFormalization.Geometry.FiberMetric
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! # Bounds for perturbations of inverse metric components -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Geometry.InversePerturbation

open scoped BigOperators
open AnalysisFormalization.RicciSymbol

def compose (A B : Tensor2) : Tensor2 := fun i j => ∑ k, A i k * B k j

def identity : Tensor2 := fun i j => if i = j then 1 else 0

theorem compose_identity (A : Tensor2) : compose A identity = A := by
  funext i j
  simp [compose, identity, mul_ite]

theorem identity_compose (A : Tensor2) : compose identity A = A := by
  funext i j
  simp [compose, identity, ite_mul]

theorem compose_assoc (A B C : Tensor2) :
    compose (compose A B) C = compose A (compose B C) :=
  Matrix.mul_assoc A B C

theorem compose_sub_left (A B C : Tensor2) :
    compose (A - B) C = compose A C - compose B C := by
  funext i j
  simp [compose, sub_mul, Finset.sum_sub_distrib]

theorem compose_sub_right (A B C : Tensor2) :
    compose A (B - C) = compose A B - compose A C := by
  funext i j
  simp [compose, mul_sub, Finset.sum_sub_distrib]

theorem inverse_sub_inverse (g₀ g₁ inv₀ inv₁ : Tensor2)
    (hi₀ : compose g₀ inv₀ = identity) (hi₁ : compose inv₁ g₁ = identity) :
    inv₁ - inv₀ = compose (compose inv₁ (g₀ - g₁)) inv₀ := by
  calc
    _ = compose inv₁ (compose g₀ inv₀) - compose (compose inv₁ g₁) inv₀ := by
      rw [hi₀, hi₁, compose_identity, identity_compose]
    _ = _ := by simp only [compose_sub_right, compose_sub_left, compose_assoc]

theorem abs_entry_le_norm (A : Tensor2) (i j : Index) : |A i j| ≤ ‖A‖ := by
  calc
    |A i j| = ‖A i j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖A i‖ := norm_le_pi_norm (A i) j
    _ ≤ _ := norm_le_pi_norm A i

theorem norm_le_of_entries_le (A : Tensor2) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i j, |A i j| ≤ C) : ‖A‖ ≤ C := by
  refine (pi_norm_le_iff_of_nonneg hC).mpr (fun i => (pi_norm_le_iff_of_nonneg hC).mpr ?_)
  intro j
  rw [Real.norm_eq_abs]
  exact h i j

theorem norm_compose_le (A B : Tensor2) : ‖compose A B‖ ≤ 4 * ‖A‖ * ‖B‖ := by
  refine norm_le_of_entries_le _ (by positivity) (fun i j => ?_)
  calc
    |compose A B i j| ≤ ∑ k, |A i k| * |B k j| := by
      simpa only [compose, Real.norm_eq_abs, abs_mul] using
        norm_sum_le Finset.univ (fun k : Index => A i k * B k j)
    _ ≤ ∑ _ : Index, ‖A‖ * ‖B‖ := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact mul_le_mul (abs_entry_le_norm A i k) (abs_entry_le_norm B k j)
        (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem norm_inverse_sub_le (g₀ g₁ inv₀ inv₁ : Tensor2)
    (hi₀ : compose g₀ inv₀ = identity) (hi₁ : compose inv₁ g₁ = identity) :
    ‖inv₁ - inv₀‖ ≤ 16 * ‖inv₁‖ * ‖g₁ - g₀‖ * ‖inv₀‖ := by
  rw [inverse_sub_inverse g₀ g₁ inv₀ inv₁ hi₀ hi₁]
  calc
    _ ≤ 4 * ‖compose inv₁ (g₀ - g₁)‖ * ‖inv₀‖ := norm_compose_le _ _
    _ ≤ 4 * (4 * ‖inv₁‖ * ‖g₀ - g₁‖) * ‖inv₀‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_compose_le _ _) (by norm_num))
        (norm_nonneg _)
    _ = _ := by rw [norm_sub_rev g₀ g₁]; ring

theorem norm_inverse_le_of_small (g₀ g₁ inv₀ inv₁ : Tensor2)
    (hi₀ : compose g₀ inv₀ = identity) (hi₁ : compose inv₁ g₁ = identity)
    (hsmall : 16 * ‖g₁ - g₀‖ * ‖inv₀‖ ≤ 1 / 2) : ‖inv₁‖ ≤ 2 * ‖inv₀‖ := by
  have triangle : ‖inv₁‖ ≤ ‖inv₁ - inv₀‖ + ‖inv₀‖ := by
    simpa only [sub_add_cancel] using norm_add_le (inv₁ - inv₀) inv₀
  have absorb : ‖inv₁ - inv₀‖ ≤ ‖inv₁‖ / 2 := by
    refine (norm_inverse_sub_le g₀ g₁ inv₀ inv₁ hi₀ hi₁).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hsmall (norm_nonneg inv₁)]
  linarith only [triangle, absorb]

theorem norm_inverse_sub_le_of_small (g₀ g₁ inv₀ inv₁ : Tensor2)
    (hi₀ : compose g₀ inv₀ = identity) (hi₁ : compose inv₁ g₁ = identity)
    (hsmall : 16 * ‖g₁ - g₀‖ * ‖inv₀‖ ≤ 1 / 2) :
    ‖inv₁ - inv₀‖ ≤ 32 * ‖inv₀‖ ^ 2 * ‖g₁ - g₀‖ := by
  have inverse := norm_inverse_le_of_small g₀ g₁ inv₀ inv₁ hi₀ hi₁ hsmall
  calc
    _ ≤ 16 * ‖inv₁‖ * ‖g₁ - g₀‖ * ‖inv₀‖ := norm_inverse_sub_le g₀ g₁ inv₀ inv₁ hi₀ hi₁
    _ ≤ 16 * (2 * ‖inv₀‖) * ‖g₁ - g₀‖ * ‖inv₀‖ := by gcongr
    _ = _ := by ring

section MetricFibers

open Module
open AnalysisFormalization.Geometry.FiberMetric

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem covariant_sub (g₀ g₁ : LinearMap.BilinForm ℝ V) (b : Basis Index ℝ V) :
    covariant (g₀ - g₁) b = covariant g₀ b - covariant g₁ b := rfl

theorem covariant_compose_contravariant (g : LinearMap.BilinForm ℝ V)
    (hg : g.Nondegenerate) (hs : g.IsSymm) (b : Basis Index ℝ V) :
    compose (covariant g b) (contravariant g hg b) = identity := by
  funext i j
  exact covariant_mul_contravariant g hg hs b i j

theorem contravariant_compose_covariant (g : LinearMap.BilinForm ℝ V)
    (hg : g.Nondegenerate) (hs : g.IsSymm) (b : Basis Index ℝ V) :
    compose (contravariant g hg b) (covariant g b) = identity := by
  funext i j
  exact contravariant_mul_covariant g hg hs b i j

theorem fiber_inverse_sub_inverse (g₀ g₁ : LinearMap.BilinForm ℝ V)
    (hn₀ : g₀.Nondegenerate) (hn₁ : g₁.Nondegenerate)
    (hs₀ : g₀.IsSymm) (hs₁ : g₁.IsSymm) (b : Basis Index ℝ V) :
    contravariant g₁ hn₁ b - contravariant g₀ hn₀ b =
      compose (compose (contravariant g₁ hn₁ b) (covariant (g₀ - g₁) b))
        (contravariant g₀ hn₀ b) := by
  rw [covariant_sub]
  exact inverse_sub_inverse _ _ _ _
    (covariant_compose_contravariant g₀ hn₀ hs₀ b)
    (contravariant_compose_covariant g₁ hn₁ hs₁ b)

theorem fiber_inverse_estimates (g₀ g₁ : LinearMap.BilinForm ℝ V)
    (hn₀ : g₀.Nondegenerate) (hn₁ : g₁.Nondegenerate)
    (hs₀ : g₀.IsSymm) (hs₁ : g₁.IsSymm) (b : Basis Index ℝ V)
    (hsmall : 16 * ‖covariant g₁ b - covariant g₀ b‖ *
      ‖contravariant g₀ hn₀ b‖ ≤ 1 / 2) :
    ‖contravariant g₁ hn₁ b‖ ≤ 2 * ‖contravariant g₀ hn₀ b‖ ∧
    ‖contravariant g₁ hn₁ b - contravariant g₀ hn₀ b‖ ≤
      32 * ‖contravariant g₀ hn₀ b‖ ^ 2 * ‖covariant g₁ b - covariant g₀ b‖ := by
  have rightInverse := covariant_compose_contravariant g₀ hn₀ hs₀ b
  have leftInverse := contravariant_compose_covariant g₁ hn₁ hs₁ b
  exact ⟨norm_inverse_le_of_small _ _ _ _ rightInverse leftInverse hsmall,
    norm_inverse_sub_le_of_small _ _ _ _ rightInverse leftInverse hsmall⟩

theorem fiber_inverse_estimates_on {X : Type*} (K : Set X)
    (g₀ g₁ : X → LinearMap.BilinForm ℝ V)
    (hn₀ : ∀ x ∈ K, (g₀ x).Nondegenerate)
    (hn₁ : ∀ x ∈ K, (g₁ x).Nondegenerate)
    (hs₀ : ∀ x ∈ K, (g₀ x).IsSymm) (hs₁ : ∀ x ∈ K, (g₁ x).IsSymm)
    (b : Basis Index ℝ V) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hbase : ∀ x (hx : x ∈ K), ‖contravariant (g₀ x) (hn₀ x hx) b‖ ≤ B)
    (hdiff : ∀ x ∈ K, ‖covariant (g₁ x) b - covariant (g₀ x) b‖ ≤ ε)
    (hsmall : 16 * ε * B ≤ 1 / 2) :
    ∀ x (hx : x ∈ K),
      ‖contravariant (g₁ x) (hn₁ x hx) b‖ ≤ 2 * B ∧
      ‖contravariant (g₁ x) (hn₁ x hx) b - contravariant (g₀ x) (hn₀ x hx) b‖ ≤ 32 * B ^ 2 * ε := by
  intro x hx
  have baseBound := hbase x hx
  have perturbation := hdiff x hx
  have locallySmall : 16 * ‖covariant (g₁ x) b - covariant (g₀ x) b‖ *
      ‖contravariant (g₀ x) (hn₀ x hx) b‖ ≤ 1 / 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left perturbation (by norm_num)) baseBound
      (norm_nonneg _) (by positivity)).trans hsmall
  obtain ⟨inverse, difference⟩ := fiber_inverse_estimates (g₀ x) (g₁ x)
    (hn₀ x hx) (hn₁ x hx) (hs₀ x hx) (hs₁ x hx) b locallySmall
  refine ⟨inverse.trans (mul_le_mul_of_nonneg_left baseBound (by norm_num)), difference.trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) baseBound 2) (by norm_num)) perturbation
    (norm_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hB 2))

end MetricFibers

end AnalysisFormalization.Geometry.InversePerturbation
