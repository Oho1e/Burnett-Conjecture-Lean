module

public import AnalysisFormalization.Geometry.InverseField

@[expose] public section

/-! # Uniform convergence of genuine inverse metric fields on a compact set -/

noncomputable section

namespace AnalysisFormalization.Geometry.InverseSequence

open AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry.FiberMetric
open AnalysisFormalization.Geometry.InverseField
open Filter Module
open scoped Topology

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem continuous_inverseMetric_restrict {X : Type*} [TopologicalSpace X]
    (g : X → LinearMap.BilinForm ℝ V) (b : Basis Index ℝ V) (K : Set X)
    (hc : ContinuousOn (fun x => covariant (g x) b) K)
    (hn : ∀ x ∈ K, (g x).Nondegenerate) (hs : ∀ x ∈ K, (g x).IsSymm) :
    Continuous (fun x : K => contravariant (g x) (hn x x.property) b) := by
  have eq : (fun x : K => matrixInverse (covariant (g x) b)) =
      (fun x : K => contravariant (g x) (hn x x.property) b) :=
    funext fun x => matrixInverse_covariant (g x) (hn x x.property) (hs x x.property) b
  exact eq ▸ (continuousOn_inverseMetric g b K hc hn hs).domRestrict

/-- A single inverse bound works for the limit and for the eventual estimates on the approximants. -/
theorem compact_uniform_inverseMetric {ι X : Type*} [TopologicalSpace X]
    (p : Filter ι) (g : X → LinearMap.BilinForm ℝ V)
    (gₙ : ι → X → LinearMap.BilinForm ℝ V) (b : Basis Index ℝ V) (K : Set X)
    (hK : IsCompact K) (hc : ContinuousOn (fun x => covariant (g x) b) K)
    (hn : ∀ x ∈ K, (g x).Nondegenerate) (hs : ∀ x ∈ K, (g x).IsSymm)
    (hnₙ : ∀ n x, x ∈ K → (gₙ n x).Nondegenerate)
    (hsₙ : ∀ n x, x ∈ K → (gₙ n x).IsSymm)
    (hu : TendstoUniformlyOn (fun n x => covariant (gₙ n x) b)
      (fun x => covariant (g x) b) p K) :
    ∃ B > 0, (∀ x (hx : x ∈ K), ‖contravariant (g x) (hn x hx) b‖ ≤ B) ∧
      (∀ᶠ n in p, ∀ x (hx : x ∈ K),
        16 * ‖covariant (gₙ n x) b - covariant (g x) b‖ *
            ‖contravariant (g x) (hn x hx) b‖ ≤ 1 / 2 ∧
        ‖contravariant (gₙ n x) (hnₙ n x hx) b‖ ≤ 2 * B ∧
        ‖contravariant (gₙ n x) (hnₙ n x hx) b - contravariant (g x) (hn x hx) b‖ ≤
          32 * B ^ 2 * ‖covariant (gₙ n x) b - covariant (g x) b‖) ∧
      TendstoUniformly
        (fun n (x : K) => contravariant (gₙ n x) (hnₙ n x x.property) b)
        (fun x : K => contravariant (g x) (hn x x.property) b) p := by
  let A (x : X) := covariant (g x) b
  let Aₙ (n : ι) (x : X) := covariant (gₙ n x) b
  have det_A (x : X) (hx : x ∈ K) : Matrix.det (A x) ≠ 0 :=
    det_covariant_ne_zero (g x) (hn x hx) (hs x hx) b
  have det_Aₙ (n : ι) (x : X) (hx : x ∈ K) : Matrix.det (Aₙ n x) ≠ 0 :=
    det_covariant_ne_zero (gₙ n x) (hnₙ n x hx) (hsₙ n x hx) b
  obtain ⟨B, positive, bound, estimates, limit⟩ := compact_uniform_inverse p A Aₙ K hK hc det_A det_Aₙ hu
  have limit_eq (x : X) (hx : x ∈ K) :
      matrixInverse (A x) = contravariant (g x) (hn x hx) b :=
    matrixInverse_covariant (g x) (hn x hx) (hs x hx) b
  have term_eq (n : ι) (x : X) (hx : x ∈ K) :
      matrixInverse (Aₙ n x) = contravariant (gₙ n x) (hnₙ n x hx) b :=
    matrixInverse_covariant (gₙ n x) (hnₙ n x hx) (hsₙ n x hx) b
  have inverse_bound (x : X) (hx : x ∈ K) : ‖contravariant (g x) (hn x hx) b‖ ≤ B := by
    rw [← limit_eq x hx]
    exact bound x hx
  refine ⟨B, positive, inverse_bound, ?_, ?_⟩
  · filter_upwards [estimates, eventually_small_perturbation p A Aₙ K positive hu] with n hnEst hsmall
    intro x hx
    have point_est := hnEst x hx
    rw [term_eq n x hx, limit_eq x hx] at point_est
    refine ⟨?_, point_est.1, point_est.2⟩
    exact (mul_le_mul_of_nonneg_left (inverse_bound x hx) (by positivity)).trans (hsmall x hx)
  · have restricted := tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp limit
    change TendstoUniformly (fun n (x : K) => matrixInverse (Aₙ n x)) (fun x : K => matrixInverse (A x)) p
      at restricted
    have sequence_eq : (fun n (x : K) => matrixInverse (Aₙ n x)) =
        (fun n (x : K) => contravariant (gₙ n x) (hnₙ n x x.property) b) :=
      funext fun n => funext fun x => term_eq n x x.property
    have background_eq : (fun x : K => matrixInverse (A x)) =
        (fun x : K => contravariant (g x) (hn x x.property) b) :=
      funext fun x => limit_eq x x.property
    rwa [sequence_eq, background_eq] at restricted

end AnalysisFormalization.Geometry.InverseSequence
