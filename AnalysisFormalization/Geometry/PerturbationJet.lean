module

public import AnalysisFormalization.Geometry.ConnectionError

@[expose] public section

/-! # Covariant perturbation jets from coordinate first derivatives -/

noncomputable section

namespace AnalysisFormalization.Geometry.PerturbationJet

open AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry.ConnectionDifference
open AnalysisFormalization.Geometry.ConnectionError
open AnalysisFormalization.Geometry.InversePerturbation
open Filter
open scoped BigOperators Topology

theorem abs_connection_contract_le (Γ : Connection) (h : Tensor2) (b c d : Index) :
    |∑ e, Γ e b c * h e d| ≤ 4 * ‖Γ‖ * ‖h‖ := by
  calc
    _ ≤ ∑ e, |Γ e b c * h e d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Index, ‖Γ‖ * ‖h‖ := by
      refine Finset.sum_le_sum fun e _ => ?_
      rw [abs_mul]
      exact mul_le_mul (abs_firstJet_entry_le_norm Γ e b c) (abs_entry_le_norm h e d)
        (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem abs_connection_contract_right_le (Γ : Connection) (h : Tensor2) (b c d : Index) :
    |∑ e, Γ e b d * h c e| ≤ 4 * ‖Γ‖ * ‖h‖ := by
  calc
    _ ≤ ∑ e, |Γ e b d * h c e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Index, ‖Γ‖ * ‖h‖ := by
      refine Finset.sum_le_sum fun e _ => ?_
      rw [abs_mul]
      exact mul_le_mul (abs_firstJet_entry_le_norm Γ e b d) (abs_entry_le_norm h c e)
        (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem norm_covariantJet_le (Γ : Connection) (h : Tensor2) (dh : FirstJet) :
    ‖covariantJet Γ h dh‖ ≤ ‖dh‖ + 8 * ‖Γ‖ * ‖h‖ := by
  apply norm_connection_le_of_entries _ (by positivity)
  intro b c d
  have left := abs_sub (dh b c d) (∑ e, Γ e b c * h e d)
  have right := abs_sub (dh b c d - ∑ e, Γ e b c * h e d) (∑ e, Γ e b d * h c e)
  have entry := abs_firstJet_entry_le_norm dh b c d
  have left_bound := abs_connection_contract_le Γ h b c d
  have right_bound := abs_connection_contract_right_le Γ h b c d
  unfold covariantJet
  linarith

def backgroundConnectionOn (K : Set CoordinateSpace)
    (g₀ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hn₀ : ∀ x ∈ K, (g₀ x).Nondegenerate) : CoordinateSpace → Connection := by
  classical
  exact fun x => if hx : x ∈ K then metricConnection g₀ x (hn₀ x hx) else 0

@[simp] theorem backgroundConnectionOn_of_mem (K : Set CoordinateSpace)
    (g₀ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hn₀ : ∀ x ∈ K, (g₀ x).Nondegenerate) {x : CoordinateSpace} (hx : x ∈ K) :
    backgroundConnectionOn K g₀ hn₀ x = metricConnection g₀ x (hn₀ x hx) := by
  classical
  exact dite_eq_left hx

theorem exists_pos_bound_backgroundConnection (K : Set CoordinateSpace)
    (g₀ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hn₀ : ∀ x ∈ K, (g₀ x).Nondegenerate) (hK : IsCompact K)
    (hc : ContinuousOn (backgroundConnectionOn K g₀ hn₀) K) :
    ∃ G : ℝ, 0 < G ∧ ∀ x (hx : x ∈ K), ‖metricConnection g₀ x (hn₀ x hx)‖ ≤ G := by
  obtain ⟨G, positive, bound⟩ := (hK.image_of_continuousOn hc).isBounded.exists_pos_norm_le
  refine ⟨G, positive, fun x hx => ?_⟩
  rw [← backgroundConnectionOn_of_mem K g₀ hn₀ hx]
  exact bound _ (Set.mem_image_of_mem _ hx)

theorem eventually_bound_perturbationCovariantJet
    (K : Set CoordinateSpace)
    (g₀ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (g : ℕ → CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hn₀ : ∀ x ∈ K, (g₀ x).Nondegenerate) {D G : ℝ} (hG : 0 ≤ G)
    (hΓ : ∀ x (hx : x ∈ K), ‖metricConnection g₀ x (hn₀ x hx)‖ ≤ G)
    (hraw : ∀ᶠ n in atTop, ∀ x ∈ K,
      ‖coordinateJet (fun y => metricComponents (g n) y - metricComponents g₀ y) x‖ ≤ D)
    (hconv : TendstoUniformlyOn (fun n => metricComponents (g n)) (metricComponents g₀) atTop K) :
    ∀ᶠ n in atTop, ∀ x (hx : x ∈ K),
      ‖perturbationCovariantJet g₀ (g n) x (hn₀ x hx)‖ ≤ D + 8 * G := by
  have small := Metric.tendstoUniformlyOn_iff.mp hconv 1 zero_lt_one
  filter_upwards [hraw, small] with n derivative near x hx
  let h := metricComponents (g n) x - metricComponents g₀ x
  let dh := coordinateJet (fun y => metricComponents (g n) y - metricComponents g₀ y) x
  let Γ := metricConnection g₀ x (hn₀ x hx)
  have norm_h : ‖h‖ ≤ 1 := by
    have d := near x hx
    rw [dist_comm, dist_eq_norm] at d
    exact d.le
  have product : 8 * ‖Γ‖ * ‖h‖ ≤ 8 * G := by
    have mul_bound : ‖Γ‖ * ‖h‖ ≤ G * 1 :=
      mul_le_mul (hΓ x hx) norm_h (norm_nonneg _) hG
    nlinarith only [mul_bound]
  change ‖covariantJet Γ h dh‖ ≤ D + 8 * G
  exact (norm_covariantJet_le Γ h dh).trans (add_le_add (derivative x hx) product)

/-- Uniform convergence of the connection error follows from a bound on the raw first jet. -/
theorem metricConnectionError_tendstoUniformlyOn_of_rawJet
    (K : Set CoordinateSpace) (hK : IsCompact K)
    (g₀ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (g : ℕ → CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hn₀ : ∀ x ∈ K, (g₀ x).Nondegenerate)
    (hn : ∀ n x, x ∈ K → (g n x).Nondegenerate)
    (hs₀ : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, (g₀ y).IsSymm)
    (hs : ∀ n x, x ∈ K → ∀ᶠ y in 𝓝 x, (g n y).IsSymm)
    (hd₀ : ∀ x ∈ K, DifferentiableComponentsAt (metricComponents g₀) x)
    (hd : ∀ n x, x ∈ K → DifferentiableComponentsAt (metricComponents (g n)) x)
    (hcΓ : ContinuousOn (backgroundConnectionOn K g₀ hn₀) K)
    {B D : ℝ} (hD : 0 ≤ D)
    (hbase : ∀ x (hx : x ∈ K), ‖metricInverse (g₀ x) (hn₀ x hx)‖ ≤ B)
    (hsmall : ∀ᶠ n in atTop, ∀ x (hx : x ∈ K),
      16 * ‖metricComponents (g n) x - metricComponents g₀ x‖ *
        ‖metricInverse (g₀ x) (hn₀ x hx)‖ ≤ 1/2)
    (hraw : ∀ᶠ n in atTop, ∀ x ∈ K,
      ‖coordinateJet (fun y => metricComponents (g n) y - metricComponents g₀ y) x‖ ≤ D)
    (hconv : TendstoUniformlyOn (fun n => metricComponents (g n)) (metricComponents g₀) atTop K) :
    TendstoUniformlyOn (fun n => metricConnectionErrorOn K g₀ (g n) hn₀ (hn n))
      (fun _ => 0) atTop K := by
  obtain ⟨G, positive, bound⟩ := exists_pos_bound_backgroundConnection K g₀ hn₀ hK hcΓ
  exact metricConnectionError_tendstoUniformlyOn K g₀ g hn₀ hn hs₀ hs hd₀ hd
    (H := D + 8 * G) (by positivity) hbase
    (eventually_bound_perturbationCovariantJet K g₀ g hn₀ positive.le bound hraw hconv) hsmall hconv

end AnalysisFormalization.Geometry.PerturbationJet
