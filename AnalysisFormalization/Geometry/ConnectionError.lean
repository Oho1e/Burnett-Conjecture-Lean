module

public import AnalysisFormalization.Geometry.ConnectionDifference
public import AnalysisFormalization.Geometry.InversePerturbation

@[expose] public section

/-! # Uniform bounds for the nonlinear error in a connection difference -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Geometry.ConnectionError

open AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry.ConnectionDifference
open AnalysisFormalization.Geometry.InversePerturbation
open scoped BigOperators Topology
open Filter

theorem abs_firstJet_entry_le_norm (J : FirstJet) (i j k : Index) : |J i j k| ≤ ‖J‖ := by
  calc
    |J i j k| = ‖J i j k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖J i j‖ := norm_le_pi_norm (J i j) k
    _ ≤ ‖J i‖ := norm_le_pi_norm (J i) j
    _ ≤ ‖J‖ := norm_le_pi_norm J i

theorem norm_connection_le_of_entries (A : Connection) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i j k, |A i j k| ≤ C) : ‖A‖ ≤ C := by
  refine (pi_norm_le_iff_of_nonneg hC).mpr fun i => (pi_norm_le_iff_of_nonneg hC).mpr fun j =>
    (pi_norm_le_iff_of_nonneg hC).mpr fun k => ?_
  rw [Real.norm_eq_abs]
  exact h i j k

theorem abs_koszul_le (J : FirstJet) (b c d : Index) :
    |koszul J b c d| ≤ (3/2 : ℝ) * ‖J‖ := by
  have first := abs_le.mp (abs_firstJet_entry_le_norm J b c d)
  have second := abs_le.mp (abs_firstJet_entry_le_norm J c b d)
  have third := abs_le.mp (abs_firstJet_entry_le_norm J d b c)
  refine abs_le.mpr ⟨?_, ?_⟩ <;> unfold koszul
  · linarith only [first.1, second.1, third.2]
  · linarith only [first.2, second.2, third.1]

theorem norm_christoffel_le (G : Tensor2) (J : FirstJet) :
    ‖christoffel G J‖ ≤ 6 * ‖G‖ * ‖J‖ := by
  refine norm_connection_le_of_entries _ (by positivity) fun a b c => ?_
  calc
    |christoffel G J a b c| ≤ ∑ d, |G a d| * |koszul J b c d| := by
      simpa only [christoffel, Real.norm_eq_abs, abs_mul] using
        norm_sum_le Finset.univ (fun d : Index => G a d * koszul J b c d)
    _ ≤ ∑ _ : Index, ‖G‖ * ((3/2 : ℝ) * ‖J‖) := by
      refine Finset.sum_le_sum fun d _ => ?_
      exact mul_le_mul (abs_entry_le_norm G a d) (abs_koszul_le J b c d)
        (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem christoffel_sub_inverse_slot (G₁ G₀ : Tensor2) (J : FirstJet) :
    christoffel G₁ J - christoffel G₀ J = christoffel (G₁ - G₀) J := by
  funext a b c
  simp only [christoffel, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

def metricConnectionError
    (g₀ g₁ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (x : CoordinateSpace) (hn₀ : (g₀ x).Nondegenerate) (hn₁ : (g₁ x).Nondegenerate) : Connection :=
  (metricConnection g₁ x hn₁ - metricConnection g₀ x hn₀) -
    christoffel (metricInverse (g₀ x) hn₀) (perturbationCovariantJet g₀ g₁ x hn₀)

theorem metricConnectionError_eq
    (g₀ g₁ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (x : CoordinateSpace) (hn₀ : (g₀ x).Nondegenerate) (hn₁ : (g₁ x).Nondegenerate)
    (hs₀ : ∀ᶠ y in 𝓝 x, (g₀ y).IsSymm) (hs₁ : ∀ᶠ y in 𝓝 x, (g₁ y).IsSymm)
    (hd₀ : DifferentiableComponentsAt (metricComponents g₀) x)
    (hd₁ : DifferentiableComponentsAt (metricComponents g₁) x) :
    metricConnectionError g₀ g₁ x hn₀ hn₁ =
      christoffel (metricInverse (g₁ x) hn₁ - metricInverse (g₀ x) hn₀)
        (perturbationCovariantJet g₀ g₁ x hn₀) := by
  have difference : metricConnection g₁ x hn₁ - metricConnection g₀ x hn₀ =
      christoffel (metricInverse (g₁ x) hn₁) (perturbationCovariantJet g₀ g₁ x hn₀) :=
    funext fun a => funext fun b => funext fun c =>
      metricConnection_difference g₀ g₁ x hn₀ hn₁ hs₀ hs₁ hd₀ hd₁ a b c
  rw [metricConnectionError, difference, christoffel_sub_inverse_slot]

theorem norm_metricConnectionError_le
    (g₀ g₁ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (x : CoordinateSpace) (hn₀ : (g₀ x).Nondegenerate) (hn₁ : (g₁ x).Nondegenerate)
    (hs₀ : ∀ᶠ y in 𝓝 x, (g₀ y).IsSymm) (hs₁ : ∀ᶠ y in 𝓝 x, (g₁ y).IsSymm)
    (hd₀ : DifferentiableComponentsAt (metricComponents g₀) x)
    (hd₁ : DifferentiableComponentsAt (metricComponents g₁) x) :
    ‖metricConnectionError g₀ g₁ x hn₀ hn₁‖ ≤
      6 * ‖metricInverse (g₁ x) hn₁ - metricInverse (g₀ x) hn₀‖ *
        ‖perturbationCovariantJet g₀ g₁ x hn₀‖ := by
  rw [metricConnectionError_eq g₀ g₁ x hn₀ hn₁ hs₀ hs₁ hd₀ hd₁]
  exact norm_christoffel_le _ _

theorem norm_metricConnectionError_le_of_small
    (g₀ g₁ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (x : CoordinateSpace) (hn₀ : (g₀ x).Nondegenerate) (hn₁ : (g₁ x).Nondegenerate)
    (hs₀ : ∀ᶠ y in 𝓝 x, (g₀ y).IsSymm) (hs₁ : ∀ᶠ y in 𝓝 x, (g₁ y).IsSymm)
    (hd₀ : DifferentiableComponentsAt (metricComponents g₀) x)
    (hd₁ : DifferentiableComponentsAt (metricComponents g₁) x)
    (hsmall : 16 * ‖metricComponents g₁ x - metricComponents g₀ x‖ *
      ‖metricInverse (g₀ x) hn₀‖ ≤ 1/2) :
    ‖metricConnectionError g₀ g₁ x hn₀ hn₁‖ ≤
      192 * ‖metricInverse (g₀ x) hn₀‖^2 * ‖metricComponents g₁ x - metricComponents g₀ x‖ *
        ‖perturbationCovariantJet g₀ g₁ x hn₀‖ := by
  have inverseDifference := (fiber_inverse_estimates (g₀ x) (g₁ x) hn₀ hn₁
    hs₀.self_of_nhds hs₁.self_of_nhds coordinateBasis hsmall).2
  calc
    _ ≤ 6 * ‖metricInverse (g₁ x) hn₁ - metricInverse (g₀ x) hn₀‖ *
        ‖perturbationCovariantJet g₀ g₁ x hn₀‖ :=
      norm_metricConnectionError_le g₀ g₁ x hn₀ hn₁ hs₀ hs₁ hd₀ hd₁
    _ ≤ 6 * (32 * ‖metricInverse (g₀ x) hn₀‖^2 *
        ‖metricComponents g₁ x - metricComponents g₀ x‖) *
        ‖perturbationCovariantJet g₀ g₁ x hn₀‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left inverseDifference (by norm_num)) (norm_nonneg _)
    _ = _ := by ring

theorem norm_metricConnectionError_le_on
    (K : Set CoordinateSpace)
    (g₀ g₁ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hn₀ : ∀ x ∈ K, (g₀ x).Nondegenerate) (hn₁ : ∀ x ∈ K, (g₁ x).Nondegenerate)
    (hs₀ : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, (g₀ y).IsSymm)
    (hs₁ : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, (g₁ y).IsSymm)
    (hd₀ : ∀ x ∈ K, DifferentiableComponentsAt (metricComponents g₀) x)
    (hd₁ : ∀ x ∈ K, DifferentiableComponentsAt (metricComponents g₁) x)
    {B H : ℝ}
    (hbase : ∀ x (hx : x ∈ K), ‖metricInverse (g₀ x) (hn₀ x hx)‖ ≤ B)
    (hjet : ∀ x (hx : x ∈ K), ‖perturbationCovariantJet g₀ g₁ x (hn₀ x hx)‖ ≤ H)
    (hsmall : ∀ x (hx : x ∈ K), 16 * ‖metricComponents g₁ x - metricComponents g₀ x‖ *
      ‖metricInverse (g₀ x) (hn₀ x hx)‖ ≤ 1/2) :
    ∀ x (hx : x ∈ K), ‖metricConnectionError g₀ g₁ x (hn₀ x hx) (hn₁ x hx)‖ ≤
      (192 * B^2 * H) * ‖metricComponents g₁ x - metricComponents g₀ x‖ := by
  intro x hx
  have baseBound := hbase x hx
  have jetBound := hjet x hx
  calc
    _ ≤ 192 * ‖metricInverse (g₀ x) (hn₀ x hx)‖^2 *
        ‖metricComponents g₁ x - metricComponents g₀ x‖ *
        ‖perturbationCovariantJet g₀ g₁ x (hn₀ x hx)‖ :=
      norm_metricConnectionError_le_of_small g₀ g₁ x (hn₀ x hx) (hn₁ x hx)
        (hs₀ x hx) (hs₁ x hx) (hd₀ x hx) (hd₁ x hx) (hsmall x hx)
    _ ≤ 192 * B^2 * ‖metricComponents g₁ x - metricComponents g₀ x‖ * H := by gcongr
    _ = _ := by ring

def metricConnectionErrorOn (K : Set CoordinateSpace)
    (g₀ g₁ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hn₀ : ∀ x ∈ K, (g₀ x).Nondegenerate) (hn₁ : ∀ x ∈ K, (g₁ x).Nondegenerate) :
    CoordinateSpace → Connection := by
  classical
  exact fun x => if hx : x ∈ K then
    metricConnectionError g₀ g₁ x (hn₀ x hx) (hn₁ x hx) else 0

@[simp] theorem metricConnectionErrorOn_of_mem (K : Set CoordinateSpace)
    (g₀ g₁ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hn₀ : ∀ x ∈ K, (g₀ x).Nondegenerate) (hn₁ : ∀ x ∈ K, (g₁ x).Nondegenerate)
    {x : CoordinateSpace} (hx : x ∈ K) :
    metricConnectionErrorOn K g₀ g₁ hn₀ hn₁ x =
      metricConnectionError g₀ g₁ x (hn₀ x hx) (hn₁ x hx) := by
  classical
  exact dite_eq_left hx

theorem tendstoUniformlyOn_zero_of_eventually_norm_le_dist
    {X A Z : Type*} [NormedAddCommGroup A] [PseudoMetricSpace Z]
    {K : Set X} {F : ℕ → X → A} {G : ℕ → X → Z} {g : X → Z}
    (hG : TendstoUniformlyOn G g atTop K) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ n in atTop, ∀ x ∈ K, ‖F n x‖ ≤ C * dist (G n x) (g x)) :
    TendstoUniformlyOn F (fun _ => 0) atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let δ := ε / (C + 1)
  have positive : 0 < C + 1 := by positivity
  have hδ : 0 < δ := div_pos hε positive
  have scale : δ * (C + 1) = ε := div_mul_cancel₀ ε positive.ne'
  have small : C * δ < ε := by nlinarith only [scale, hδ]
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hG δ hδ, hbound] with n near error x hx
  have distance : dist (G n x) (g x) ≤ δ := by simpa only [dist_comm] using (near x hx).le
  rw [dist_zero_left]
  exact (error x hx).trans_lt ((mul_le_mul_of_nonneg_left distance hC).trans_lt small)

theorem metricConnectionError_tendstoUniformlyOn
    (K : Set CoordinateSpace)
    (g₀ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (g : ℕ → CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (hn₀ : ∀ x ∈ K, (g₀ x).Nondegenerate)
    (hn : ∀ n x, x ∈ K → (g n x).Nondegenerate)
    (hs₀ : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, (g₀ y).IsSymm)
    (hs : ∀ n x, x ∈ K → ∀ᶠ y in 𝓝 x, (g n y).IsSymm)
    (hd₀ : ∀ x ∈ K, DifferentiableComponentsAt (metricComponents g₀) x)
    (hd : ∀ n x, x ∈ K → DifferentiableComponentsAt (metricComponents (g n)) x)
    {B H : ℝ} (hH : 0 ≤ H)
    (hbase : ∀ x (hx : x ∈ K), ‖metricInverse (g₀ x) (hn₀ x hx)‖ ≤ B)
    (hjet : ∀ᶠ n in atTop, ∀ x (hx : x ∈ K),
      ‖perturbationCovariantJet g₀ (g n) x (hn₀ x hx)‖ ≤ H)
    (hsmall : ∀ᶠ n in atTop, ∀ x (hx : x ∈ K),
      16 * ‖metricComponents (g n) x - metricComponents g₀ x‖ *
        ‖metricInverse (g₀ x) (hn₀ x hx)‖ ≤ 1/2)
    (hconv : TendstoUniformlyOn (fun n => metricComponents (g n)) (metricComponents g₀) atTop K) :
    TendstoUniformlyOn (fun n => metricConnectionErrorOn K g₀ (g n) hn₀ (hn n))
      (fun _ => 0) atTop K := by
  refine tendstoUniformlyOn_zero_of_eventually_norm_le_dist hconv
    (C := 192 * B^2 * H) (by positivity) ?_
  filter_upwards [hjet, hsmall] with n jet small x hx
  rw [metricConnectionErrorOn_of_mem _ _ _ _ _ hx, dist_eq_norm]
  exact norm_metricConnectionError_le_on K g₀ (g n) hn₀ (hn n) hs₀ (hs n) hd₀ (hd n)
    hbase jet small x hx

end AnalysisFormalization.Geometry.ConnectionError
