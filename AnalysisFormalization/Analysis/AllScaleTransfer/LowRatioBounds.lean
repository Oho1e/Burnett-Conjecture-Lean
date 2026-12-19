module

public import AnalysisFormalization.Analysis.AllScaleTransfer.FiniteRatioIntegral
public import Mathlib.Analysis.Analytic.CPolynomial
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! # Derivative bounds and localization of the low-ratio remainder -/

set_option autoImplicit false
set_option maxHeartbeats 3300000

noncomputable section

namespace AnalysisFormalization.Analysis.LowRatio

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology Interval

private theorem iteratedFDeriv_comp_linear_open {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {D : Set F} (hD : IsOpen D)
    {f : F → G} {n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f D)
    (L : E →L[ℝ] F) {x : E} (hx : L x ∈ D) {j : ℕ} (hj : j ≤ n) :
    iteratedFDeriv ℝ j (f ∘ L) x =
      (iteratedFDeriv ℝ j f (L x)).compContinuousLinearMap (fun _ => L) := by
  have open_preimage := hD.preimage L.continuous
  rw [← iteratedFDerivWithin_of_isOpen j open_preimage hx,
    L.iteratedFDerivWithin_comp_right hf hD.uniqueDiffOn open_preimage.uniqueDiffOn hx hj,
    iteratedFDerivWithin_of_isOpen j hD hx]

private theorem norm_iteratedFDeriv_comp_linear_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {D : Set F} (hD : IsOpen D)
    {f : F → G} {n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f D)
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) {x : E} (hx : L x ∈ D) {j : ℕ} (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ j f (L x)‖ := by
  rw [iteratedFDeriv_comp_linear_open hD hf L hx hj]
  have power : (∏ _ : Fin j, ‖L‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) power)

private theorem continuousOn_open_jet {D : Set Point} (hD : IsOpen D)
    {f : Point → ℂ} {n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f D) {j : ℕ} (hj : j ≤ n) :
    ContinuousOn (iteratedFDeriv ℝ j f) D :=
  (hf.continuousOn_iteratedFDerivWithin hj hD.uniqueDiffOn).congr fun _ hz =>
    (iteratedFDerivWithin_of_isOpen j hD hz).symm

theorem remainder_jets_of_numerator {U : Set Angles} {a b : ℝ}
    (hU : IsOpen U) (ha : a < 0) (hb : 0 < b)
    (M : Point → ℂ) (χ : ℝ → ℝ) (hχ : χ 0 = 1)
    (hN : ContDiffOn ℝ 100 (numerator M χ) (Window U a b))
    (B : ℝ) (hB : ∀ j ≤ 100, ∀ z ∈ Window U a b,
      ‖iteratedFDeriv ℝ j (numerator M χ) z‖ ≤ B) :
    ContDiffOn ℝ 99 (remainder M χ) (Window U a b) ∧
      ∀ j ≤ 99, ∀ z ∈ Window U a b, ‖iteratedFDeriv ℝ j (remainder M χ) z‖ ≤ B := by
  let D := Window U a b
  let F := ratioDerivative (numerator M χ)
  let slices (t : ℝ) : Point → ℂ := F ∘ ratioScale t
  have open_D : IsOpen D := hU.prod isOpen_Ioo
  have smooth_fderiv : ContDiffOn ℝ 99 (fderiv ℝ (numerator M χ)) D :=
    hN.fderiv_of_isOpen open_D (by norm_num)
  have smooth_F : ContDiffOn ℝ 99 F D := smooth_fderiv.clm_apply contDiffOn_const
  have bound_F (j : ℕ) (hj : j ≤ 99) (z : Point) (hz : z ∈ D) : ‖iteratedFDeriv ℝ j F z‖ ≤ B := by
    have bound := norm_iteratedFDeriv_clm_apply_const
      (f := fderiv ℝ (numerator M χ)) (c := ((0 : Angles), (1 : ℝ)))
      (smooth_fderiv.contDiffAt (open_D.mem_nhds hz)) (show (j : WithTop ℕ∞) ≤ 99 by exact_mod_cast hj)
    have unit_direction : ‖((0 : Angles), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    rw [unit_direction, one_mul, norm_iteratedFDeriv_fderiv] at bound
    exact bound.trans (hB (j + 1) (by omega) z hz)
  have smooth_slice (t : ℝ) (ht : t ∈ Time) : ContDiffOn ℝ 99 (slices t) D :=
    (smooth_F.comp_continuousLinearMap (ratioScale t)).mono (ratioScale_mapsTo ha hb ht)
  have continuous_jet (j : ℕ) (hj : j ≤ 99) (z : Point) (hz : z ∈ D) :
      ContinuousOn (fun t => iteratedFDeriv ℝ j (slices t) z) Time := by
    let A := ContinuousMultilinearMap ℝ (fun _ : Fin j => Point) ℂ
    let L := Point →L[ℝ] Point
    let comp (p : (Fin j → L) × A) := p.2.compContinuousLinearMap p.1
    have continuous_comp : Continuous comp :=
      continuousOn_univ.mp (ContinuousMultilinearMap.analyticOnNhd_uncurry_compContinuousLinearMap
        (𝕜 := ℝ) (t := univ)).continuousOn
    have scaled_point : Continuous (fun t : ℝ => ratioScale t z) :=
      ratioScale_continuous.clm_apply continuous_const
    have scaled_jet : ContinuousOn (fun t => iteratedFDeriv ℝ j F (ratioScale t z)) Time :=
      (continuousOn_open_jet open_D smooth_F (by exact_mod_cast hj)).comp scaled_point.continuousOn
        (fun t ht => ratioScale_mapsTo ha hb ht hz)
    have scaled_directions : Continuous (fun t : ℝ => fun _ : Fin j => ratioScale t) :=
      continuous_pi fun _ => ratioScale_continuous
    refine (continuous_comp.continuousOn.comp (scaled_directions.continuousOn.prodMk scaled_jet)
      (mapsTo_univ _ _)).congr ?_
    intro t ht
    exact iteratedFDeriv_comp_linear_open open_D smooth_F (ratioScale t) (ratioScale_mapsTo ha hb ht hz)
      (by exact_mod_cast hj)
  have bound_slice (j : ℕ) (hj : j ≤ 99) (t : ℝ) (ht : t ∈ Time) (z : Point) (hz : z ∈ D) :
      ‖iteratedFDeriv ℝ j (slices t) z‖ ≤ B := by
    have scaled_mem := ratioScale_mapsTo ha hb ht hz
    exact (norm_iteratedFDeriv_comp_linear_le open_D smooth_F (ratioScale t) (ratioScale_norm_le ht)
      scaled_mem (show (j : WithTop ℕ∞) ≤ 99 by exact_mod_cast hj)).trans (bound_F j hj _ scaled_mem)
  obtain ⟨smooth_average, _, bound_average⟩ :=
    timeAverage_contDiffOn_and_jets open_D 99 slices (fun _ => B) smooth_slice continuous_jet bound_slice
  have same_average : EqOn (remainder M χ) (timeAverage slices) D := by
    intro z hz
    rw [remainder_eq_integral hU ha hb M χ hχ (hN.of_le (by norm_num)) hz, timeAverage,
      intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    rfl
  refine ⟨smooth_average.congr same_average, ?_⟩
  intro j hj z hz
  rw [← iteratedFDerivWithin_of_isOpen j open_D hz, iteratedFDerivWithin_congr same_average hz j,
    iteratedFDerivWithin_of_isOpen j open_D hz]
  exact bound_average j hj z hz

private theorem cutoff_uniform_bound (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (a b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j ≤ 100, ∀ r ∈ Icc a b, ‖iteratedFDeriv ℝ j χ r‖ ≤ K := by
  have bounded (j : Fin 101) :
      ∃ K : ℝ, ∀ r ∈ Icc a b, ‖iteratedFDeriv ℝ j.val χ r‖ ≤ K := by
    have continuous_jet : Continuous (iteratedFDeriv ℝ j.val χ) :=
      hχ.continuous_iteratedFDeriv (by exact_mod_cast (show (j.val : ℕ∞) ≤ ⊤ from le_top))
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image continuous_jet.norm.continuousOn
    exact ⟨K, fun r hr => hK (mem_image_of_mem _ hr)⟩
  choose K bound using bounded
  let positive_part (i : Fin 101) := max (K i) 0
  have nonnegative (i : Fin 101) : 0 ≤ positive_part i := le_max_right _ _
  refine ⟨∑ i : Fin 101, positive_part i, Finset.sum_nonneg (fun i _ => nonnegative i), ?_⟩
  intro j hj r hr
  let i : Fin 101 := ⟨j, by omega⟩
  exact (bound i r hr).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun k _ => nonnegative k) (Finset.mem_univ i)))

private theorem numerator_jets {U : Set Angles} {a b : ℝ}
    (hU : IsOpen U) (ha : a < 0) (hb : 0 < b) (M : Point → ℂ) (χ : ℝ → ℝ)
    (hM : ContDiffOn ℝ 100 M (Window U a b)) (hχ : ContDiff ℝ ∞ χ)
    (A K : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (boundM : ∀ j ≤ 100, ∀ z ∈ Window U a b, ‖iteratedFDeriv ℝ j M z‖ ≤ A)
    (boundχ : ∀ j ≤ 100, ∀ r ∈ Icc a b, ‖iteratedFDeriv ℝ j χ r‖ ≤ K) :
    ContDiffOn ℝ 100 (numerator M χ) (Window U a b) ∧
      ∀ j ≤ 100, ∀ z ∈ Window U a b,
        ‖iteratedFDeriv ℝ j (numerator M χ) z‖ ≤ (1 + 2 ^ 100 * K) * A := by
  let D := Window U a b
  let R := ContinuousLinearMap.snd ℝ Angles ℝ
  let f : Point → ℝ := χ ∘ R
  let g : Point → ℂ := M ∘ ratioScale 0
  let p (z : Point) := f z • g z
  have open_D : IsOpen D := hU.prod isOpen_Ioo
  have zero_maps : MapsTo (ratioScale 0) D D := ratioScale_mapsTo ha hb ⟨le_rfl, zero_le_one⟩
  have finite_order (i : ℕ) : (i : WithTop ℕ∞) ≤ ∞ := by
    exact_mod_cast (show (i : ℕ∞) ≤ ⊤ from le_top)
  have smooth_f : ContDiffOn ℝ 100 f D :=
    ((hχ.of_le (finite_order 100)).comp_continuousLinearMap (g := R)).contDiffOn
  have smooth_g : ContDiffOn ℝ 100 g D := (hM.comp_continuousLinearMap (ratioScale 0)).mono zero_maps
  have smooth_p : ContDiffOn ℝ 100 p D := smooth_f.smul smooth_g
  have numerator_eq : numerator M χ = fun z => M z - p z := by
    funext z
    simp [numerator, endpoint, p, f, g, R, Function.comp_def]
  refine ⟨by rw [numerator_eq]; exact hM.sub smooth_p, ?_⟩
  intro j hj z hz
  have order_j : (j : WithTop ℕ∞) ≤ 100 := by exact_mod_cast hj
  have R_norm : ‖R‖ ≤ 1 := R.opNorm_le_bound zero_le_one fun w => by
    change ‖w.2‖ ≤ 1 * ‖w‖
    simpa only [one_mul] using norm_snd_le w
  have bound_f (i : ℕ) (hi : i ≤ j) : ‖iteratedFDerivWithin ℝ i f D z‖ ≤ K := by
    rw [iteratedFDerivWithin_of_isOpen i open_D hz]
    exact (norm_iteratedFDeriv_comp_linear_le isOpen_univ hχ.contDiffOn R
      R_norm (mem_univ _) (finite_order i)).trans (boundχ i (hi.trans hj) z.2 ⟨hz.2.1.le, hz.2.2.le⟩)
  have bound_g (i : ℕ) (hi : i ≤ j) : ‖iteratedFDerivWithin ℝ i g D z‖ ≤ A := by
    rw [iteratedFDerivWithin_of_isOpen i open_D hz]
    exact (norm_iteratedFDeriv_comp_linear_le open_D hM (ratioScale 0)
      (ratioScale_norm_le ⟨le_rfl, zero_le_one⟩) (zero_maps hz) (by exact_mod_cast (hi.trans hj))).trans
        (boundM i (hi.trans hj) _ (zero_maps hz))
  have bound_p : ‖iteratedFDeriv ℝ j p z‖ ≤ (2 : ℝ) ^ j * K * A := by
    rw [← iteratedFDerivWithin_of_isOpen j open_D hz]
    refine (norm_iteratedFDerivWithin_smul_le smooth_f smooth_g open_D.uniqueDiffOn hz order_j).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * K * A := by
        apply Finset.sum_le_sum
        intro i hi
        have index_bound : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (bound_f i index_bound) (by positivity))
          (bound_g (j - i) (Nat.sub_le j i)) (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        norm_cast
        rw [Nat.sum_range_choose]
  have derivative_eq : iteratedFDeriv ℝ j (numerator M χ) z =
      iteratedFDeriv ℝ j M z - iteratedFDeriv ℝ j p z := by
    have smooth_neg : ContDiffAt ℝ j (-p) z := ((smooth_p.of_le order_j).contDiffAt (open_D.mem_nhds hz)).neg
    rw [numerator_eq, show (fun w => M w - p w) = M + -p from rfl,
      iteratedFDeriv_add_apply ((hM.of_le order_j).contDiffAt (open_D.mem_nhds hz)) smooth_neg,
      iteratedFDeriv_neg_apply, sub_eq_add_neg]
  rw [derivative_eq]
  have power_bound : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (100 : ℕ) :=
    pow_le_pow_right₀ (by norm_num) hj
  have product_bound : (2 : ℝ) ^ j * K * A ≤ (2 : ℝ) ^ (100 : ℕ) * K * A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right power_bound hK) hA
  calc
    _ ≤ ‖iteratedFDeriv ℝ j M z‖ + ‖iteratedFDeriv ℝ j p z‖ := norm_sub_le _ _
    _ ≤ A + (2 : ℝ) ^ j * K * A := add_le_add (boundM j hj z hz) bound_p
    _ ≤ A + (2 : ℝ) ^ 100 * K * A := add_le_add le_rfl product_bound
    _ = _ := by rw [add_mul, one_mul]

/-- The fixed cutoff and ratio window determine a common remainder bound
through order 99 from the input bound through order 100. -/
theorem exists_remainder_budget (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hone : χ 0 = 1)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Set Angles}, IsOpen U → ∀ (M : Point → ℂ) (A : ℝ),
      0 ≤ A → ContDiffOn ℝ 100 M (Window U a b) →
      (∀ j ≤ 100, ∀ z ∈ Window U a b, ‖iteratedFDeriv ℝ j M z‖ ≤ A) →
      ContDiffOn ℝ 99 (remainder M χ) (Window U a b) ∧
        ∀ j ≤ 99, ∀ z ∈ Window U a b, ‖iteratedFDeriv ℝ j (remainder M χ) z‖ ≤ C * A := by
  obtain ⟨K, K_nonneg, bound⟩ := cutoff_uniform_bound χ hχ a b
  refine ⟨1 + 2 ^ 100 * K, by positivity, ?_⟩
  intro U hU M A hA hM bound_M
  obtain ⟨smooth_numerator, bound_numerator⟩ := numerator_jets hU ha hb M χ hM hχ A K hA K_nonneg bound_M bound
  exact remainder_jets_of_numerator hU ha hb M χ hone smooth_numerator _ bound_numerator

/-- A smooth ratio cutoff equal to one near zero with closed support
inside the prescribed symmetric interval. -/
theorem exists_fixed_ratio_cutoff {R : ℝ} (hR : 0 < R) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ χ =ᶠ[𝓝 (0 : ℝ)] 1 ∧
      tsupport χ ⊆ Icc (-R) R := by
  let χ : ContDiffBump (0 : ℝ) := ⟨R / 2, R, by positivity, by linarith⟩
  refine ⟨χ, χ.contDiff, χ.eventuallyEq_one, ?_⟩
  rw [χ.tsupport_eq]
  intro r hr
  have member := Metric.mem_closedBall.mp hr
  simpa [Real.dist_eq, abs_le, χ] using member

theorem remainder_fixed_ratio_support (M : Point → ℂ) (χ : ℝ → ℝ) (hχ : χ 0 = 1)
    {S : Set ℝ} (hM : tsupport M ⊆ Prod.snd ⁻¹' S) (hs : tsupport χ ⊆ S) :
    tsupport (remainder M χ) ⊆ Prod.snd ⁻¹' S :=
  (remainder_tsupport_subset M χ hχ).trans (union_subset hM fun _ h => hs h.1)

end AnalysisFormalization.Analysis.LowRatio
