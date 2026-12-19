module

public import AnalysisFormalization.Analysis.AngularCaps.ParabolicProfileJets
public import AnalysisFormalization.Analysis.AngularCaps.SmoothCapSupport

@[expose] public section

/-! # Derivative estimates for actual enlarged cap multipliers -/

set_option autoImplicit false
set_option maxHeartbeats 14000000

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Set Filter Function
open scoped ContDiff Topology BigOperators

theorem parabolicRescale_dilation {δ : ℝ} (hδ : δ ≠ 0) (u : NullFrequencyCoordinates) :
    parabolicRescale δ (parabolicDilation δ u) = u := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [parabolicDilation, parabolicRescale]
    rw [mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hδ)]
  · simp [parabolicDilation, parabolicRescale, smul_smul, hδ]

theorem parabolicDilation_smul (δ a : ℝ) (u : NullFrequencyCoordinates) :
    parabolicDilation δ (a • u) = a • parabolicDilation δ u := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp [parabolicDilation, mul_left_comm]
  · simp [parabolicDilation, smul_smul, mul_comm]

def chartScaledFrequency {m : Form} {w : Vec} (F : NullCapChart m w) (δ : ℝ)
    (u : NullFrequencyCoordinates) : Vec := F.toFrequency (parabolicDilation δ u)

theorem chartScaledFrequency_contDiff {m : Form} {w : Vec} (F : NullCapChart m w) (δ : ℝ) :
    ContDiff ℝ ∞ (chartScaledFrequency F δ) :=
  F.toFrequency.toContinuousLinearMap.contDiff.comp
    (contDiffOn_univ.mp (parabolicDilation_contDiffOn (S := univ) contDiffOn_const contDiffOn_id))

theorem chartScaledFrequency_smul {m : Form} {w : Vec} (F : NullCapChart m w) (δ a : ℝ)
    (u : NullFrequencyCoordinates) : chartScaledFrequency F δ (a • u) = a • chartScaledFrequency F δ u := by
  simp [chartScaledFrequency, parabolicDilation_smul]

theorem chartScaledFrequency_rescale {m : Form} {w : Vec} (F : NullCapChart m w) {δ : ℝ}
    (hδ : δ ≠ 0) (u : NullFrequencyCoordinates) :
    parabolicRescale δ (F.toFrequency.symm (chartScaledFrequency F δ u)) = u := by
  rw [chartScaledFrequency, F.toFrequency.symm_apply_apply, parabolicRescale_dilation hδ]

theorem chartScaledFrequency_ne_zero {m : Form} {w : Vec} (F : NullCapChart m w) {δ : ℝ}
    (hδ : δ ≠ 0) {u : NullFrequencyCoordinates} (hu : u ≠ 0) : chartScaledFrequency F δ u ≠ 0 := by
  intro zero_image
  have recover := chartScaledFrequency_rescale F hδ u
  rw [zero_image, map_zero] at recover
  have zero_rescale : parabolicRescale δ (0 : NullFrequencyCoordinates) = 0 := by simp [parabolicRescale]
  exact hu (recover.symm.trans zero_rescale)

theorem homogeneous_zero_iteratedFDeriv_norm_scale {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hSmooth : ContDiffOn ℝ ∞ f {x | x ≠ 0})
    (hDegree : ∀ (a : ℝ), a ≠ 0 → ∀ x, f (a • x) = f x)
    {a : ℝ} (ha : 0 < a) {x : E} (hx : x ≠ 0) (j : ℕ) :
    ‖iteratedFDeriv ℝ j f x‖ = a ^ j * ‖iteratedFDeriv ℝ j f (a • x)‖ := by
  let L : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  let U : Set E := {y | y ≠ 0}
  have open_U : IsOpen U := isOpen_ne
  have open_preimage : IsOpen (L ⁻¹' U) := open_U.preimage L.continuous
  have image_mem : L x ∈ U := smul_ne_zero ha.ne' hx
  have chain := L.iteratedFDerivWithin_comp_right hSmooth open_U.uniqueDiffOn open_preimage.uniqueDiffOn
    image_mem (i := j) (WithTop.coe_le_coe.mpr le_top)
  rw [iteratedFDerivWithin_of_isOpen j open_preimage (x := x) image_mem,
    iteratedFDerivWithin_of_isOpen j open_U (x := L x) image_mem, show f ∘ L = f from funext (hDegree a ha.ne')] at chain
  have rescale : (iteratedFDeriv ℝ j f (L x)).compContinuousLinearMap (fun _ => L) =
      a ^ j • iteratedFDeriv ℝ j f (L x) := by
    ext v
    change iteratedFDeriv ℝ j f (L x) (fun i => a • v i) = a ^ j • iteratedFDeriv ℝ j f (L x) v
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (iteratedFDeriv ℝ j f (L x)).map_smul_univ (fun _ => a) v
  rw [rescale] at chain
  change iteratedFDeriv ℝ j f x = a ^ j • iteratedFDeriv ℝ j f (a • x) at chain
  rw [chain, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha.le j)]

theorem weighted_iteratedFDeriv_le_of_unitSphere {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hSmooth : ContDiffOn ℝ ∞ f {x | x ≠ 0})
    (hDegree : ∀ (a : ℝ), a ≠ 0 → ∀ x, f (a • x) = f x)
    {j : ℕ} {C : ℝ} (hOnSphere : ∀ v : E, ‖v‖ = 1 → ‖iteratedFDeriv ℝ j f v‖ ≤ C)
    {u : E} (hu : u ≠ 0) : ‖u‖ ^ j * ‖iteratedFDeriv ℝ j f u‖ ≤ C := by
  let v := ‖u‖⁻¹ • u
  have unit_v : ‖v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hu
  have v_ne : v ≠ 0 := fun zero_v => by simp [zero_v] at unit_v
  have recover : ‖u‖ • v = u := by
    change ‖u‖ • (‖u‖⁻¹ • u) = u
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
  calc
    _ = ‖iteratedFDeriv ℝ j f v‖ := by
      rw [homogeneous_zero_iteratedFDeriv_norm_scale hSmooth hDegree (norm_pos_iff.mpr hu) v_ne j, recover]
    _ ≤ _ := hOnSphere v unit_v

theorem normalized_null_coordinate_lower {u : NullFrequencyCoordinates} (hu : ‖u‖ = 1)
    {Z T M : ℝ} (hM : 0 < M) (hOne : 1 ≤ M) (hZM : Z ≤ M) (hTM : T ≤ M)
    (hZ : ‖u.2.2‖ ≤ Z * |u.1|) (hT : |u.2.1| ≤ T * |u.1|) :
    1 / M ≤ |u.1| := by
  have screen := hZ.trans (mul_le_mul_of_nonneg_right hZM (abs_nonneg _))
  have null := hT.trans (mul_le_mul_of_nonneg_right hTM (abs_nonneg _))
  have first : |u.1| ≤ M * |u.1| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne (abs_nonneg u.1)
  have bound : ‖u‖ ≤ M * |u.1| := by
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le first (max_le null screen)
  apply (div_le_iff₀ hM).mpr
  rwa [hu, mul_comm] at bound

/-- Every rescaled frequency derivative of the actual enlarged symbol
satisfies a uniform bound weighted by the corresponding power of the radius. -/
theorem actual_enlargedCapMultiplier_parabolic_jets (B outer enlarged : ℝ) {a : ℝ}
    (ha : 0 < a) (hOut : 0 ≤ outer) (hOE : outer < enlarged) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : Form) (w : Vec) (F : NullCapChart m w),
      ‖w‖ = 1 → ‖F.toFrequency.toContinuousLinearMap‖ ≤ B →
      ‖F.toFrequency.symm.toContinuousLinearMap‖ ≤ B →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 4 * B * (5 * δ) ≤ 1 →
      ∀ u : NullFrequencyCoordinates, u ≠ 0 →
        ‖u‖ ^ j * ‖iteratedFDeriv ℝ j (fun v =>
          enlargedCapMultiplier m δ (a * δ ^ 2) outer enlarged w (F.toFrequency (parabolicDilation δ v))) u‖ ≤ C := by
  let Z := 4 * B * 5
  let T := Z ^ 2 + 4 * (enlarged * a)
  let M := max 1 (max Z T)
  have M_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨C, hC, profile_bound⟩ := parabolicEnlargedProfile_uniformJets outer enlarged B ha.ne'
    (one_div_pos.mpr M_pos) j
  refine ⟨C, hC, ?_⟩
  intro m w F hw hF hI δ hδ hδone hSmall
  let frequency := chartScaledFrequency F δ
  let symbol (u : NullFrequencyCoordinates) := enlargedCapMultiplier m δ (a * δ ^ 2) outer enlarged w (frequency u)
  have η_pos : 0 < a * δ ^ 2 := mul_pos ha (pow_pos hδ _)
  have center_ne : w ≠ 0 := fun w_zero => by simp [w_zero] at hw
  have smooth_frequency : ContDiff ℝ ∞ frequency := chartScaledFrequency_contDiff F δ
  have nonzero_image (u : NullFrequencyCoordinates) (hu : u ≠ 0) : frequency u ≠ 0 :=
    chartScaledFrequency_ne_zero F hδ.ne' hu
  have smooth_symbol : ContDiffOn ℝ ∞ symbol {u | u ≠ 0} :=
    (enlargedCapMultiplier_contDiffOn m δ η_pos outer enlarged center_ne).comp smooth_frequency.contDiffOn nonzero_image
  have degree (t : ℝ) (ht : t ≠ 0) (u : NullFrequencyCoordinates) : symbol (t • u) = symbol u := by
    change enlargedCapMultiplier m δ (a * δ ^ 2) outer enlarged w (chartScaledFrequency F δ (t • u)) = symbol u
    rw [chartScaledFrequency_smul]
    exact enlargedCapMultiplier_degreeZero m δ (a * δ ^ 2) outer enlarged w t ht (frequency u)
  have unit_bound (u : NullFrequencyCoordinates) (hu : ‖u‖ = 1) : ‖iteratedFDeriv ℝ j symbol u‖ ≤ C := by
    have u_ne : u ≠ 0 := fun u_zero => by simp [u_zero] at hu
    let x := frequency u
    have x_ne := nonzero_image u u_ne
    by_cases support : x ∈ tsupport (enlargedCapMultiplier m δ (a * δ ^ 2) outer enlarged w)
    · obtain ⟨angle, cone⟩ := enlargedCapMultiplier_tsupport_bounds hδ η_pos hOut hOE center_ne x_ne support
      have cone_bound : |quadratic m x| ≤ (enlarged * a) * δ ^ 2 * ‖x‖ ^ 2 := by
        convert cone using 1
        ring
      have scale_nonneg : 0 ≤ enlarged * a := mul_nonneg (hOut.trans hOE.le) ha.le
      have coordinates := scaled_cap_coordinate_bounds F hI (by norm_num : (0 : ℝ) ≤ 5) hδ scale_nonneg
        hSmall hw x_ne angle cone_bound
      change let v := parabolicRescale δ (F.toFrequency.symm (frequency u))
        ‖x‖ ≤ 2 * |v.1| ∧ |v.1| ≤ B * ‖x‖ ∧ ‖v.2.2‖ ≤ Z * |v.1| ∧ |v.2.1| ≤ T * |v.1| at coordinates
      dsimp only at coordinates
      rw [show parabolicRescale δ (F.toFrequency.symm (frequency u)) = u from
        chartScaledFrequency_rescale F hδ.ne' u] at coordinates
      have radial := normalized_null_coordinate_lower hu M_pos (le_max_left _ _)
        ((le_max_left Z T).trans (le_max_right _ _)) ((le_max_right Z T).trans (le_max_right _ _))
        coordinates.2.2.1 coordinates.2.2.2
      have radial_ne : u.1 ≠ 0 := abs_pos.mp ((one_div_pos.mpr M_pos).trans_le radial)
      have nonzero_radial_near : ∀ᶠ v in 𝓝 u, v.1 ≠ 0 :=
        (isOpen_ne_fun (continuous_fst : Continuous fun v : NullFrequencyCoordinates => v.1)
          (continuous_const (y := (0 : ℝ)))).mem_nhds radial_ne
      have local_eq : symbol =ᶠ[𝓝 u] parabolicEnlargedProfile F.toFrequency.toContinuousLinearMap a δ outer enlarged :=
        nonzero_radial_near.mono fun _ hv => enlargedCapMultiplier_parabolic_eq F a outer enlarged hδ.ne' hv
      rw [(local_eq.iteratedFDeriv ℝ j).eq_of_nhds]
      exact profile_bound _ (chart_mem_boundedNullCoordinateMaps F hF hI) δ ⟨hδ.le, hδone⟩ u hu radial
    · have zero_near := notMem_tsupport_iff_eventuallyEq.mp support
      have locally_zero : symbol =ᶠ[𝓝 u] (fun _ => 0) := zero_near.comp_tendsto smooth_frequency.continuous.continuousAt
      rw [(locally_zero.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]
      simpa only [Pi.zero_apply, norm_zero] using hC.le
  exact fun _ hu => weighted_iteratedFDeriv_le_of_unitSphere smooth_symbol degree unit_bound hu

end AnalysisFormalization.Analysis.ProjectiveNullCaps
