module

public import AnalysisFormalization.Analysis.AngularCaps.ActualEnlargedCapJets
public import AnalysisFormalization.Analysis.AngularCaps.ParabolicBaseNeighbors
public import AnalysisFormalization.Analysis.AngularCaps.ParabolicBaseTemplate

@[expose] public section

/-! # Derivative estimates for actual base cap multipliers -/

set_option autoImplicit false
set_option maxHeartbeats 18000000

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Set Filter Function
open scoped BigOperators Topology ContDiff

/-- Encode a finite center set in a list of a prescribed length. Unused
positions have weight zero and retain a nonzero radial coordinate. -/
theorem exists_zeroPadded_capNeighbors {t : Finset Vec} {N : ℕ} (hN : t.card ≤ N)
    (u : Vec → NullFrequencyCoordinates) :
    ∃ v : CapNeighborParameters N,
      (∀ i, v i = (0, nullAxis) ∨ ∃ x ∈ t, v i = (1, u x)) ∧
      ∀ f : NullFrequencyCoordinates → ℝ, ∑ i, (v i).1 * f (v i).2 = ∑ x ∈ t, f (u x) := by
  classical
  have card : Fintype.card {x // x ∈ t} ≤ N := by simpa only [Fintype.card_coe] using hN
  let e : {x // x ∈ t} ↪ Fin N :=
    (Fintype.equivFin {x // x ∈ t}).toEmbedding.trans (Fin.castLEEmb card)
  let v (i : Fin N) : ℝ × NullFrequencyCoordinates :=
    if in_image : ∃ x : {x // x ∈ t}, e x = i then
      (1, u (Classical.choose in_image).1) else (0, nullAxis)
  have on_image (x : {x // x ∈ t}) : v (e x) = (1, u x.1) := by
    have image_x : ∃ y : {y // y ∈ t}, e y = e x := ⟨x, rfl⟩
    simp only [v, dite_eq_left image_x]
    rw [e.injective (Classical.choose_spec image_x)]
  refine ⟨v, ?_, ?_⟩
  · intro i
    by_cases h : ∃ x : {x // x ∈ t}, e x = i
    · exact Or.inr ⟨(Classical.choose h).1, (Classical.choose h).2, by simp only [v, dite_eq_left h]⟩
    · exact Or.inl (by simp only [v, dite_eq_right h])
  · intro f
    have outside (i : Fin N) (_ : i ∈ Finset.univ) (hi : i ∉ Finset.univ.map e) :
        (v i).1 * f (v i).2 = 0 := by
      have not_in_image : ¬ ∃ x : {x // x ∈ t}, e x = i :=
        fun ⟨x, hx⟩ => hi (Finset.mem_map.mpr ⟨x, Finset.mem_univ x, hx⟩)
      simp only [v, dite_eq_right not_in_image, zero_mul]
    calc
      _ = ∑ i ∈ Finset.univ.map e, (v i).1 * f (v i).2 :=
        (Finset.sum_subset (Finset.subset_univ _) outside).symm
      _ = ∑ x : {x // x ∈ t}, (v (e x)).1 * f (v (e x)).2 := Finset.sum_map _ _ _
      _ = ∑ x : {x // x ∈ t}, f (u x.1) :=
        Finset.sum_congr rfl fun x _ => by simp only [on_image, one_mul]
      _ = _ := by
        rw [show (Finset.univ : Finset {x // x ∈ t}) = t.attach by ext x; simp]
        exact Finset.sum_attach t (fun x => f (u x))

private theorem absolute_coordinates_norm_le {u : NullFrequencyCoordinates} {V : ℝ}
    (hs : |u.1| ≤ V) (ht : |u.2.1| ≤ V) (hz : ‖u.2.2‖ ≤ V) : ‖u‖ ≤ V := by
  rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le hs (max_le ht hz)

/-- The actual base multiplier has uniform weighted frequency derivatives
in parabolic coordinates, using the finite overlap of the angular weights. -/
theorem actual_capMultiplier_parabolic_jets (B inner outer : ℝ) {a : ℝ}
    (ha : 0 < a) (hIn : 0 ≤ inner) (hIO : inner < outer) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : Form) (w : Vec) (F : NullCapChart m w),
      ‖w‖ = 1 → ‖F.toFrequency.toContinuousLinearMap‖ ≤ B →
      ‖F.toFrequency.symm.toContinuousLinearMap‖ ≤ B →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 4 * B * (4 * δ) ≤ 1 →
      ∀ t : Finset Vec, (↑t : Set Vec) ⊆ unitNull m →
      (↑t : Set Vec).Pairwise (fun v z => δ / 4 < projectiveDist v z) →
      ∀ u : NullFrequencyCoordinates, u ≠ 0 →
        ‖u‖ ^ j * ‖iteratedFDeriv ℝ j (fun v =>
          capMultiplier t m δ (a * δ ^ 2) inner outer w (chartScaledFrequency F δ v)) u‖ ≤ C := by
  let Z := 4 * B * 1
  let T := Z ^ 2 + 4 * (outer * a)
  let M := max 1 (max Z T)
  let V := max 1 (max B (max (16 * B ^ 2) ((16 * B) ^ 2 * B)))
  let N : ℕ := 17 ^ 4
  have M_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨C, hC, profile_bound⟩ := parabolicBaseProfile_uniformJets N inner outer B V ha.ne'
    (one_div_pos.mpr M_pos) (by norm_num : (0 : ℝ) < 1 / 2) j
  refine ⟨C, hC, ?_⟩
  intro m w F hw hF hI δ hδ hδone hSmall t ht hSep
  let frequency := chartScaledFrequency F δ
  let symbol (u : NullFrequencyCoordinates) := capMultiplier t m δ (a * δ ^ 2) inner outer w (frequency u)
  have η_pos : 0 < a * δ ^ 2 := mul_pos ha (pow_pos hδ _)
  have center_ne : w ≠ 0 := fun zero_w => by simp [zero_w] at hw
  have family_nonzero (z : Vec) (hz : z ∈ t) : z ≠ 0 := by
    have unit_z := (ht hz).1
    intro zero_z
    simp [zero_z] at unit_z
  have smooth_frequency : ContDiff ℝ ∞ frequency := chartScaledFrequency_contDiff F δ
  have smooth_symbol : ContDiffOn ℝ ∞ symbol {u | u ≠ 0} :=
    (capMultiplier_contDiffOn family_nonzero m δ η_pos inner outer center_ne).comp smooth_frequency.contDiffOn
      (fun _ hu => chartScaledFrequency_ne_zero F hδ.ne' hu)
  have degree (r : ℝ) (hr : r ≠ 0) (u : NullFrequencyCoordinates) : symbol (r • u) = symbol u := by
    change capMultiplier t m δ (a * δ ^ 2) inner outer w (chartScaledFrequency F δ (r • u)) = symbol u
    rw [chartScaledFrequency_smul]
    exact capMultiplier_degreeZero t m δ (a * δ ^ 2) inner outer w r hr (frequency u)
  have unit_bound (u : NullFrequencyCoordinates) (hu : ‖u‖ = 1) : ‖iteratedFDeriv ℝ j symbol u‖ ≤ C := by
    let x := frequency u
    have u_ne : u ≠ 0 := fun zero_u => by simp [zero_u] at hu
    have x_ne : x ≠ 0 := chartScaledFrequency_ne_zero F hδ.ne' u_ne
    by_cases support : x ∈ tsupport (capMultiplier t m δ (a * δ ^ 2) inner outer w)
    · obtain ⟨angle, cone⟩ := capMultiplier_tsupport_bounds hδ η_pos hIn hIO center_ne x_ne support
      have cone_bound : |quadratic m x| ≤ (outer * a) * δ ^ 2 * ‖x‖ ^ 2 := by convert cone using 1; ring
      have cone_nonneg : 0 ≤ outer * a := mul_nonneg (hIn.trans hIO.le) ha.le
      have B_nonneg : 0 ≤ B := (norm_nonneg _).trans hI
      have small_base : 4 * B * (1 * δ) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (by linarith : 1 * δ ≤ 4 * δ) (by positivity : 0 ≤ 4 * B)).trans hSmall
      have angle_base : projectiveWedgeSq x w ≤ (1 * δ) ^ 2 := by simpa only [one_mul] using angle
      have bounds := scaled_cap_coordinate_bounds F hI zero_le_one hδ cone_nonneg small_base hw x_ne angle_base cone_bound
      change let v := parabolicRescale δ (F.toFrequency.symm (frequency u))
        ‖x‖ ≤ 2 * |v.1| ∧ |v.1| ≤ B * ‖x‖ ∧ ‖v.2.2‖ ≤ Z * |v.1| ∧ |v.2.1| ≤ T * |v.1| at bounds
      dsimp only at bounds
      rw [show parabolicRescale δ (F.toFrequency.symm (frequency u)) = u from
        chartScaledFrequency_rescale F hδ.ne' u] at bounds
      have radial := normalized_null_coordinate_lower hu M_pos (le_max_left _ _)
        ((le_max_left Z T).trans (le_max_right _ _)) ((le_max_right Z T).trans (le_max_right _ _))
        bounds.2.2.1 bounds.2.2.2
      let active := activeAngularCenters t δ x
      let scaled (z : Vec) := parabolicRescale δ (F.toFrequency.symm z)
      have active_card : active.card ≤ N := by
        have count : (active.card : ℝ) ≤ 17 ^ 4 :=
          activeAngularCenters_card_le hδ (fun z hz => (ht hz).1) hSep x_ne
        dsimp only [N]
        exact_mod_cast count
      obtain ⟨neighbors, choices, angular_sum⟩ := exists_zeroPadded_capNeighbors active_card scaled
      have bounded : neighbors ∈ boundedCapNeighbors N V (1 / 2) := by
        intro i
        rcases choices i with padded | ⟨z, hz, included⟩
        · rw [padded]
          refine ⟨⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
          · have axis_norm : ‖nullAxis‖ = 1 := by simp [nullAxis, Prod.norm_def]
            rw [axis_norm]
            exact le_max_left _ _
          · norm_num [nullAxis]
        · rw [included]
          obtain ⟨radial_lower, radial_upper, screen, null⟩ :=
            activeAngularCenter_scaled_bounds F hI hδ hSmall ht hw x_ne angle hz
          refine ⟨⟨zero_le_one, le_rfl⟩, ?_, radial_lower⟩
          exact absolute_coordinates_norm_le
            (radial_upper.trans ((le_max_left _ _).trans (le_max_right _ _)))
            (null.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
            (screen.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
      have reconstruct (z : Vec) (_ : z ∈ active) : F.toFrequency (parabolicDilation δ (scaled z)) = z := by
        dsimp only [scaled]
        rw [parabolicDilation_rescale hδ.ne', F.toFrequency.apply_symm_apply]
      have radial_ne : u.1 ≠ 0 := abs_pos.mp ((one_div_pos.mpr M_pos).trans_le radial)
      have nonzero_radial_near : ∀ᶠ y in 𝓝 u, y.1 ≠ 0 :=
        (isOpen_ne_fun (continuous_fst : Continuous fun y : NullFrequencyCoordinates => y.1)
          (continuous_const (y := (0 : ℝ)))).mem_nhds radial_ne
      have active_near :=
        (capMultiplier_locally_active t m δ (a * δ ^ 2) inner outer w x).comp_tendsto
          smooth_frequency.continuous.continuousAt
      have local_eq :
          symbol =ᶠ[𝓝 u] parabolicBaseProfile F.toFrequency.toContinuousLinearMap a δ inner outer neighbors := by
        filter_upwards [nonzero_radial_near, active_near] with y hy eq_active
        calc
          symbol y = capMultiplier active m δ (a * δ ^ 2) inner outer w (frequency y) := eq_active
          _ = _ := by
            rw [show frequency y = F.toFrequency (parabolicDilation δ y) from rfl,
              capMultiplier_parabolic_eq F active a inner outer hδ.ne' hy scaled reconstruct]
            unfold parabolicBaseProfile parabolicBaseAngularSum
            rw [angular_sum (fun z => parabolicAngularFactor F.toFrequency.toContinuousLinearMap δ (3 / 4) 1 y z)]
      rw [(local_eq.iteratedFDeriv ℝ j).eq_of_nhds]
      exact profile_bound _ (chart_mem_boundedNullCoordinateMaps F hF hI) δ ⟨hδ.le, hδone⟩ neighbors bounded u hu radial
    · have zero_near := notMem_tsupport_iff_eventuallyEq.mp support
      have locally_zero : symbol =ᶠ[𝓝 u] (fun _ => 0) := zero_near.comp_tendsto smooth_frequency.continuous.continuousAt
      rw [(locally_zero.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]
      simpa only [Pi.zero_apply, norm_zero] using hC.le
  exact fun _ hu => weighted_iteratedFDeriv_le_of_unitSphere smooth_symbol degree unit_bound hu

end AnalysisFormalization.Analysis.ProjectiveNullCaps
