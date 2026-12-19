module

public import AnalysisFormalization.Analysis.AngularCaps.ParabolicCapSupport
public import AnalysisFormalization.Analysis.AngularCaps.ParabolicProfileSmoothness

@[expose] public section

/-! # Uniform frequency derivatives of the enlarged parabolic profile -/

set_option autoImplicit false
set_option maxHeartbeats 13000000

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Set Metric
open scoped BigOperators ContDiff

section CompactDerivativeBounds

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem right_slice_iteratedFDeriv_le {f : P × E → ℝ} {U : Set (P × E)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {p : P} {x : E} (hx : (p, x) ∈ U) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y : E => f (p, y)) x‖ ≤ ‖iteratedFDeriv ℝ j f (p, x)‖ := by
  let inclusion : E →L[ℝ] P × E := ContinuousLinearMap.inr ℝ P E
  let translate : P × E → P × E := fun z => (p, (0 : E)) + z
  let V := translate ⁻¹' U
  have slice (y : E) : translate (inclusion y) = (p, y) := by
    simp [translate, inclusion, ContinuousLinearMap.inr_apply]
  have open_V : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have open_slice : IsOpen (inclusion ⁻¹' V) := open_V.preimage inclusion.continuous
  have x_in_V : inclusion x ∈ V := by change translate (inclusion x) ∈ U; rwa [slice]
  have translated_smooth : ContDiffOn ℝ ∞ (f ∘ translate) V :=
    hf.comp ((contDiff_const.add contDiff_id).contDiffOn) (fun _ hz => hz)
  have derivative := inclusion.iteratedFDerivWithin_comp_right translated_smooth open_V.uniqueDiffOn
    open_slice.uniqueDiffOn x_in_V (i := j) (WithTop.coe_le_coe.mpr le_top)
  rw [iteratedFDerivWithin_of_isOpen j open_slice (x := x) x_in_V,
    iteratedFDerivWithin_of_isOpen j open_V (x := inclusion x) x_in_V] at derivative
  have slice_function : (f ∘ translate) ∘ inclusion = fun y : E => f (p, y) :=
    funext fun y => congrArg f (slice y)
  have translation_derivative :
      iteratedFDeriv ℝ j (f ∘ translate) (inclusion x) = iteratedFDeriv ℝ j f (p, x) := by
    change iteratedFDeriv ℝ j (fun y => f ((p, (0 : E)) + y)) (inclusion x) = _
    rw [iteratedFDeriv_comp_add_left]
    exact congrArg (iteratedFDeriv ℝ j f) (slice x)
  rw [slice_function, translation_derivative] at derivative
  rw [derivative]
  have contractive : ‖inclusion‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound inclusion zero_le_one (fun y => by
      change ‖((0 : P), y)‖ ≤ 1 * ‖y‖
      simp [Prod.norm_def])
  have product_bound : (∏ _ : Fin j, ‖inclusion‖) ≤ 1 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg inclusion) contractive j
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) product_bound)

/-- Joint smoothness on an open set bounds each frequency derivative
uniformly on any compact set of parameter-frequency pairs it contains. -/
theorem exists_uniform_right_slice_iteratedFDeriv {f : P × E → ℝ} {U K : Set (P × E)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hK : IsCompact K) (hKU : K ⊆ U) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ‖iteratedFDeriv ℝ j (fun y : E => f (z.1, y)) z.2‖ ≤ C := by
  have continuous_jet : ContinuousOn (iteratedFDeriv ℝ j f) U :=
    (hf.continuousOn_iteratedFDerivWithin (m := j) (WithTop.coe_le_coe.mpr le_top) hU.uniqueDiffOn).congr
      (fun z hz => (iteratedFDerivWithin_of_isOpen j hU (x := z) hz).symm)
  obtain ⟨C, hC, bound⟩ := (hK.image_of_continuousOn (continuous_jet.mono hKU)).isBounded.exists_pos_norm_le
  exact ⟨C, hC, fun z hz => (right_slice_iteratedFDeriv_le hU hf (hKU hz) j).trans (bound _ ⟨z, hz, rfl⟩)⟩

end CompactDerivativeBounds

abbrev ParabolicProfileParameters := NullCoordinateMap × ℝ × ℝ

abbrev ParabolicProfileData := ParabolicProfileParameters × NullFrequencyCoordinates

def parabolicEnlargedDomain : Set ParabolicProfileData :=
  {z | z.1.2.1 ≠ 0 ∧ z.1.1 (parabolicDilation z.1.2.2 z.2) ≠ 0 ∧ z.1.1 nullAxis ≠ 0}

private theorem parameter_frame_contDiff : ContDiff ℝ ∞ (fun z : ParabolicProfileData => z.1.1) :=
  contDiff_fst.fst

private theorem parameter_coneScale_contDiff : ContDiff ℝ ∞ (fun z : ParabolicProfileData => z.1.2.1) :=
  contDiff_fst.snd.fst

private theorem parameter_capScale_contDiff : ContDiff ℝ ∞ (fun z : ParabolicProfileData => z.1.2.2) :=
  contDiff_fst.snd.snd

theorem parabolicEnlargedDomain_open : IsOpen parabolicEnlargedDomain := by
  have frequency : ContDiff ℝ ∞ (fun z : ParabolicProfileData => z.1.1 (parabolicDilation z.1.2.2 z.2)) :=
    parameter_frame_contDiff.clm_apply (contDiffOn_univ.mp
      (parabolicDilation_contDiffOn parameter_capScale_contDiff.contDiffOn contDiff_snd.contDiffOn))
  have axis : ContDiff ℝ ∞ (fun z : ParabolicProfileData => z.1.1 nullAxis) :=
    parameter_frame_contDiff.clm_apply contDiff_const
  exact (isOpen_ne_fun parameter_coneScale_contDiff.continuous continuous_const).inter
    ((isOpen_ne_fun frequency.continuous continuous_const).inter (isOpen_ne_fun axis.continuous continuous_const))

theorem parabolicEnlargedProfile_joint_contDiffOn (outer enlarged : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ParabolicProfileData =>
      parabolicEnlargedProfile z.1.1 z.1.2.1 z.1.2.2 outer enlarged z.2) parabolicEnlargedDomain := by
  have cone := parabolicConeRatio_contDiffOn (S := parabolicEnlargedDomain)
    parameter_frame_contDiff.contDiffOn parameter_coneScale_contDiff.contDiffOn
    parameter_capScale_contDiff.contDiffOn contDiff_snd.contDiffOn (fun _ h => ⟨h.1, h.2.1⟩)
  have angle := parabolicWedgeRatio_contDiffOn (S := parabolicEnlargedDomain)
    parameter_frame_contDiff.contDiffOn parameter_capScale_contDiff.contDiffOn
    contDiff_snd.contDiffOn (v := fun _ => nullAxis) contDiffOn_const (fun _ h =>
      ⟨h.2.1, by simpa only [parabolicDilation_nullAxis] using h.2.2⟩)
  exact ((descendingProfile_contDiff _ _).comp_contDiffOn (cone.pow 2)).mul
    ((descendingProfile_contDiff _ _).comp_contDiffOn angle)

/-- Coordinate maps with a common upper norm bound and lower stretching bound. -/
def boundedNullCoordinateMaps (B : ℝ) : Set NullCoordinateMap :=
  {F | ‖F‖ ≤ B ∧ ∀ u : NullFrequencyCoordinates, ‖u‖ ≤ B * ‖F u‖}

theorem boundedNullCoordinateMaps_compact (B : ℝ) : IsCompact (boundedNullCoordinateMaps B) := by
  have description : boundedNullCoordinateMaps B =
      {F : NullCoordinateMap | ‖F‖ ≤ B} ∩ ⋂ u : NullFrequencyCoordinates, {F | ‖u‖ ≤ B * ‖F u‖} := by
    ext F
    simp only [boundedNullCoordinateMaps, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  have closed_maps : IsClosed (boundedNullCoordinateMaps B) := by
    rw [description]
    refine (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun u => ?_)
    exact isClosed_le continuous_const (continuous_const.mul ((ContinuousLinearMap.apply ℝ Vec u).continuous.norm))
  refine (isCompact_closedBall (0 : NullCoordinateMap) B).of_isClosed_subset closed_maps ?_
  exact fun _ hF => mem_closedBall_zero_iff.mpr hF.1

theorem chart_mem_boundedNullCoordinateMaps {m : Form} {w : Vec} (F : NullCapChart m w) {B : ℝ}
    (hF : ‖F.toFrequency.toContinuousLinearMap‖ ≤ B)
    (hI : ‖F.toFrequency.symm.toContinuousLinearMap‖ ≤ B) :
    F.toFrequency.toContinuousLinearMap ∈ boundedNullCoordinateMaps B := by
  refine ⟨hF, fun u => ?_⟩
  calc
    ‖u‖ = ‖F.toFrequency.symm (F.toFrequency u)‖ := by rw [F.toFrequency.symm_apply_apply]
    _ ≤ ‖F.toFrequency.symm.toContinuousLinearMap‖ * ‖F.toFrequency u‖ :=
      F.toFrequency.symm.toContinuousLinearMap.le_opNorm (F.toFrequency u)
    _ ≤ _ := mul_le_mul_of_nonneg_right hI (norm_nonneg _)

/-- At unit normalized frequencies with radial coordinate bounded away
from zero, the enlarged profile has uniform frequency jets down to scale zero. -/
theorem parabolicEnlargedProfile_uniformJets (outer enlarged B : ℝ) {a s₀ : ℝ}
    (ha : a ≠ 0) (hs₀ : 0 < s₀) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ F ∈ boundedNullCoordinateMaps B, ∀ δ ∈ Icc (0 : ℝ) 1,
      ∀ u : NullFrequencyCoordinates, ‖u‖ = 1 → s₀ ≤ |u.1| →
        ‖iteratedFDeriv ℝ j (parabolicEnlargedProfile F a δ outer enlarged) u‖ ≤ C := by
  let T := sphere (0 : NullFrequencyCoordinates) 1 ∩ {u | s₀ ≤ |u.1|}
  let K : Set ParabolicProfileData :=
    (boundedNullCoordinateMaps B ×ˢ (({a} : Set ℝ) ×ˢ Icc 0 1)) ×ˢ T
  have compact_T : IsCompact T := (isCompact_sphere _ _).inter_right
    (isClosed_le continuous_const continuous_fst.abs)
  have compact_K : IsCompact K :=
    ((boundedNullCoordinateMaps_compact B).prod (isCompact_singleton.prod isCompact_Icc)).prod compact_T
  have K_in_domain : K ⊆ parabolicEnlargedDomain := by
    rintro ⟨⟨F, b, δ⟩, u⟩ hz
    have bounded_F : F ∈ boundedNullCoordinateMaps B := hz.1.1
    have b_eq := Set.mem_singleton_iff.mp hz.1.2.1
    have radial_pos : 0 < |u.1| := hs₀.trans_le hz.2.2
    have preserves_nonzero (v : NullFrequencyCoordinates) (hv : v ≠ 0) : F v ≠ 0 := by
      intro zero_image
      have bound := bounded_F.2 v
      rw [zero_image, norm_zero, mul_zero] at bound
      exact (not_le_of_gt (norm_pos_iff.mpr hv)) bound
    have axis_ne : nullAxis ≠ 0 := by
      intro zero_axis
      have first_zero := congrArg Prod.fst zero_axis
      norm_num [nullAxis] at first_zero
    exact ⟨b_eq.symm ▸ ha, preserves_nonzero _ (parabolicDilation_ne_zero_of_s (abs_pos.mp radial_pos)),
      preserves_nonzero _ axis_ne⟩
  obtain ⟨C, hC, bound⟩ := exists_uniform_right_slice_iteratedFDeriv parabolicEnlargedDomain_open
    (parabolicEnlargedProfile_joint_contDiffOn outer enlarged) compact_K K_in_domain j
  refine ⟨C, hC, fun F hF δ hδ u hu hs => ?_⟩
  exact bound ((F, a, δ), u)
    ⟨⟨hF, Set.mem_singleton a, hδ⟩, by simpa only [mem_sphere, dist_zero_right] using hu, hs⟩

end AnalysisFormalization.Analysis.ProjectiveNullCaps
