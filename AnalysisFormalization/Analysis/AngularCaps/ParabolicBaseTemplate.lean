module

public import AnalysisFormalization.Analysis.AngularCaps.ParabolicProfileJets

@[expose] public section

/-! # Smooth base cap profiles with a finite list of neighbors -/

set_option autoImplicit false
set_option maxHeartbeats 16000000

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Set Metric
open scoped ContDiff BigOperators

abbrev CapNeighborParameters (N : ℕ) := Fin N → ℝ × NullFrequencyCoordinates

abbrev BaseCapParameters (N : ℕ) := ParabolicProfileParameters × CapNeighborParameters N

abbrev BaseCapProfileData (N : ℕ) := BaseCapParameters N × NullFrequencyCoordinates

def parabolicBaseAngularSum {N : ℕ} (F : NullCoordinateMap) (δ : ℝ)
    (v : CapNeighborParameters N) (u : NullFrequencyCoordinates) : ℝ :=
  ∑ i, (v i).1 * parabolicAngularFactor F δ (3 / 4) 1 u (v i).2

/-- Normalize the base profile using weighted neighbor coordinates.
An entry of weight zero contributes zero to the angular sum. -/
def parabolicBaseProfile {N : ℕ} (F : NullCoordinateMap) (a δ inner outer : ℝ)
    (v : CapNeighborParameters N) (u : NullFrequencyCoordinates) : ℝ :=
  parabolicConeFactor F a δ inner outer u *
    (parabolicAngularFactor F δ (3 / 4) 1 u nullAxis /
      regularizedAngularSum (parabolicBaseAngularSum F δ v u))

def ParabolicBaseTemplateAux.forgetNeighbors {N : ℕ} (z : BaseCapProfileData N) : ParabolicProfileData := (z.1.1, z.2)

open ParabolicBaseTemplateAux

def ParabolicBaseTemplateAux.baseCapFrequencyDomain (N : ℕ) : Set (BaseCapProfileData N) :=
  forgetNeighbors ⁻¹' parabolicEnlargedDomain ∩
    ⋂ i : Fin N, {z | z.1.1.1 (parabolicDilation z.1.1.2.2 (z.1.2 i).2) ≠ 0}

def ParabolicBaseTemplateAux.profileDenominator {N : ℕ} (z : BaseCapProfileData N) : ℝ :=
  regularizedAngularSum (parabolicBaseAngularSum z.1.1.1 z.1.1.2.2 z.1.2 z.2)

def baseCapProfileDomain (N : ℕ) : Set (BaseCapProfileData N) :=
  baseCapFrequencyDomain N ∩ profileDenominator ⁻¹' {x | x ≠ 0}

private theorem baseFrame_contDiff (N : ℕ) :
    ContDiff ℝ ∞ (fun z : BaseCapProfileData N => z.1.1.1) :=
  contDiff_fst.fst.fst

private theorem baseScale_contDiff (N : ℕ) :
    ContDiff ℝ ∞ (fun z : BaseCapProfileData N => z.1.1.2.2) :=
  contDiff_fst.fst.snd.snd

private theorem baseConeScale_contDiff (N : ℕ) :
    ContDiff ℝ ∞ (fun z : BaseCapProfileData N => z.1.1.2.1) :=
  contDiff_fst.fst.snd.fst

private theorem baseNeighbor_contDiff {N : ℕ} (i : Fin N) :
    ContDiff ℝ ∞ (fun z : BaseCapProfileData N => z.1.2 i) :=
  (contDiff_apply ℝ (fun _ : Fin N => ℝ × NullFrequencyCoordinates) i).comp contDiff_fst.snd

private theorem baseCapFrequencyDomain_open (N : ℕ) : IsOpen (baseCapFrequencyDomain N) := by
  have continuous_forget : Continuous (forgetNeighbors : BaseCapProfileData N → ParabolicProfileData) :=
    continuous_fst.fst.prodMk continuous_snd
  refine (parabolicEnlargedDomain_open.preimage continuous_forget).inter (isOpen_iInter_of_finite fun i => ?_)
  have smooth_dilation := parabolicDilation_contDiffOn (S := Set.univ) (baseScale_contDiff N).contDiffOn
    (baseNeighbor_contDiff i).snd.contDiffOn
  have smooth_image := (baseFrame_contDiff N).clm_apply (contDiffOn_univ.mp smooth_dilation)
  exact isOpen_ne_fun smooth_image.continuous continuous_const

private theorem baseCapAngularSum_contDiffOn (N : ℕ) :
    ContDiffOn ℝ ∞ (fun z : BaseCapProfileData N => parabolicBaseAngularSum z.1.1.1 z.1.1.2.2 z.1.2 z.2)
      (baseCapFrequencyDomain N) := by
  refine ContDiffOn.sum fun i _ => ?_
  have angle := parabolicWedgeRatio_contDiffOn (S := baseCapFrequencyDomain N) (baseFrame_contDiff N).contDiffOn
    (baseScale_contDiff N).contDiffOn contDiff_snd.contDiffOn (baseNeighbor_contDiff i).snd.contDiffOn (by
      intro z hz
      have point : forgetNeighbors z ∈ parabolicEnlargedDomain := hz.1
      exact ⟨point.2.1, Set.mem_iInter.mp hz.2 i⟩)
  exact (baseNeighbor_contDiff i).fst.contDiffOn.mul ((descendingProfile_contDiff _ _).comp_contDiffOn angle)

private theorem profileDenominator_contDiffOn (N : ℕ) :
    ContDiffOn ℝ ∞ (profileDenominator : BaseCapProfileData N → ℝ) (baseCapFrequencyDomain N) :=
  regularizedAngularSum_contDiff.comp_contDiffOn (baseCapAngularSum_contDiffOn N)

theorem baseCapProfileDomain_open (N : ℕ) : IsOpen (baseCapProfileDomain N) :=
  (profileDenominator_contDiffOn N).continuousOn.isOpen_inter_preimage
    (baseCapFrequencyDomain_open N) isOpen_ne

theorem parabolicBaseProfile_joint_contDiffOn (N : ℕ) (inner outer : ℝ) :
    ContDiffOn ℝ ∞ (fun z : BaseCapProfileData N =>
      parabolicBaseProfile z.1.1.1 z.1.1.2.1 z.1.1.2.2 inner outer z.1.2 z.2) (baseCapProfileDomain N) := by
  have actual_frequencies {z : BaseCapProfileData N} (hz : z ∈ baseCapProfileDomain N) :
      forgetNeighbors z ∈ parabolicEnlargedDomain := hz.1.1
  have denominator := (profileDenominator_contDiffOn N).mono
    (Set.inter_subset_left : baseCapProfileDomain N ⊆ baseCapFrequencyDomain N)
  have cone := parabolicConeRatio_contDiffOn (S := baseCapProfileDomain N)
    (baseFrame_contDiff N).contDiffOn (baseConeScale_contDiff N).contDiffOn
    (baseScale_contDiff N).contDiffOn contDiff_snd.contDiffOn (fun _ hz =>
      ⟨(actual_frequencies hz).1, (actual_frequencies hz).2.1⟩)
  have angle := parabolicWedgeRatio_contDiffOn (S := baseCapProfileDomain N)
    (baseFrame_contDiff N).contDiffOn (baseScale_contDiff N).contDiffOn contDiff_snd.contDiffOn
    (v := fun _ => nullAxis) contDiffOn_const (fun _ hz =>
      ⟨(actual_frequencies hz).2.1, by
        simpa only [parabolicDilation_nullAxis, forgetNeighbors] using (actual_frequencies hz).2.2⟩)
  exact ((descendingProfile_contDiff _ _).comp_contDiffOn (cone.pow 2)).mul
    (((descendingProfile_contDiff _ _).comp_contDiffOn angle).div denominator (fun _ hz => hz.2))

/-- Bounded neighbor strengths and coordinates, with radial coordinates
away from zero so that every angular factor is smooth. -/
def boundedCapNeighbors (N : ℕ) (M s₁ : ℝ) : Set (CapNeighborParameters N) :=
  {v | ∀ i, (v i).1 ∈ Icc (0 : ℝ) 1 ∧ ‖(v i).2‖ ≤ M ∧ s₁ ≤ |(v i).2.1|}

private theorem boundedCapNeighbors_compact (N : ℕ) (M s₁ : ℝ) :
    IsCompact (boundedCapNeighbors N M s₁) := by
  have compact_single : IsCompact (Icc (0 : ℝ) 1 ×ˢ
      (closedBall (0 : NullFrequencyCoordinates) M ∩ {u | s₁ ≤ |u.1|})) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_fst.abs))
  convert isCompact_pi_infinite (fun _ : Fin N => compact_single) using 1
  ext v
  simp only [boundedCapNeighbors, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_inter_iff, mem_closedBall_zero_iff]

private theorem nonzero_frequency_of_boundedMap {F : NullCoordinateMap} {B : ℝ}
    (hF : F ∈ boundedNullCoordinateMaps B) {u : NullFrequencyCoordinates} (hu : u ≠ 0) : F u ≠ 0 := by
  intro zero_image
  have bound := hF.2 u
  rw [zero_image, norm_zero, mul_zero] at bound
  exact (not_le_of_gt (norm_pos_iff.mpr hu)) bound

private theorem fixed_baseCapProfileDomain {N : ℕ} {F : NullCoordinateMap} {B a δ M s₀ s₁ : ℝ}
    {v : CapNeighborParameters N} {u : NullFrequencyCoordinates}
    (hF : F ∈ boundedNullCoordinateMaps B) (ha : a ≠ 0) (hu : s₀ ≤ |u.1|) (h₀ : 0 < s₀)
    (hv : v ∈ boundedCapNeighbors N M s₁) (h₁ : 0 < s₁) :
    (((F, a, δ), v), u) ∈ baseCapProfileDomain N := by
  have nonzero_radial_image {z : NullFrequencyCoordinates} (radial_ne : z.1 ≠ 0) :
      F (parabolicDilation δ z) ≠ 0 :=
    nonzero_frequency_of_boundedMap hF (parabolicDilation_ne_zero_of_s radial_ne)
  have axis_ne : nullAxis ≠ 0 := by
    intro zero_axis
    have eq := congrArg Prod.fst zero_axis
    norm_num [nullAxis] at eq
  have frequency_domain : (((F, a, δ), v), u) ∈ baseCapFrequencyDomain N :=
    ⟨⟨ha, nonzero_radial_image (abs_pos.mp (h₀.trans_le hu)), nonzero_frequency_of_boundedMap hF axis_ne⟩,
      Set.mem_iInter.mpr fun i => nonzero_radial_image (abs_pos.mp (h₁.trans_le (hv i).2.2))⟩
  have nonnegative_sum : 0 ≤ parabolicBaseAngularSum F δ v u :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hv i).1.1 (descendingProfile_range _ _ _).1
  exact ⟨frequency_domain, ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 4).trans_le
    (regularizedAngularSum_lower nonnegative_sum))⟩

/-- Every frequency derivative of the finite base profile has a uniform
bound on the specified compact set of rescaled parameters and frequencies. -/
theorem parabolicBaseProfile_uniformJets (N : ℕ) (inner outer B M : ℝ) {a s₀ s₁ : ℝ}
    (ha : a ≠ 0) (h₀ : 0 < s₀) (h₁ : 0 < s₁) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ F ∈ boundedNullCoordinateMaps B, ∀ δ ∈ Icc (0 : ℝ) 1,
      ∀ v ∈ boundedCapNeighbors N M s₁, ∀ u : NullFrequencyCoordinates, ‖u‖ = 1 → s₀ ≤ |u.1| →
        ‖iteratedFDeriv ℝ j (parabolicBaseProfile F a δ inner outer v) u‖ ≤ C := by
  let Q := sphere (0 : NullFrequencyCoordinates) 1 ∩ {u | s₀ ≤ |u.1|}
  let K : Set (BaseCapProfileData N) :=
    ((boundedNullCoordinateMaps B ×ˢ (({a} : Set ℝ) ×ˢ Icc 0 1)) ×ˢ boundedCapNeighbors N M s₁) ×ˢ Q
  have compact_Q : IsCompact Q := (isCompact_sphere _ _).inter_right (isClosed_le continuous_const continuous_fst.abs)
  have compact_K : IsCompact K :=
    (((boundedNullCoordinateMaps_compact B).prod (isCompact_singleton.prod isCompact_Icc)).prod
      (boundedCapNeighbors_compact N M s₁)).prod compact_Q
  have K_in_domain : K ⊆ baseCapProfileDomain N := by
    rintro ⟨⟨⟨F, b, δ⟩, v⟩, u⟩ hz
    have b_eq : b = a := Set.mem_singleton_iff.mp hz.1.1.2.1
    exact fixed_baseCapProfileDomain hz.1.1.1 (b_eq.symm ▸ ha) hz.2.2 h₀ hz.1.2 h₁
  obtain ⟨C, hC, bound⟩ := exists_uniform_right_slice_iteratedFDeriv (baseCapProfileDomain_open N)
    (parabolicBaseProfile_joint_contDiffOn N inner outer) compact_K K_in_domain j
  refine ⟨C, hC, fun F hF δ hδ v hv u hu hS => ?_⟩
  exact bound (((F, a, δ), v), u)
    ⟨⟨⟨hF, Set.mem_singleton a, hδ⟩, hv⟩, by simpa only [mem_sphere, dist_zero_right] using hu, hS⟩

end AnalysisFormalization.Analysis.ProjectiveNullCaps
