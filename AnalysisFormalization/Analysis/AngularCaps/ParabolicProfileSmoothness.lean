module

public import AnalysisFormalization.Analysis.AngularCaps.ParabolicCapAlgebra

@[expose] public section

/-! # Smoothness of the divided cap profiles -/

set_option autoImplicit false
set_option maxHeartbeats 9500000

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Set Finset
open scoped ContDiff BigOperators

abbrev NullCoordinateMap := NullFrequencyCoordinates →L[ℝ] Vec

section ParameterSmoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

theorem parabolicDilation_contDiffOn {δ : E → ℝ} {u : E → NullFrequencyCoordinates}
    (hδ : ContDiffOn ℝ ∞ δ S) (hu : ContDiffOn ℝ ∞ u S) :
    ContDiffOn ℝ ∞ (fun x => parabolicDilation (δ x) (u x)) S :=
  hu.fst.prodMk (((hδ.pow 2).mul hu.snd.fst).prodMk (hδ.smul hu.snd.snd))

private theorem parabolicRemainder_contDiffOn {δ : E → ℝ} {u : E → NullFrequencyCoordinates}
    (hδ : ContDiffOn ℝ ∞ δ S) (hu : ContDiffOn ℝ ∞ u S) :
    ContDiffOn ℝ ∞ (fun x => parabolicRemainder (δ x) (u x)) S :=
  contDiffOn_const.prodMk ((hδ.mul hu.snd.fst).prodMk hu.snd.snd)

private theorem wedgeComponent_contDiffOn {u v : E → Vec} (hu : ContDiffOn ℝ ∞ u S)
    (hv : ContDiffOn ℝ ∞ v S) (i j : Index) :
    ContDiffOn ℝ ∞ (fun x => wedgeComponent (u x) (v x) i j) S := by
  have project (k : Index) : ContDiff ℝ ∞ (fun x : Vec => x k) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Index => ℝ) k).contDiff
  have smooth_u (k : Index) := (project k).comp_contDiffOn hu
  have smooth_v (k : Index) := (project k).comp_contDiffOn hv
  exact ((smooth_u i).mul (smooth_v j)).sub ((smooth_u j).mul (smooth_v i))

theorem parabolicConeRatio_contDiffOn {F : E → NullCoordinateMap} {a δ : E → ℝ}
    {u : E → NullFrequencyCoordinates} (hF : ContDiffOn ℝ ∞ F S)
    (ha : ContDiffOn ℝ ∞ a S) (hδ : ContDiffOn ℝ ∞ δ S) (hu : ContDiffOn ℝ ∞ u S)
    (hNZ : ∀ x ∈ S, a x ≠ 0 ∧ F x (parabolicDilation (δ x) (u x)) ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => parabolicConeRatio (F x) (a x) (δ x) (u x)) S := by
  have numerator : ContDiffOn ℝ ∞ (fun x => nullCoordinateQuadratic (u x)) S :=
    ((hu.fst.mul hu.snd.fst).neg).add (hu.snd.snd.norm_sq ℝ)
  have norm_sq := (hF.clm_apply (parabolicDilation_contDiffOn hδ hu)).norm_sq ℝ
  refine numerator.div (ha.mul norm_sq) fun x hx => ?_
  obtain ⟨a_ne, image_ne⟩ := hNZ x hx
  exact mul_ne_zero a_ne (pow_ne_zero _ (norm_ne_zero_iff.mpr image_ne))

theorem parabolicWedgeRatio_contDiffOn {F : E → NullCoordinateMap} {δ : E → ℝ}
    {u v : E → NullFrequencyCoordinates} (hF : ContDiffOn ℝ ∞ F S)
    (hδ : ContDiffOn ℝ ∞ δ S) (hu : ContDiffOn ℝ ∞ u S) (hv : ContDiffOn ℝ ∞ v S)
    (hNZ : ∀ x ∈ S, F x (parabolicDilation (δ x) (u x)) ≠ 0 ∧
      F x (parabolicDilation (δ x) (v x)) ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => parabolicWedgeRatio (F x) (δ x) (u x) (v x)) S := by
  have axis : ContDiffOn ℝ ∞ (fun x => F x nullAxis) S := hF.clm_apply contDiffOn_const
  have mapped_u := hF.clm_apply (parabolicRemainder_contDiffOn hδ hu)
  have mapped_v := hF.clm_apply (parabolicRemainder_contDiffOn hδ hv)
  have component (i j : Index) :
      ContDiffOn ℝ ∞ (fun x => parabolicWedgeComponent (F x) (δ x) (u x) (v x) i j) S :=
    ((hu.fst.mul (wedgeComponent_contDiffOn axis mapped_v i j)).add
      (hv.fst.mul (wedgeComponent_contDiffOn mapped_u axis i j))).add
      (hδ.mul (wedgeComponent_contDiffOn mapped_u mapped_v i j))
  have numerator : ContDiffOn ℝ ∞
      (fun x => (∑ i : Index, ∑ j : Index, (parabolicWedgeComponent (F x) (δ x) (u x) (v x) i j) ^ 2) / 2)
      S :=
    (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (component i j).pow 2).div_const 2
  have denominator := ((hF.clm_apply (parabolicDilation_contDiffOn hδ hu)).norm_sq ℝ).mul
    ((hF.clm_apply (parabolicDilation_contDiffOn hδ hv)).norm_sq ℝ)
  refine numerator.div denominator fun x hx => ?_
  obtain ⟨u_ne, v_ne⟩ := hNZ x hx
  exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr u_ne)) (pow_ne_zero _ (norm_ne_zero_iff.mpr v_ne))

end ParameterSmoothness

/-- The positive denominator for nonnegative angular mass. -/
def regularizedAngularSum (S : ℝ) : ℝ := S + descendingProfile (1 / 4) (1 / 2) S

theorem regularizedAngularSum_lower {S : ℝ} (hS : 0 ≤ S) : 1 / 4 ≤ regularizedAngularSum S := by
  by_cases small : S ≤ 1 / 4
  · rw [regularizedAngularSum, descendingProfile_eq_one (by norm_num) small]
    linarith
  · exact (lt_of_not_ge small).le.trans (le_add_of_nonneg_right (descendingProfile_range _ _ S).1)

theorem regularizedAngularSum_contDiff : ContDiff ℝ ∞ regularizedAngularSum :=
  contDiff_id.add (descendingProfile_contDiff _ _)

def parabolicAngularFactor (F : NullCoordinateMap) (δ inner outer : ℝ)
    (u v : NullFrequencyCoordinates) : ℝ :=
  descendingProfile (inner ^ 2) (outer ^ 2) (parabolicWedgeRatio F δ u v)

def parabolicConeFactor (F : NullCoordinateMap) (a δ inner outer : ℝ)
    (u : NullFrequencyCoordinates) : ℝ :=
  descendingProfile (inner ^ 2) (outer ^ 2) ((parabolicConeRatio F a δ u) ^ 2)

def parabolicEnlargedProfile (F : NullCoordinateMap) (a δ outer enlarged : ℝ)
    (u : NullFrequencyCoordinates) : ℝ :=
  parabolicConeFactor F a δ outer enlarged u * parabolicAngularFactor F δ 4 5 u nullAxis

private theorem dilatedFrequency_ne_zero {m : Form} {w : Vec} (F : NullCapChart m w)
    (δ : ℝ) {u : NullFrequencyCoordinates} (hu : u.1 ≠ 0) :
    F.toFrequency (parabolicDilation δ u) ≠ 0 := by
  simpa only [map_zero] using F.toFrequency.injective.ne (parabolicDilation_ne_zero_of_s (δ := δ) hu)

private theorem capAngularProfile_at_center {m : Form} {w : Vec} (F : NullCapChart m w)
    {δ : ℝ} (hδ : δ ≠ 0) (inner outer : ℝ) (u : NullFrequencyCoordinates) :
    capAngularProfile δ inner outer w (F.toFrequency (parabolicDilation δ u)) =
      parabolicAngularFactor F.toFrequency.toContinuousLinearMap δ inner outer u nullAxis := by
  have angle := capAngularProfile_parabolic F.toFrequency.toContinuousLinearMap hδ inner outer u nullAxis
  simp only [parabolicDilation_nullAxis] at angle
  change capAngularProfile δ inner outer (F.toFrequency nullAxis) (F.toFrequency (parabolicDilation δ u)) =
      _ at angle
  rw [F.center_eq] at angle
  exact angle

/-- The enlarged multiplier in the chart of its center. -/
theorem enlargedCapMultiplier_parabolic_eq {m : Form} {w : Vec} (F : NullCapChart m w)
    (a outer enlarged : ℝ) {δ : ℝ} (hδ : δ ≠ 0) {u : NullFrequencyCoordinates} (hu : u.1 ≠ 0) :
    enlargedCapMultiplier m δ (a * δ ^ 2) outer enlarged w (F.toFrequency (parabolicDilation δ u)) =
      parabolicEnlargedProfile F.toFrequency.toContinuousLinearMap a δ outer enlarged u := by
  rw [enlargedCapMultiplier_at_nonzero _ _ _ _ _ _ (dilatedFrequency_ne_zero F δ hu),
    thinConeProfile_parabolic F a hδ, capAngularProfile_at_center F hδ]
  rfl

/-- The angular mass computed using each center's coordinates in a common chart. -/
theorem capAngularMass_parabolic_eq {t : Finset Vec} (F : NullCoordinateMap)
    {δ : ℝ} (hδ : δ ≠ 0) (u : NullFrequencyCoordinates) (v : Vec → NullFrequencyCoordinates)
    (hCenters : ∀ w ∈ t, F (parabolicDilation δ (v w)) = w) :
    capAngularMass t δ (F (parabolicDilation δ u)) =
      ∑ w ∈ t, parabolicAngularFactor F δ (3 / 4) 1 u (v w) := by
  refine Finset.sum_congr rfl fun w hw => ?_
  calc
    _ = capAngularProfile δ (3 / 4) 1 (F (parabolicDilation δ (v w))) (F (parabolicDilation δ u)) :=
      congrArg (fun center => capAngularProfile δ (3 / 4) 1 center (F (parabolicDilation δ u)))
        (hCenters w hw).symm
    _ = _ := capAngularProfile_parabolic F hδ _ _ u (v w)

theorem capMultiplier_parabolic_eq {m : Form} {w : Vec} (F : NullCapChart m w)
    (t : Finset Vec) (a inner outer : ℝ) {δ : ℝ} (hδ : δ ≠ 0)
    {u : NullFrequencyCoordinates} (hu : u.1 ≠ 0) (v : Vec → NullFrequencyCoordinates)
    (hCenters : ∀ z ∈ t, F.toFrequency (parabolicDilation δ (v z)) = z) :
    capMultiplier t m δ (a * δ ^ 2) inner outer w (F.toFrequency (parabolicDilation δ u)) =
      parabolicConeFactor F.toFrequency.toContinuousLinearMap a δ inner outer u *
        (parabolicAngularFactor F.toFrequency.toContinuousLinearMap δ (3 / 4) 1 u nullAxis /
          regularizedAngularSum (∑ z ∈ t, parabolicAngularFactor
            F.toFrequency.toContinuousLinearMap δ (3 / 4) 1 u (v z))) := by
  have mass := capAngularMass_parabolic_eq F.toFrequency.toContinuousLinearMap hδ u v hCenters
  change capAngularMass t δ (F.toFrequency (parabolicDilation δ u)) = _ at mass
  rw [capMultiplier_at_nonzero _ _ _ _ _ _ _ (dilatedFrequency_ne_zero F δ hu), thinConeProfile_parabolic F a hδ,
    capAngularProfile_at_center F hδ, capDenominator, mass]
  rfl

end AnalysisFormalization.Analysis.ProjectiveNullCaps
