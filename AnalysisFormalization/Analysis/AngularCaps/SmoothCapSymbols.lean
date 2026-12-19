module

public import AnalysisFormalization.Analysis.AngularCaps.SmoothCapProfiles

@[expose] public section

/-! # Normalized angular multipliers and their enlarged cutoffs -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Set Finset
open scoped ContDiff BigOperators

def capAngularMass (t : Finset Vec) (δ : ℝ) (ξ : Vec) : ℝ :=
  ∑ w ∈ t, capAngularProfile δ (3 / 4) 1 w ξ

def capDenominator (t : Finset Vec) (δ : ℝ) (ξ : Vec) : ℝ :=
  capAngularMass t δ ξ + descendingProfile (1 / 4) (1 / 2) (capAngularMass t δ ξ)

theorem capAngularMass_nonneg (t : Finset Vec) (δ : ℝ) (ξ : Vec) :
    0 ≤ capAngularMass t δ ξ :=
  Finset.sum_nonneg fun w _ => (capAngularProfile_range _ _ _ w ξ).1

theorem capAngularProfile_le_mass {t : Finset Vec} (δ : ℝ) {w : Vec} (hw : w ∈ t) (ξ : Vec) :
    capAngularProfile δ (3 / 4) 1 w ξ ≤ capAngularMass t δ ξ :=
  Finset.single_le_sum (fun v _ => (capAngularProfile_range _ _ _ v ξ).1) hw

theorem capAngularMass_le_denominator (t : Finset Vec) (δ : ℝ) (ξ : Vec) :
    capAngularMass t δ ξ ≤ capDenominator t δ ξ :=
  le_add_of_nonneg_right (descendingProfile_range _ _ _).1

theorem capDenominator_uniform_pos (t : Finset Vec) (δ : ℝ) (ξ : Vec) :
    1 / 4 ≤ capDenominator t δ ξ := by
  by_cases low : capAngularMass t δ ξ ≤ 1 / 4
  · rw [capDenominator, descendingProfile_eq_one (by norm_num) low]
    linarith only [capAngularMass_nonneg t δ ξ]
  · exact (lt_of_not_ge low).le.trans (capAngularMass_le_denominator t δ ξ)

private theorem capDenominator_pos (t : Finset Vec) (δ : ℝ) (ξ : Vec) :
    0 < capDenominator t δ ξ :=
  (by norm_num : (0 : ℝ) < 1 / 4).trans_le (capDenominator_uniform_pos t δ ξ)

theorem capDenominator_eq_mass_of_one_le {t : Finset Vec} {δ : ℝ} {ξ : Vec}
    (h : 1 ≤ capAngularMass t δ ξ) : capDenominator t δ ξ = capAngularMass t δ ξ := by
  rw [capDenominator, descendingProfile_eq_zero (by norm_num)
    (show 1 / 2 ≤ capAngularMass t δ ξ by linarith only [h]), add_zero]

theorem capAngularMass_degreeZero (t : Finset Vec) (δ : ℝ) : DegreeZero (capAngularMass t δ) := by
  intro a ha ξ
  exact Finset.sum_congr rfl fun w _ => capAngularProfile_degreeZero _ _ _ w a ha ξ

theorem capDenominator_degreeZero (t : Finset Vec) (δ : ℝ) : DegreeZero (capDenominator t δ) := by
  intro a ha ξ
  simp only [capDenominator, capAngularMass_degreeZero t δ a ha ξ]

theorem capDenominator_contDiffOn {t : Finset Vec} (hw : ∀ w ∈ t, w ≠ 0) (δ : ℝ) :
    ContDiffOn ℝ ∞ (capDenominator t δ) puncturedFrequency := by
  have mass : ContDiffOn ℝ ∞ (capAngularMass t δ) puncturedFrequency :=
    ContDiffOn.sum fun w hw_t => capAngularProfile_contDiffOn _ _ _ (hw w hw_t)
  exact mass.add ((descendingProfile_contDiff _ _).comp_contDiffOn mass)

def capMultiplier (t : Finset Vec) (m : Form) (δ η inner outer : ℝ) (w ξ : Vec) : ℝ := by
  classical
  exact if ξ = 0 then 0 else
    thinConeProfile m η inner outer ξ * (capAngularProfile δ (3 / 4) 1 w ξ / capDenominator t δ ξ)

def enlargedCapMultiplier (m : Form) (δ η outer enlarged : ℝ) (w ξ : Vec) : ℝ := by
  classical
  exact if ξ = 0 then 0 else
    thinConeProfile m η outer enlarged ξ * capAngularProfile δ 4 5 w ξ

theorem capMultiplier_at_nonzero (t : Finset Vec) (m : Form) (δ η inner outer : ℝ) (w : Vec)
    {ξ : Vec} (hξ : ξ ≠ 0) :
    capMultiplier t m δ η inner outer w ξ =
      thinConeProfile m η inner outer ξ * (capAngularProfile δ (3 / 4) 1 w ξ / capDenominator t δ ξ) := by
  classical
  exact ite_eq_right hξ

theorem enlargedCapMultiplier_at_nonzero (m : Form) (δ η outer enlarged : ℝ) (w : Vec)
    {ξ : Vec} (hξ : ξ ≠ 0) :
    enlargedCapMultiplier m δ η outer enlarged w ξ =
      thinConeProfile m η outer enlarged ξ * capAngularProfile δ 4 5 w ξ := by
  classical
  exact ite_eq_right hξ

@[simp] theorem capMultiplier_zero (t : Finset Vec) (m : Form) (δ η inner outer : ℝ) (w : Vec) :
    capMultiplier t m δ η inner outer w 0 = 0 := by
  classical
  simp [capMultiplier]

@[simp] theorem enlargedCapMultiplier_zero (m : Form) (δ η outer enlarged : ℝ) (w : Vec) :
    enlargedCapMultiplier m δ η outer enlarged w 0 = 0 := by
  classical
  simp [enlargedCapMultiplier]

theorem capMultiplier_contDiffOn {t : Finset Vec} (ht : ∀ w ∈ t, w ≠ 0)
    (m : Form) (δ : ℝ) {η : ℝ} (hη : 0 < η) (inner outer : ℝ) {w : Vec} (hw : w ≠ 0) :
    ContDiffOn ℝ ∞ (capMultiplier t m δ η inner outer w) puncturedFrequency := by
  have ratio := (capAngularProfile_contDiffOn δ (3 / 4) 1 hw).div
    (capDenominator_contDiffOn ht δ) (fun ξ _ => (capDenominator_pos t δ ξ).ne')
  exact ((thinConeProfile_contDiffOn m hη inner outer).mul ratio).congr
    fun ξ hξ => capMultiplier_at_nonzero t m δ η inner outer w hξ

theorem enlargedCapMultiplier_contDiffOn (m : Form) (δ : ℝ) {η : ℝ} (hη : 0 < η)
    (outer enlarged : ℝ) {w : Vec} (hw : w ≠ 0) :
    ContDiffOn ℝ ∞ (enlargedCapMultiplier m δ η outer enlarged w) puncturedFrequency :=
  ((thinConeProfile_contDiffOn m hη outer enlarged).mul (capAngularProfile_contDiffOn δ 4 5 hw)).congr
    fun _ hξ => enlargedCapMultiplier_at_nonzero m δ η outer enlarged w hξ

theorem capMultiplier_degreeZero (t : Finset Vec) (m : Form) (δ η inner outer : ℝ) (w : Vec) :
    DegreeZero (capMultiplier t m δ η inner outer w) := by
  intro a ha ξ
  by_cases hξ : ξ = 0
  · simp [hξ]
  · rw [capMultiplier_at_nonzero _ _ _ _ _ _ _ (smul_ne_zero ha hξ),
      capMultiplier_at_nonzero _ _ _ _ _ _ _ hξ, thinConeProfile_degreeZero _ _ _ _ a ha ξ,
      capAngularProfile_degreeZero _ _ _ _ a ha ξ, capDenominator_degreeZero _ _ a ha ξ]

theorem enlargedCapMultiplier_degreeZero (m : Form) (δ η outer enlarged : ℝ) (w : Vec) :
    DegreeZero (enlargedCapMultiplier m δ η outer enlarged w) := by
  intro a ha ξ
  by_cases hξ : ξ = 0
  · simp [hξ]
  · rw [enlargedCapMultiplier_at_nonzero _ _ _ _ _ _ (smul_ne_zero ha hξ),
      enlargedCapMultiplier_at_nonzero _ _ _ _ _ _ hξ, thinConeProfile_degreeZero _ _ _ _ a ha ξ,
      capAngularProfile_degreeZero _ _ _ _ a ha ξ]

theorem capMultiplier_range {t : Finset Vec} (m : Form) (δ η inner outer : ℝ) {w : Vec}
    (hw : w ∈ t) (ξ : Vec) :
    0 ≤ capMultiplier t m δ η inner outer w ξ ∧ capMultiplier t m δ η inner outer w ξ ≤ 1 := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · rw [capMultiplier_at_nonzero t m δ η inner outer w hξ]
    have positive := capDenominator_pos t δ ξ
    have cone := thinConeProfile_range m η inner outer ξ
    have angular := capAngularProfile_range δ (3 / 4) 1 w ξ
    have nonneg := div_nonneg angular.1 positive.le
    have upper := (div_le_one positive).mpr
      ((capAngularProfile_le_mass δ hw ξ).trans (capAngularMass_le_denominator t δ ξ))
    exact ⟨mul_nonneg cone.1 nonneg, by simpa only [one_mul] using mul_le_mul cone.2 upper nonneg zero_le_one⟩

theorem enlargedCapMultiplier_range (m : Form) (δ η outer enlarged : ℝ) (w ξ : Vec) :
    0 ≤ enlargedCapMultiplier m δ η outer enlarged w ξ ∧ enlargedCapMultiplier m δ η outer enlarged w ξ ≤ 1 := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · rw [enlargedCapMultiplier_at_nonzero m δ η outer enlarged w hξ]
    have cone := thinConeProfile_range m η outer enlarged ξ
    have angular := capAngularProfile_range δ 4 5 w ξ
    exact ⟨mul_nonneg cone.1 angular.1,
      by simpa only [one_mul] using mul_le_mul cone.2 angular.2 angular.1 zero_le_one⟩

theorem capMultiplier_partition_eq_one (t : Finset Vec) (m : Form) {δ η inner outer : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hIn : 0 ≤ inner) (hIO : inner < outer) {ξ : Vec} (hξ : ξ ≠ 0)
    (hCone : |quadratic m ξ| ≤ inner * η * ‖ξ‖^2)
    (hCover : ∃ w ∈ t, projectiveWedgeSq ξ w ≤ ((3 / 4) * δ)^2) :
    ∑ w ∈ t, capMultiplier t m δ η inner outer w ξ = 1 := by
  obtain ⟨w, hw, inside⟩ := hCover
  have cap_one := capAngularProfile_eq_one hδ (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    (show (3 / 4 : ℝ) < 1 by norm_num) inside
  have mass_bound := capAngularProfile_le_mass δ hw ξ
  rw [cap_one] at mass_bound
  simp only [capMultiplier_at_nonzero _ _ _ _ _ _ _ hξ, ← Finset.mul_sum, ← Finset.sum_div]
  change thinConeProfile m η inner outer ξ * (capAngularMass t δ ξ / capDenominator t δ ξ) = 1
  rw [thinConeProfile_eq_one hη hIn hIO hξ hCone, capDenominator_eq_mass_of_one_le mass_bound,
    div_self ((zero_lt_one.trans_le mass_bound).ne'), mul_one]

theorem enlargedCapMultiplier_eq_one (m : Form) {δ η outer enlarged : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hOut : 0 ≤ outer) (hOE : outer < enlarged)
    {w ξ : Vec} (hξ : ξ ≠ 0) (hAngle : projectiveWedgeSq ξ w ≤ (4 * δ)^2)
    (hCone : |quadratic m ξ| ≤ outer * η * ‖ξ‖^2) :
    enlargedCapMultiplier m δ η outer enlarged w ξ = 1 := by
  rw [enlargedCapMultiplier_at_nonzero m δ η outer enlarged w hξ,
    thinConeProfile_eq_one hη hOut hOE hξ hCone,
    capAngularProfile_eq_one hδ (by norm_num) (by norm_num) hAngle, one_mul]

end AnalysisFormalization.Analysis.ProjectiveNullCaps
