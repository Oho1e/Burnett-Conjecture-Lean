module

public import AnalysisFormalization.Analysis.AllScaleTransfer.RadianTrilinearSymmetry
public import AnalysisFormalization.Analysis.AngularCaps.ComparableTriadAngle

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4800000

noncomputable section

namespace AnalysisFormalization.A05

open MeasureTheory
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.Analysis.ProjectiveNullCaps (lowSlotWeight comparableSlotWeight)
open AnalysisFormalization.Analysis.CapFourier (radianTrilinearForm radianTrilinearWeight
  integrable_radianTrilinearWeight_of_bounded)

/-- Three low-slot weights and their complement on one signed triad. -/
def radianFourBranchWeight (ϑ : ℝ → ℝ) (κ : ℝ) (i : Fin 4) (p : Joint) : ℝ :=
  let r := -(p.1+p.2)
  ![lowSlotWeight ϑ κ p.1 p.2 r,lowSlotWeight ϑ κ p.2 r p.1,
    lowSlotWeight ϑ κ r p.1 p.2,comparableSlotWeight ϑ κ p.1 p.2 r] i

def radianFourBranchSymbol (ϑ : ℝ → ℝ) (κ : ℝ) (m : Joint → ℂ) (i : Fin 4) (p : Joint) : ℂ :=
  (radianFourBranchWeight ϑ κ i p : ℂ) * m p

theorem radianFourBranchSymbol_sum (ϑ : ℝ → ℝ) (κ : ℝ) (m : Joint → ℂ) (p : Joint) :
    ∑ i : Fin 4, radianFourBranchSymbol ϑ κ m i p = m p := by
  simp only [radianFourBranchSymbol, ← Finset.sum_mul, ← Complex.ofReal_sum, radianFourBranchWeight,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero,
    comparableSlotWeight]
  push_cast
  ring

private theorem measurable_radianFourBranchWeight (ϑ : ℝ → ℝ) (hϑ : Measurable ϑ)
    (κ : ℝ) (i : Fin 4) : Measurable (radianFourBranchWeight ϑ κ i) := by
  have low (x y z : Joint → E) (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) :
      Measurable (fun p => lowSlotWeight ϑ κ (x p) (y p) (z p)) := by
    unfold lowSlotWeight
    have denominator : Measurable (fun p => κ^2 * (‖y p‖^2 + ‖z p‖^2)) :=
      measurable_const.mul ((hy.norm.pow_const (2 : ℕ)).add (hz.norm.pow_const (2 : ℕ)))
    exact hϑ.comp ((hx.norm.pow_const (2 : ℕ)).div denominator)
  let r (p : Joint) := -(p.1+p.2)
  have measurable_r : Measurable r := (measurable_fst.add measurable_snd).neg
  have first := low Prod.fst Prod.snd r measurable_fst measurable_snd measurable_r
  have second := low Prod.snd r Prod.fst measurable_snd measurable_r measurable_fst
  have third := low r Prod.fst Prod.snd measurable_r measurable_fst measurable_snd
  fin_cases i
  · exact first
  · exact second
  · exact third
  · exact ((measurable_const.sub first).sub second).sub third

private theorem norm_radianFourBranchWeight_le (ϑ : ℝ → ℝ)
    (hϑ : ∀ t ≥ 0, ‖ϑ t‖ ≤ 1) (κ : ℝ) (i : Fin 4) (p : Joint) :
    ‖radianFourBranchWeight ϑ κ i p‖ ≤ 4 := by
  have low (x y z : E) : ‖lowSlotWeight ϑ κ x y z‖ ≤ 1 := by
    unfold lowSlotWeight
    exact hϑ _ (by positivity)
  fin_cases i
  · exact (low _ _ _).trans (by norm_num)
  · exact (low _ _ _).trans (by norm_num)
  · exact (low _ _ _).trans (by norm_num)
  · change ‖comparableSlotWeight ϑ κ p.1 p.2 (-(p.1+p.2))‖ ≤ 4
    let r := -(p.1+p.2)
    let a := lowSlotWeight ϑ κ p.1 p.2 r
    let b := lowSlotWeight ϑ κ p.2 r p.1
    let c := lowSlotWeight ϑ κ r p.1 p.2
    change ‖1-a-b-c‖ ≤ 4
    calc
      _ ≤ ‖(1 : ℝ)‖ + ‖a‖ + ‖b‖ + ‖c‖ :=
        (norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
      _ ≤ 4 := by
        rw [norm_one]
        linarith only [low p.1 p.2 r, low p.2 r p.1, low r p.1 p.2]

theorem radianTrilinearForm_actual_four_branches (ϑ : ℝ → ℝ) (hϑ : Measurable ϑ)
    (hRange : ∀ t ≥ 0, ‖ϑ t‖ ≤ 1) (κ : ℝ)
    (m : Joint → ℂ) (hm : Measurable m) (B : ℝ) (hB : ∀ p, ‖m p‖ ≤ B)
    (f g h : SchwartzMap E ℂ) :
    radianTrilinearForm m f g h =
      ∑ i : Fin 4, radianTrilinearForm (radianFourBranchSymbol ϑ κ m i) f g h := by
  have integrable_branch (i : Fin 4) :
      Integrable (radianTrilinearWeight (radianFourBranchSymbol ϑ κ m i) f g h) := by
    have measurable_branch : Measurable (radianFourBranchSymbol ϑ κ m i) :=
      (Complex.continuous_ofReal.measurable.comp (measurable_radianFourBranchWeight ϑ hϑ κ i)).mul hm
    apply integrable_radianTrilinearWeight_of_bounded _ measurable_branch.aestronglyMeasurable (4 * B) _ f g h
    intro p
    simp only [radianFourBranchSymbol, norm_mul, Complex.norm_real]
    exact mul_le_mul (norm_radianFourBranchWeight_le ϑ hRange κ i p) (hB p) (norm_nonneg _) (by norm_num)
  rw [← radianTrilinearForm_sum Finset.univ _ f g h (fun i _ => integrable_branch i)]
  congr 1
  exact (funext (radianFourBranchSymbol_sum ϑ κ m)).symm

/-- Rotation brings the second and third low-slot weights to the first slot. -/
theorem radianTrilinearForm_rotate_low_branches (ϑ : ℝ → ℝ) (κ : ℝ) (m : Joint → ℂ)
    (f g h : SchwartzMap E ℂ) :
    radianTrilinearForm (radianFourBranchSymbol ϑ κ m 1) f g h =
      radianTrilinearForm (radianFourBranchSymbol ϑ κ (m ∘ radianCycle.symm) 0) g h f ∧
    radianTrilinearForm (radianFourBranchSymbol ϑ κ m 2) f g h =
      radianTrilinearForm (radianFourBranchSymbol ϑ κ (m ∘ radianCycle) 0) h f g := by
  have rotates (p : Joint) : -((radianCycle p).1 + (radianCycle p).2) = p.1 := by
    change -(p.2 + -(p.1+p.2)) = p.1
    abel
  have first : (radianFourBranchSymbol ϑ κ (m ∘ radianCycle.symm) 0) ∘ radianCycle =
      radianFourBranchSymbol ϑ κ m 1 := by
    funext p
    simp only [radianFourBranchSymbol, radianFourBranchWeight, Function.comp_apply,
      Matrix.cons_val_zero, MeasurableEquiv.symm_apply_apply, rotates p]
    rfl
  have second : radianFourBranchSymbol ϑ κ m 2 ∘ radianCycle =
      radianFourBranchSymbol ϑ κ (m ∘ radianCycle) 0 := by
    funext p
    simp only [radianFourBranchSymbol, radianFourBranchWeight, Function.comp_apply,
      Matrix.cons_val_zero, rotates p]
    rfl
  exact ⟨by rw [← first]; exact radianTrilinearForm_cycle _ g h f,
    by rw [← second]; exact (radianTrilinearForm_cycle _ f g h).symm⟩

end AnalysisFormalization.A05
