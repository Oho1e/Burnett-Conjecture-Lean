module

public import AnalysisFormalization.Analysis.CenteredMaximal.MaximalMoment

@[expose] public section

/-! # Passing to measurable inputs by monotone truncation -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.CenteredMaximal

open MeasureTheory Filter Set Metric
open scoped ENNReal

theorem centeredMax_mono {g h : Space → ℝ≥0∞} (hle : ∀ x, g x ≤ h x) (x : Space) :
    centeredMax g x ≤ centeredMax h x := by
  unfold centeredMax
  exact iSup_mono (fun r => ENNReal.div_le_div_right (lintegral_mono hle) _)

theorem centeredMax_iSup (f : ℕ → Space → ℝ≥0∞) (hm : ∀ n, Measurable (f n))
    (hi : Monotone f) (x : Space) :
    centeredMax (fun y => ⨆ n, f n y) x = ⨆ n, centeredMax (f n) x := by
  simp only [centeredMax, lintegral_iSup hm hi, ENNReal.iSup_div]
  exact iSup_comm

/-- Strong control of the maximal moment for measurable nonnegative input. -/
theorem centeredMax_strong_moment (g : Space → ℝ≥0∞) (hg : Measurable g) (p : ℝ) (hp : 1<p) :
    (∫⁻ x, (centeredMax g x)^p) ≤ maximalConstant p * ∫⁻ x, (g x)^p := by
  let truncated (n : ℕ) (x : Space) := min (g x) (n : ℝ≥0∞)
  have measurable_trunc (n) : Measurable (truncated n) := hg.min measurable_const
  have monotone_trunc : Monotone truncated := fun i j hij x => min_le_min_left _ (by exact_mod_cast hij)
  have finite_trunc (n : ℕ) (x : Space) : truncated n x ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness : (n : ℝ≥0∞) ≠ ⊤) (min_le_right _ _)
  have exhaustion (x : Space) : (⨆ n, truncated n x) = g x := by
    change (⨆ n : ℕ, g x ⊓ (n : ℝ≥0∞)) = g x
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have moment_eq (x : Space) : (centeredMax g x)^p = ⨆ n, (centeredMax (truncated n) x)^p := by
    have h := centeredMax_iSup truncated measurable_trunc monotone_trunc x
    simp_rw [exhaustion] at h
    rw [h]
    exact (ENNReal.orderIsoRpow p (by linarith)).map_iSup _
  simp_rw [moment_eq]
  rw [lintegral_iSup (fun n => (centeredMax_measurable (truncated n)).pow_const p)
    (fun i j hij x => ENNReal.rpow_le_rpow (centeredMax_mono (monotone_trunc hij) x) (by linarith))]
  apply iSup_le
  intro n
  let representative (x : Space) := (truncated n x).toReal
  have represents : (fun x => ENNReal.ofReal (representative x)) = truncated n :=
    funext (fun x => ENNReal.ofReal_toReal (finite_trunc n x))
  have bounded (x : Space) : representative x ≤ (n : ℝ) := by
    simpa only [representative, ENNReal.toReal_natCast] using
      ENNReal.toReal_mono (by finiteness : (n : ℝ≥0∞) ≠ ⊤) (min_le_right (g x) n)
  have bound := centeredMax_moment_bounded representative (measurable_trunc n).ennreal_toReal
    (fun _ => ENNReal.toReal_nonneg) n bounded p hp
  rw [represents] at bound
  apply bound.trans
  apply mul_le_mul_right _ (maximalConstant p)
  apply lintegral_mono
  intro x
  change (ENNReal.ofReal (representative x))^p ≤ (g x)^p
  rw [congrFun represents x]
  exact ENNReal.rpow_le_rpow (min_le_left (g x) n) (by linarith)

end AnalysisFormalization.Analysis.CenteredMaximal
