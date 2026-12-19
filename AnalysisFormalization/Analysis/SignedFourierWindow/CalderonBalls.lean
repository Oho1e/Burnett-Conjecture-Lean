module

public import AnalysisFormalization.Analysis.CenteredMaximal.MaximalLp

@[expose] public section

/-! # Ball selection for the Calderón–Zygmund decomposition -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Metric Set
open scoped ENNReal

private def exceedsLevel (g : Space → ℝ≥0∞) (a : ℝ≥0∞) (x : Space) (r : ℝ) : Prop :=
  a * volume (closedBall x r) < ∫⁻ y in closedBall x r, g y

private theorem bounded_exceeding_radii (g : Space → ℝ≥0∞) (hg : (∫⁻ y,g y) < ⊤)
    {a : ℝ≥0∞} (ha : 0<a) : ∃ R : ℝ, ∀ (x : Space) (r : ℝ), exceedsLevel g a x r → r ≤ R := by
  let balls (n : ℕ) := closedBall (0:Space) (n:ℝ)
  have increasing : Monotone balls := fun i j hij => closedBall_subset_closedBall (by exact_mod_cast hij)
  have total : (⨆ n : ℕ, volume (balls n)) = ⊤ := by
    rw [← increasing.measure_iUnion]
    dsimp only [balls]
    rw [iUnion_closedBall_nat, measure_univ_of_isAddLeftInvariant]
  have threshold : (∫⁻ y,g y) < a * ⨆ n : ℕ, volume (balls n) := by
    rwa [total, ENNReal.mul_top ha.ne']
  rw [ENNReal.mul_iSup, lt_iSup_iff] at threshold
  obtain ⟨n, excess⟩ := threshold
  refine ⟨n, ?_⟩
  intro x r hr
  by_contra! large
  have ball_volume : volume (balls n) ≤ volume (closedBall x r) := by
    rw [Measure.addHaar_closedBall_center volume x]
    exact measure_mono (closedBall_subset_closedBall large.le)
  have more := excess.trans_le (mul_le_mul_right ball_volume a)
  exact not_lt_of_ge (setLIntegral_le_lintegral _ _) (more.trans hr)

private theorem exists_last_crossing (g : Space → ℝ≥0∞) (a : ℝ≥0∞) (x : Space)
    {R r : ℝ} (bound : ∀ s, exceedsLevel g a x s → s ≤ R) (hr : 0<r)
    (initial : exceedsLevel g a x r) :
    ∃ s : ℝ, 0<s ∧ exceedsLevel g a x s ∧ ¬ exceedsLevel g a x (4*s) := by
  by_contra! no_crossing
  have every (n : ℕ) : exceedsLevel g a x ((4:ℝ)^n*r) := by
    induction n with
    | zero => simpa using initial
    | succ n ih =>
      simpa only [pow_succ', mul_assoc] using no_crossing ((4:ℝ)^n*r) (by positivity) ih
  obtain ⟨n, large⟩ := pow_unbounded_of_one_lt (R/r) (by norm_num : (1:ℝ)<4)
  exact (not_lt_of_ge (bound _ (every n))) ((div_lt_iff₀ hr).mp large)

theorem calderon_ball_selection (g : Space → ℝ≥0∞) (hg : (∫⁻ y,g y) < ⊤) (a : ℝ≥0∞) (ha : 0<a) :
    ∃ (u : Set Space) (r : Space → ℝ), u.Countable ∧ u.PairwiseDisjoint (fun x => closedBall x (r x)) ∧
      {x | a < centeredMax g x} ⊆ ⋃ x ∈ u, closedBall x (4*r x) ∧
      (∀ x ∈ u, 0<r x ∧ a * volume (closedBall x (r x)) < ∫⁻ y in closedBall x (r x), g y) ∧
      (∀ x ∈ u, (∫⁻ y in closedBall x (4*r x), g y) ≤ a*volume (closedBall x (4*r x))) := by
  classical
  obtain ⟨R, bound⟩ := bounded_exceeding_radii g hg ha
  let above := {x | a < centeredMax g x}
  have witnesses (x : Space) (hx : x ∈ above) :
      ∃ r, 0<r ∧ exceedsLevel g a x r ∧ ¬ exceedsLevel g a x (4*r) := by
    obtain ⟨r, hr, high⟩ := (centeredMax_level g a x).mp hx
    exact exists_last_crossing g a x (bound x) hr high
  choose! r crossing using witnesses
  have selected_bound (x : Space) (hx : x ∈ above) : r x ≤ R := bound x _ (crossing x hx).2.1
  obtain ⟨u, subset, disjoint, cover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    above id r R selected_bound 4 (by norm_num)
  change u.PairwiseDisjoint (fun x => closedBall x (r x)) at disjoint
  have rpos (x : Space) (hx : x ∈ u) : 0<r x := (crossing x (subset hx)).1
  have open_disjoint : u.PairwiseDisjoint (fun x => ball x (r x)) :=
    fun x hx y hy hxy => (disjoint hx hy hxy).mono ball_subset_closedBall ball_subset_closedBall
  have countable : u.Countable := open_disjoint.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun x hx => ⟨x, mem_ball_self (rpos x hx)⟩)
  refine ⟨u, r, countable, disjoint, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, inclusion⟩ := cover x hx
    exact mem_iUnion₂.mpr ⟨y, hy, inclusion (mem_closedBall_self (crossing x hx).1.le)⟩
  · exact fun x hx => ⟨rpos x hx, (crossing x (subset hx)).2.1⟩
  · exact fun x hx => le_of_not_gt (crossing x (subset hx)).2.2

end AnalysisFormalization.Analysis.SignedFourierWindow
