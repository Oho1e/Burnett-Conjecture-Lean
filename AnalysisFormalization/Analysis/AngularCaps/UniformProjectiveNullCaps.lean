module

public import AnalysisFormalization.Analysis.AngularCaps.ProjectiveNullCover
public import AnalysisFormalization.Analysis.AngularCaps.AmbientBallPacking

@[expose] public section

/-! # Separated null caps with uniform overlap bounds -/

set_option autoImplicit false
set_option maxHeartbeats 5500000

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Finset Set Metric
open scoped BigOperators

def centersMeeting (t : Finset Vec) (v : Vec) (r : ℝ) : Finset Vec := by
  classical
  exact t.filter (fun x => projectiveDist v x ≤ r)

private def signedRepresentative (v : Vec) (r : ℝ) (x : Vec) : Vec :=
  if dist x v ≤ r then x else -x

private theorem signedRepresentative_near {v x : Vec} {r : ℝ} (hx : projectiveDist v x ≤ r) :
    dist (signedRepresentative v r x) v ≤ r := by
  by_cases close : dist x v ≤ r
  · simp [signedRepresentative, close]
  · have opposite : ‖v + x‖ ≤ r := (min_le_iff.mp hx).resolve_left fun direct => by
      apply close
      simpa only [dist_comm x v, dist_eq_norm] using direct
    rw [signedRepresentative, ite_eq_right close, dist_eq_norm, show -x-v = -(v+x) by abel, norm_neg]
    exact opposite

private theorem projectiveDist_le_signedRepresentative_dist (v x y : Vec) (r : ℝ) :
    projectiveDist x y ≤ dist (signedRepresentative v r x) (signedRepresentative v r y) := by
  by_cases hx : dist x v ≤ r <;> by_cases hy : dist y v ≤ r
  · simpa only [signedRepresentative, ite_eq_left hx, ite_eq_left hy] using projectiveDist_le_dist x y
  · simp only [signedRepresentative, ite_eq_left hx, ite_eq_right hy]
    rw [dist_eq_norm, sub_neg_eq_add]
    exact min_le_right _ _
  · simp only [signedRepresentative, ite_eq_right hx, ite_eq_left hy]
    rw [dist_eq_norm, show -x-y = -(x+y) by abel, norm_neg]
    exact min_le_right _ _
  · simp only [signedRepresentative, ite_eq_right hx, ite_eq_right hy]
    rw [dist_eq_norm, show -x - -y = -(x-y) by abel, norm_neg]
    exact min_le_left _ _

theorem projectiveCaps_bounded_overlap {t : Finset Vec} {δ : ℝ} (hδ : 0 < δ)
    (hSep : (↑t : Set Vec).Pairwise (fun x y => δ/2 < projectiveDist x y))
    (R : ℝ) (hR : 0 ≤ R) (v : Vec) :
    ((centersMeeting t v (R*δ)).card : ℝ) ≤ (4*R+1)^4 := by
  let s := centersMeeting t v (R*δ)
  let c := signedRepresentative v (R*δ)
  have membership (x : Vec) (hx : x ∈ s) : x ∈ t ∧ projectiveDist v x ≤ R*δ := by
    simpa only [s, centersMeeting, Finset.mem_filter] using hx
  have near (x : Vec) (hx : x ∈ s) : dist (c x) v ≤ R*δ :=
    signedRepresentative_near (membership x hx).2
  have separated (x : Vec) (hx : x ∈ s) (y : Vec) (hy : y ∈ s) (hxy : x ≠ y) :
      2*(δ/4) ≤ dist (c x) (c y) := by
    have projected := hSep (membership x hx).1 (membership y hy).1 hxy
    have enlarged := projected.le.trans (projectiveDist_le_signedRepresentative_dist v x y (R*δ))
    linarith only [enlarged]
  have positiveRadius : 0 < δ/4 := div_pos hδ (by norm_num)
  have packing := card_ambientBall_packing_le s c v positiveRadius (mul_nonneg hR hδ.le) near separated
  have ratio : (R*δ+δ/4)/(δ/4) = 4*R+1 := by
    apply (div_eq_iff positiveRadius.ne').mpr
    ring
  exact packing.trans_eq (by rw [ratio])

theorem exists_uniform_projective_null_caps {K : Set Form} (hK : IsCompact K)
    (hs : ∀ m ∈ K, Symmetric m) (hND : ∀ m ∈ K, Nondegenerate m) :
    ∃ C : ℝ, 0 < C ∧ ∀ m ∈ K, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ t : Finset Vec,
        (↑t : Set Vec) ⊆ unitNull m ∧ (t.card : ℝ) ≤ C/δ^2 ∧
        (∀ v ∈ unitNull m, ∃ w ∈ t, projectiveDist v w < δ) ∧
        (↑t : Set Vec).Pairwise (fun x y => δ/2 < projectiveDist x y) ∧
        ∀ R : ℝ, 0 ≤ R → ∀ v : Vec, ((centersMeeting t v (R*δ)).card : ℝ) ≤ (4*R+1)^4 := by
  obtain ⟨C, positive, grid⟩ := exists_compactFamily_gridNullCover hK hs hND
  refine ⟨C, positive, fun m hm δ hδ small => ?_⟩
  obtain ⟨centers, inside, card, cover⟩ := grid m hm δ hδ small
  obtain ⟨t, subset, separated, subcover⟩ :=
    exists_projectiveSeparated_subcover centers (div_nonneg hδ.le zero_le_two)
  refine ⟨t, fun x hx => inside (subset hx),
    (Nat.cast_le.mpr (Finset.card_le_card subset)).trans card, ?_, separated,
    fun R hR v => projectiveCaps_bounded_overlap hδ separated R hR v⟩
  intro v hv
  obtain ⟨x, hx, vx⟩ := cover v hv
  obtain ⟨y, hy, xy⟩ := subcover x hx
  refine ⟨y, hy, (projectiveDist_triangle v x y).trans_lt ?_⟩
  linarith only [vx, xy, hδ]

end AnalysisFormalization.Analysis.ProjectiveNullCaps
