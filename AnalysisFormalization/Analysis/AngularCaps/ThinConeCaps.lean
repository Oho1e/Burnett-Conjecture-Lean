module

public import AnalysisFormalization.Analysis.AngularCaps.ThinConeProjection
public import AnalysisFormalization.Analysis.AngularCaps.ProjectiveWedgeCaps

@[expose] public section

/-! # Uniform null caps for all widths in a thin cone -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Set Finset

private theorem normalized_center {w : Vec} (hw : ‖w‖ = 1) : w ≠ 0 ∧ unitRep w = w := by
  refine ⟨fun h => ?_, by simp [unitRep, hw]⟩
  simp [h] at hw

theorem exists_uniform_thinCone_wedge_caps {K : Set Form} (hK : IsCompact K)
    (hSym : ∀ m ∈ K, Symmetric m) (hND : ∀ m ∈ K, Nondegenerate m)
    (Cout : ℝ) (hOut : 0 ≤ Cout) :
    ∃ D c₀ : ℝ, 0 < D ∧ 0 < c₀ ∧ ∀ m ∈ K, ∀ κ : ℝ, 0 < κ → κ < 1 / 16 →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∃ t : Finset Vec, (↑t : Set Vec) ⊆ unitNull m ∧ (t.card : ℝ) ≤ D / δ^2 ∧
        (↑t : Set Vec).Pairwise (fun x y => δ / 4 < projectiveDist x y) ∧
        (∀ ε : ℝ, 0 ≤ ε → ε ≤ Cout * (c * κ * δ^2) →
          ∀ ξ : Vec, ξ ≠ 0 → |quadratic m ξ| ≤ ε * ‖ξ‖^2 →
          ∃ w ∈ t,
            (‖unitRep ξ - w‖ < 3 * δ / 4 ∨ ‖unitRep ξ + w‖ < 3 * δ / 4) ∧
              projectiveWedgeSq ξ w < (3 * δ / 4)^2) ∧
        ∀ R : ℝ, 0 ≤ R → ∀ ξ : Vec, ξ ≠ 0 →
          ((wedgeCentersMeeting t ξ (R * δ)).card : ℝ) ≤ (16 * R + 1)^4 := by
  obtain ⟨A, ε₀, positive_A, positive_ε, projection⟩ := exists_uniform_unitNull_projection hK hSym hND
  obtain ⟨C, positive_C, null_caps⟩ := exists_uniform_projective_null_caps hK hSym hND
  let eMax := min ε₀ (1 / (4 * A))
  let c₀ := eMax / (1 + Cout)
  have denominator : 0 < 1 + Cout := by linarith only [hOut]
  have positive_max : 0 < eMax := lt_min positive_ε (one_div_pos.mpr (mul_pos (by norm_num) positive_A))
  refine ⟨4 * C, c₀, mul_pos (by norm_num) positive_C, div_pos positive_max denominator, ?_⟩
  intro m hm κ _ small_κ δ positive_δ small_δ c positive_c small_c
  obtain ⟨t, unit_null, count, cover, separation, overlap⟩ :=
    null_caps m hm (δ / 2) (half_pos positive_δ) (by linarith only [small_δ])
  have scaled_count : (t.card : ℝ) ≤ 4 * C / δ^2 := count.trans_eq (by
    field_simp [positive_δ.ne']
    ring)
  have scaled_separation : (↑t : Set Vec).Pairwise (fun x y => δ / 4 < projectiveDist x y) := by
    intro x hx y hy hxy
    linarith only [separation hx hy hxy]
  refine ⟨t, unit_null, scaled_count, scaled_separation, ?_, ?_⟩
  · intro ε nonnegative_ε width ξ nonzero quadratic_bound
    have coefficient : Cout * c * κ ≤ eMax := by
      calc
        _ ≤ Cout * c * 1 := mul_le_mul_of_nonneg_left (by linarith only [small_κ])
          (mul_nonneg hOut positive_c.le)
        _ ≤ (1 + Cout) * c := by linarith only [positive_c]
        _ ≤ (1 + Cout) * c₀ := mul_le_mul_of_nonneg_left small_c denominator.le
        _ = eMax := by rw [mul_comm]; exact div_mul_cancel₀ _ denominator.ne'
    have width_bound : ε ≤ eMax * δ^2 := width.trans (by
      rw [show Cout * (c * κ * δ^2) = (Cout * c * κ) * δ^2 by ring]
      exact mul_le_mul_of_nonneg_right coefficient (sq_nonneg _))
    have delta_square : δ^2 ≤ δ := by
      rw [pow_two]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left small_δ positive_δ.le
    have within_projection : ε ≤ ε₀ := width_bound.trans
      ((mul_le_of_le_one_right positive_max.le (delta_square.trans small_δ)).trans (min_le_left _ _))
    have projection_error : A * ε ≤ δ / 4 := by
      have scaled_max : A * eMax ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left (min_le_right ε₀ (1 / (4 * A))) positive_A.le).trans_eq
          (by field_simp [positive_A.ne'])
      calc
        _ ≤ A * (eMax * δ^2) := mul_le_mul_of_nonneg_left width_bound positive_A.le
        _ = (A * eMax) * δ^2 := by ring
        _ ≤ (1 / 4) * δ^2 := mul_le_mul_of_nonneg_right scaled_max (sq_nonneg _)
        _ ≤ (1 / 4) * δ := mul_le_mul_of_nonneg_left delta_square (by norm_num)
        _ = _ := by ring
    obtain ⟨v, hv, projected⟩ := projection m hm ε nonnegative_ε within_projection ξ nonzero quadratic_bound
    obtain ⟨w, hw, covered⟩ := cover v hv
    have projected_distance : projectiveDist (unitRep ξ) v ≤ A * ε := (min_le_left _ _).trans projected
    have distance : projectiveDist (unitRep ξ) w < 3 * δ / 4 :=
      (projectiveDist_triangle (unitRep ξ) v w).trans_lt
        (by linarith only [projected_distance, covered, projection_error])
    obtain ⟨center_nonzero, center_normalized⟩ := normalized_center (unit_null hw).1
    have compare := (projectiveWedgeSq_compare_unitRep_dist nonzero center_nonzero).2
    rw [center_normalized] at compare
    exact ⟨w, hw, min_lt_iff.mp distance,
      compare.trans_lt ((sq_lt_sq₀ (projectiveDist_nonneg _ _) (by positivity)).mpr distance)⟩
  · intro R nonnegative ξ nonzero
    have included : wedgeCentersMeeting t ξ (R * δ) ⊆ centersMeeting t (unitRep ξ) ((4 * R) * (δ / 2)) := by
      classical
      intro w hw
      simp only [wedgeCentersMeeting, Finset.mem_filter] at hw
      simp only [centersMeeting, Finset.mem_filter]
      obtain ⟨center_nonzero, center_normalized⟩ := normalized_center (unit_null hw.1).1
      have distance := projectiveDist_unitRep_le_of_wedgeSq_le nonzero center_nonzero
        (mul_nonneg nonnegative positive_δ.le) hw.2
      rw [center_normalized, show 2 * (R * δ) = (4 * R) * (δ / 2) by ring] at distance
      exact ⟨hw.1, distance⟩
    have count_le : ((wedgeCentersMeeting t ξ (R * δ)).card : ℝ) ≤
        ((centersMeeting t (unitRep ξ) ((4 * R) * (δ / 2))).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card included)
    refine (count_le.trans (overlap (4 * R) (by positivity) (unitRep ξ))).trans_eq ?_
    congr 1
    ring

end AnalysisFormalization.Analysis.ProjectiveNullCaps
