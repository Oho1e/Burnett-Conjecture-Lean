module

public import AnalysisFormalization.Analysis.AngularCaps.UniformNullCharts
public import AnalysisFormalization.Analysis.AngularCaps.LorentzNullLines

@[expose] public section

/-! # Uniform component bounds for quadratic forms on unit vectors -/

set_option autoImplicit false
set_option maxHeartbeats 4300000

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Set Finset Metric
open scoped BigOperators

private def unitRowSize (z : Form × Vec) : ℝ := ∑ j : Index, |rowValue z.1 z.2 j|

private theorem continuous_rowValue_of_pair (j : Index) :
    Continuous fun z : Form × Vec => rowValue z.1 z.2 j := by
  unfold rowValue
  refine continuous_finsetSum _ fun i _ => ?_
  have component : Continuous fun z : Form × Vec => z.1 i j :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  exact component.mul ((PiLp.continuous_apply 2 (fun _ : Index => ℝ) i).comp continuous_snd)

private theorem unitRowSize_pos {m : Form} (hND : Nondegenerate m)
    {x : Vec} (hx : ‖x‖ = 1) : 0 < unitRowSize (m,x) := by
  by_contra! nonpositive
  have vanishes (j : Index) : rowValue m x j = 0 := by
    have summand : |rowValue m x j| ≤ unitRowSize (m,x) :=
      Finset.single_le_sum (fun k _ => abs_nonneg (rowValue m x k)) (Finset.mem_univ j)
    exact abs_nonpos_iff.mp (summand.trans nonpositive)
  have zero : x = 0 := hND x vanishes
  simp [zero] at hx

theorem exists_uniform_unit_rowLower {K : Set Form} (hK : IsCompact K)
    (hND : ∀ m ∈ K, Nondegenerate m) :
    ∃ a : ℝ, 0 < a ∧ ∀ m ∈ K, ∀ x : Vec, ‖x‖ = 1 → ∃ j : Index, a ≤ |rowValue m x j| := by
  let S := K ×ˢ sphere (0 : Vec) 1
  have onSphere (m : Form) (hm : m ∈ K) (x : Vec) (hx : ‖x‖ = 1) : (m,x) ∈ S :=
    ⟨hm, by simpa only [mem_sphere, dist_zero_right] using hx⟩
  by_cases populated : S.Nonempty
  · have compact : IsCompact S := hK.prod (isCompact_sphere _ _)
    have continuous : Continuous unitRowSize :=
      continuous_finsetSum _ fun j _ => (continuous_rowValue_of_pair j).abs
    obtain ⟨z, hz, minimum⟩ := compact.exists_isMinOn populated continuous.continuousOn
    have directionNorm : ‖z.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.2
    have positive := unitRowSize_pos (hND z.1 hz.1) directionNorm
    refine ⟨unitRowSize z / 4, div_pos positive (by norm_num), fun m hm x hx => ?_⟩
    obtain ⟨j, _, maximum⟩ := Finset.exists_max_image
      (Finset.univ : Finset Index) (fun j => |rowValue m x j|) Finset.univ_nonempty
    refine ⟨j, (div_le_iff₀ (show (0 : ℝ) < 4 by norm_num)).mpr ?_⟩
    calc
      unitRowSize z ≤ unitRowSize (m,x) := (isMinOn_iff.mp minimum) _ (onSphere m hm x hx)
      _ ≤ ∑ _ : Index, |rowValue m x j| := Finset.sum_le_sum maximum
      _ = _ := by simp [mul_comm]
  · exact ⟨1, zero_lt_one, fun m hm x hx => (populated ⟨(m,x), onSphere m hm x hx⟩).elim⟩

def unitAxis (j : Index) : Vec := EuclideanSpace.single j (1 : ℝ)

@[simp] theorem norm_unitAxis (j : Index) : ‖unitAxis j‖ = 1 := by simp [unitAxis]

theorem pairing_unitAxis_right (m : Form) (x : Vec) (j : Index) :
    pairing m x (unitAxis j) = rowValue m x j := by
  unfold pairing
  rw [Finset.sum_eq_single j]
  · simp [unitAxis]
  · intro i _ hij
    simp [unitAxis, hij]
  · exact fun h => (h (Finset.mem_univ j)).elim

theorem exists_uniform_unitAxis_quadratic_upper {K : Set Form} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ m ∈ K, ∀ j : Index, |quadratic m (unitAxis j)| ≤ B := by
  obtain ⟨B, positive, upper⟩ := exists_uniform_row_bound hK
  refine ⟨B, positive, fun m hm j => ?_⟩
  rw [quadratic, pairing_unitAxis_right]
  exact upper m hm (unitAxis j) (by simp) j

theorem continuous_quadratic_fixed (m : Form) : Continuous (quadratic m) := by
  unfold quadratic pairing
  refine continuous_finsetSum _ fun j _ => ?_
  exact ((continuous_rowValue_of_pair j).comp (continuous_const.prodMk continuous_id)).mul
    (PiLp.continuous_apply 2 (fun _ : Index => ℝ) j)

end AnalysisFormalization.Analysis.ProjectiveNullCaps
