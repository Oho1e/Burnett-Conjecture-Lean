module

public import AnalysisFormalization.Analysis.CubicEnergy.FrequencySplit

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A03

open AnalysisFormalization.A02.FrequencySplit
open scoped BigOperators

section Coordinates

variable {𝕜 V F ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [Fintype ι] {k : ℕ}

/-- Expand every input in a finite family of axes with contractive coordinates.
The operator norm is bounded by the sum of the norms of the coordinate evaluations. -/
theorem multilinear_opNorm_le_sum_coordinates (axis : ι → V) (coord : V → ι → 𝕜)
    (reconstruct : ∀ v, ∑ j, coord v j • axis j = v)
    (hcoord : ∀ v j, ‖coord v j‖ ≤ ‖v‖) (D : V [×k]→L[𝕜] F) :
    ‖D‖ ≤ ∑ c : Fin k → ι, ‖D (fun i => axis (c i))‖ := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro v
  have expand : D v =
      ∑ c : Fin k → ι, (∏ i, coord (v i) (c i)) • D (fun i => axis (c i)) := by
    calc
      D v = D (fun i => ∑ j, coord (v i) j • axis j) :=
        congrArg (fun u => D u) (funext fun i => (reconstruct (v i)).symm)
      _ = ∑ c : Fin k → ι, D (fun i => coord (v i) (c i) • axis (c i)) :=
        D.map_sum (fun i j => coord (v i) j • axis j)
      _ = _ := Finset.sum_congr rfl fun c _ =>
        D.map_smul_univ (fun i => coord (v i) (c i)) (fun i => axis (c i))
  rw [expand, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro c _
  rw [norm_smul, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hcoord (v i) (c i)))
    (norm_nonneg _)

/-- A uniform bound on all ordered coordinate evaluations costs one factor
of the number of axes for each multilinear input. -/
theorem multilinear_opNorm_le_of_coordinate_bounds (axis : ι → V) (coord : V → ι → 𝕜)
    (reconstruct : ∀ v, ∑ j, coord v j • axis j = v)
    (hcoord : ∀ v j, ‖coord v j‖ ≤ ‖v‖) (D : V [×k]→L[𝕜] F) {B : ℝ}
    (h : ∀ c : Fin k → ι, ‖D (fun i => axis (c i))‖ ≤ B) :
    ‖D‖ ≤ (Fintype.card ι : ℝ) ^ k * B := by
  classical
  calc
    ‖D‖ ≤ ∑ c : Fin k → ι, ‖D (fun i => axis (c i))‖ :=
      multilinear_opNorm_le_sum_coordinates axis coord reconstruct hcoord D
    _ ≤ ∑ _c : Fin k → ι, B := Finset.sum_le_sum fun c _ => h c
    _ = _ := by simp [nsmul_eq_mul]

end Coordinates

/-- The block (first spatial, second spatial, frequency) and its Euclidean coordinate. -/
abbrev AmplitudeAxis := Fin 3 × Fin 4

/-- A standard coordinate vector in one of the three amplitude blocks. -/
def amplitudeAxisVector (slot : AmplitudeAxis) : E × E × E :=
  if slot.1 = 0 then (EuclideanSpace.single slot.2 1, 0, 0)
  else if slot.1 = 1 then (0, EuclideanSpace.single slot.2 1, 0)
  else (0, 0, EuclideanSpace.single slot.2 1)

private theorem sum_euclidean_coordinates (v : E) :
    ∑ j : Fin 4, v j • EuclideanSpace.single j (1 : ℝ) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private def amplitudeCoordinate (v : E × E × E) (slot : AmplitudeAxis) : ℝ :=
  if slot.1 = 0 then v.1 slot.2 else if slot.1 = 1 then v.2.1 slot.2 else v.2.2 slot.2

private theorem sum_amplitude_coordinates (v : E × E × E) :
    ∑ s : AmplitudeAxis, amplitudeCoordinate v s • amplitudeAxisVector s = v := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  apply Prod.ext
  · simp [amplitudeCoordinate, amplitudeAxisVector, Prod.fst_sum, sum_euclidean_coordinates]
  · apply Prod.ext <;>
      simp [amplitudeCoordinate, amplitudeAxisVector, Prod.fst_sum, Prod.snd_sum,
        sum_euclidean_coordinates]

private theorem norm_amplitude_coordinate_le (v : E × E × E) (s : AmplitudeAxis) :
    ‖amplitudeCoordinate v s‖ ≤ ‖v‖ := by
  unfold amplitudeCoordinate
  split_ifs
  · exact (PiLp.norm_apply_le v.1 s.2).trans (norm_fst_le v)
  · exact (PiLp.norm_apply_le v.2.1 s.2).trans ((norm_fst_le v.2).trans (norm_snd_le v))
  · exact (PiLp.norm_apply_le v.2.2 s.2).trans ((norm_snd_le v.2).trans (norm_snd_le v))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k m n : ℕ} {B : ℝ}

/-- Joint amplitude directions are measured in the product norm on the three blocks. -/
theorem amplitude_opNorm_le_of_axis_bounds (D : (E × E × E) [×k]→L[ℝ] F)
    (h : ∀ c : Fin k → AmplitudeAxis, ‖D (fun i => amplitudeAxisVector (c i))‖ ≤ B) :
    ‖D‖ ≤ (12 : ℝ) ^ k * B := by
  simpa [AmplitudeAxis, Fintype.card_prod] using
    multilinear_opNorm_le_of_coordinate_bounds amplitudeAxisVector amplitudeCoordinate
      sum_amplitude_coordinates norm_amplitude_coordinate_le D h

/-- On one Euclidean block there are four choices for each input direction. -/
theorem euclidean_opNorm_le_of_axis_bounds (D : E [×k]→L[ℝ] F)
    (h : ∀ c : Fin k → Fin 4, ‖D (fun i => EuclideanSpace.single (c i) 1)‖ ≤ B) :
    ‖D‖ ≤ (4 : ℝ) ^ k * B := by
  simpa using multilinear_opNorm_le_of_coordinate_bounds
    (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)) (fun (v : E) j => v j)
    sum_euclidean_coordinates (fun v j => PiLp.norm_apply_le v j) D h

/-- Evaluate first on the outer axes, then on the inner axes. The orders add in the exponent. -/
theorem nested_opNorm_le_of_axis_bounds (D : E [×m]→L[ℝ] (E [×n]→L[ℝ] F))
    (h : ∀ (c : Fin m → Fin 4) (d : Fin n → Fin 4),
      ‖D (fun i => EuclideanSpace.single (c i) 1) (fun j => EuclideanSpace.single (d j) 1)‖ ≤ B) :
    ‖D‖ ≤ (4 : ℝ) ^ (m + n) * B := by
  rw [pow_add, mul_assoc]
  exact euclidean_opNorm_le_of_axis_bounds D fun c =>
    euclidean_opNorm_le_of_axis_bounds _ (h c)

/-- The mixed jet in the symbol budget, with spatial order `m` and frequency order `n`. -/
theorem mixed_iteratedFDeriv_norm_le_of_axis_bounds (r : E → E → F) (x ξ : E)
    (h : ∀ (c : Fin m → Fin 4) (d : Fin n → Fin 4),
      ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (r y) ξ) x
        (fun i => EuclideanSpace.single (c i) 1) (fun j => EuclideanSpace.single (d j) 1)‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (r y) ξ) x‖ ≤ (4 : ℝ) ^ (m + n) * B :=
  nested_opNorm_le_of_axis_bounds _ h

end AnalysisFormalization.A03
