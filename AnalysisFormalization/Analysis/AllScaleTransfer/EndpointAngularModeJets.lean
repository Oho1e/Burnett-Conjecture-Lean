module

public import AnalysisFormalization.Analysis.AllScaleTransfer.EightDimensionalModeSummation
public import AnalysisFormalization.Analysis.AngularCaps.ParabolicProfileJets
public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.RadianFrequency
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-! # Sphere derivative bounds for endpoint angular Fourier modes -/

set_option autoImplicit false
set_option maxHeartbeats 4500000

noncomputable section

namespace AnalysisFormalization.A05

open Metric Set AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A03 (spatialLatticeVector spatialLatticeWeight spatialModePhase)
open AnalysisFormalization.Analysis.ProjectiveNullCaps (exists_uniform_right_slice_iteratedFDeriv)
open scoped ContDiff RealInnerProductSpace BigOperators

/-- The unit direction with its original sign. -/
def endpointDirection (ξ : E) : E := ‖ξ‖⁻¹ • ξ

theorem endpointDirection_pos_smul (t : ℝ) (ht : 0 < t) (ξ : E) :
    endpointDirection (t • ξ) = endpointDirection ξ := by
  simp only [endpointDirection, norm_smul, Real.norm_of_nonneg ht.le, mul_inv_rev, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

theorem endpointDirection_mem_sphere {ξ : E} (hξ : ξ ≠ 0) :
    endpointDirection ξ ∈ sphere (0 : E) 1 := by
  rw [mem_sphere, dist_zero_right]
  exact norm_smul_inv_norm (𝕜 := ℝ) hξ

theorem endpointDirection_contDiffOn : ContDiffOn ℝ ∞ endpointDirection {ξ : E | ξ ≠ 0} := by
  have smooth_norm : ContDiffOn ℝ ∞ (fun ξ : E => ‖ξ‖) {ξ : E | ξ ≠ 0} :=
    contDiffOn_id.norm ℝ (fun _ h => h)
  exact (smooth_norm.inv (fun _ h => norm_ne_zero_iff.mpr h)).smul contDiffOn_id

/-- The phase of one box mode evaluated on the original signed direction. -/
def endpointModePhase (P : ℝ) (a : FourierMode) (ξ : E) : ℝ :=
  spatialModePhase P a (endpointDirection ξ)

def endpointModeSymbol (P : ℝ) (a : FourierMode) (ξ : E) : ℂ :=
  Complex.exp ((endpointModePhase P a ξ : ℂ) * Complex.I)

theorem endpointModeSymbol_pos_smul (P : ℝ) (a : FourierMode) (t : ℝ) (ht : 0 < t) (ξ : E) :
    endpointModeSymbol P a (t • ξ) = endpointModeSymbol P a ξ := by
  simp only [endpointModeSymbol, endpointModePhase, endpointDirection_pos_smul t ht ξ]

theorem endpointModeSymbol_norm (P : ℝ) (a : FourierMode) (ξ : E) : ‖endpointModeSymbol P a ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private def directionPhase (P : ℝ) (z : E × E) : ℝ :=
  tau * inner ℝ (endpointDirection z.2) ((2 * P)⁻¹ • z.1)

private theorem directionPhase_joint_contDiffOn (P : ℝ) :
    ContDiffOn ℝ ∞ (directionPhase P) {z : E × E | z.2 ≠ 0} := by
  have direction : ContDiffOn ℝ ∞ (fun z : E × E => endpointDirection z.2) {z | z.2 ≠ 0} :=
    endpointDirection_contDiffOn.comp contDiff_snd.contDiffOn (fun _ h => h)
  have mode : ContDiffOn ℝ ∞ (fun z : E × E => (2 * P)⁻¹ • z.1) {z | z.2 ≠ 0} :=
    (contDiff_fst.const_smul _).contDiffOn
  exact (direction.inner ℝ mode).const_smul tau

private theorem directionPhase_contDiffOn (P : ℝ) (k : E) :
    ContDiffOn ℝ ∞ (fun ξ => directionPhase P (k, ξ)) {ξ : E | ξ ≠ 0} :=
  (directionPhase_joint_contDiffOn P).comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
    (fun _ h => h)

theorem endpointModePhase_contDiffOn (P : ℝ) (a : FourierMode) :
    ContDiffOn ℝ ∞ (endpointModePhase P a) {ξ : E | ξ ≠ 0} :=
  directionPhase_contDiffOn P (spatialLatticeVector a)

theorem endpointModePhase_pos_smul (P : ℝ) (a : FourierMode) (t : ℝ) (ht : 0 < t) (ξ : E) :
    endpointModePhase P a (t • ξ) = endpointModePhase P a ξ := by
  rw [endpointModePhase, endpointDirection_pos_smul t ht ξ]
  rfl

private theorem exists_phase_sphere_jets (P : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : FourierMode) (j : ℕ), j ≤ 6 → ∀ ξ ∈ sphere (0 : E) 1,
      ‖iteratedFDeriv ℝ j (endpointModePhase P a) ξ‖ ≤ C * spatialLatticeWeight a := by
  let U : Set (E × E) := {z | z.2 ≠ 0}
  let K := closedBall (0 : E) 1 ×ˢ sphere (0 : E) 1
  have open_U : IsOpen U := isOpen_ne_fun continuous_snd continuous_const
  have compact_K : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have contained : K ⊆ U := fun _ h => ne_of_mem_sphere h.2 (by norm_num)
  choose D positive_D bound using fun j : Fin 7 =>
    exists_uniform_right_slice_iteratedFDeriv open_U (directionPhase_joint_contDiffOn P) compact_K contained j.val
  let C := 1 + ∑ j : Fin 7, D j
  have nonnegative_sum : (0 : ℝ) ≤ ∑ j : Fin 7, D j := Finset.sum_nonneg fun j _ => (positive_D j).le
  refine ⟨C, le_add_of_nonneg_right nonnegative_sum, ?_⟩
  intro a j hj ξ hξ
  let i : Fin 7 := ⟨j, Nat.lt_succ_of_le hj⟩
  have bound_i : D i ≤ C := (Finset.single_le_sum (fun l _ => (positive_D l).le) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)
  let w := spatialLatticeWeight a
  let k := spatialLatticeVector a
  let u := w⁻¹ • k
  have w_pos : 0 < w := by dsimp only [w, spatialLatticeWeight]; positivity
  have u_mem : u ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, show u = w⁻¹ • k from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr w_pos.le), inv_mul_eq_div, div_le_one w_pos]
    exact le_add_of_nonneg_left zero_le_one
  have recover : w • u = k := by
    change w • (w⁻¹ • k) = k
    rw [smul_smul, mul_inv_cancel₀ w_pos.ne', one_smul]
  have phase : endpointModePhase P a = fun x => w • directionPhase P (u, x) := by
    funext x
    change tau * inner ℝ (endpointDirection x) ((2 * P)⁻¹ • k) =
      w * (tau * inner ℝ (endpointDirection x) ((2 * P)⁻¹ • u))
    calc
      _ = tau * inner ℝ (endpointDirection x) ((2 * P)⁻¹ • (w • u)) := by rw [recover]
      _ = _ := by rw [smul_comm ((2 * P)⁻¹) w u, real_inner_smul_right]; ring
  have ξ_ne : ξ ≠ 0 := ne_of_mem_sphere hξ (by norm_num)
  have open_punctured : IsOpen {ξ : E | ξ ≠ 0} := isOpen_ne
  have smooth_slice : ContDiffAt ℝ j (fun x => directionPhase P (u, x)) ξ :=
    ((directionPhase_contDiffOn P u).contDiffAt (open_punctured.mem_nhds ξ_ne)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  rw [phase, iteratedFDeriv_const_smul_apply' smooth_slice, norm_smul, Real.norm_of_nonneg w_pos.le]
  exact (mul_le_mul_of_nonneg_left ((bound i (u, ξ) ⟨u_mem, hξ⟩).trans bound_i) w_pos.le).trans_eq (mul_comm _ _)

/-- Both real trigonometric symbols satisfy the same lattice weight bound
for all frequency derivatives through order six on the unit sphere. -/
theorem exists_endpoint_trig_sphere_jets (P : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : FourierMode) (j : ℕ), j ≤ 6 → ∀ ξ ∈ sphere (0 : E) 1,
      ‖iteratedFDeriv ℝ j (Real.cos ∘ endpointModePhase P a) ξ‖ ≤ C * spatialLatticeWeight a ^ 6 ∧
      ‖iteratedFDeriv ℝ j (Real.sin ∘ endpointModePhase P a) ξ‖ ≤ C * spatialLatticeWeight a ^ 6 := by
  obtain ⟨D, hD, phase_bound⟩ := exists_phase_sphere_jets P
  have D_nonneg : 0 ≤ D := zero_le_one.trans hD
  refine ⟨((Nat.factorial 6 : ℕ) : ℝ) * D ^ 6, by positivity, ?_⟩
  intro a j hj ξ hξ
  let U : Set E := {ξ | ξ ≠ 0}
  let w := spatialLatticeWeight a
  let phase := endpointModePhase P a
  have open_U : IsOpen U := isOpen_ne
  have ξ_in_U : ξ ∈ U := ne_of_mem_sphere hξ (by norm_num)
  have w_ge_one : 1 ≤ w := le_add_of_nonneg_right (norm_nonneg _)
  have base : 1 ≤ D * w := one_le_mul_of_one_le_of_one_le hD w_ge_one
  have derivatives_phase (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i phase U ξ‖ ≤ (D * w) ^ i := by
    rw [iteratedFDerivWithin_of_isOpen i open_U ξ_in_U]
    exact (phase_bound a i (hij.trans hj) ξ hξ).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ base hi)
  have composition_bound (F : ℝ → ℝ) (smooth_F : ContDiff ℝ ∞ F)
      (bounded_F : ∀ i x, ‖iteratedFDeriv ℝ i F x‖ ≤ 1) :
      ‖iteratedFDeriv ℝ j (F ∘ phase) ξ‖ ≤ ((Nat.factorial 6 : ℕ) : ℝ) * D ^ 6 * w ^ 6 := by
    rw [← iteratedFDerivWithin_of_isOpen j open_U ξ_in_U]
    have chain := norm_iteratedFDerivWithin_comp_le smooth_F.contDiffOn
      (endpointModePhase_contDiffOn P a) (WithTop.coe_le_coe.mpr le_top)
      uniqueDiffOn_univ open_U.uniqueDiffOn (mapsTo_univ _ _) ξ_in_U
      (fun i _ => by simpa only [iteratedFDerivWithin_univ] using bounded_F i (phase ξ)) derivatives_phase
    calc
      _ ≤ ((Nat.factorial j : ℕ) : ℝ) * 1 * (D * w) ^ j := chain
      _ ≤ ((Nat.factorial 6 : ℕ) : ℝ) * 1 * (D * w) ^ 6 := by
        have factorial_bound : ((Nat.factorial j : ℕ) : ℝ) ≤ ((Nat.factorial 6 : ℕ) : ℝ) := by
          exact_mod_cast Nat.factorial_le hj
        exact mul_le_mul (mul_le_mul_of_nonneg_right factorial_bound zero_le_one)
          (pow_le_pow_right₀ base hj) (by positivity) (by positivity)
      _ = _ := by rw [mul_pow, mul_one, ← mul_assoc]
  exact ⟨composition_bound Real.cos Real.contDiff_cos (fun i x => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact Real.abs_iteratedDeriv_cos_le_one i x),
    composition_bound Real.sin Real.contDiff_sin (fun i x => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact Real.abs_iteratedDeriv_sin_le_one i x)⟩

end AnalysisFormalization.A05
