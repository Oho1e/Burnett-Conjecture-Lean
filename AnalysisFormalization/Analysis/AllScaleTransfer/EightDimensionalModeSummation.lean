module

public import AnalysisFormalization.Analysis.SpatialFreezing.SpatialLatticeSummability
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! # Absolute summation of paired Fourier modes over radial gaps -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A05

open AnalysisFormalization.A03

abbrev FourierMode := Fin 4 → ℤ
abbrev FourierModePair := FourierMode × FourierMode

def modePairLatticeVector (ab : FourierModePair) : EuclideanSpace ℝ (Fin 4 ⊕ Fin 4) :=
  WithLp.toLp 2 (Sum.elim (fun i => (ab.1 i : ℝ)) (fun i => (ab.2 i : ℝ)))

theorem modePairLatticeVector_norm_sq (ab : FourierModePair) :
    ‖modePairLatticeVector ab‖ ^ 2 = ‖spatialLatticeVector ab.1‖ ^ 2 + ‖spatialLatticeVector ab.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq (spatialLatticeVector ab.1),
    EuclideanSpace.norm_sq_eq (spatialLatticeVector ab.2), Fintype.sum_sum_type]
  rfl

def modePairDecay (ab : FourierModePair) : ℝ :=
  1 / (1 + ‖spatialLatticeVector ab.1‖ + ‖spatialLatticeVector ab.2‖) ^ 40

def modePairLoss (ab : FourierModePair) : ℝ := spatialLatticeWeight ab.1 ^ 6 * spatialLatticeWeight ab.2 ^ 6

def modePairMajorant (ab : FourierModePair) : ℝ := 1 / (1 + ‖modePairLatticeVector ab‖) ^ 28

private theorem majorant_nonnegative (ab : FourierModePair) : 0 ≤ modePairMajorant ab := by
  unfold modePairMajorant
  positivity

private theorem loss_nonnegative (ab : FourierModePair) : 0 ≤ modePairLoss ab := by
  unfold modePairLoss spatialLatticeWeight
  positivity

theorem modePairDecay_mul_loss_le (ab : FourierModePair) : modePairDecay ab * modePairLoss ab ≤ modePairMajorant ab := by
  let x := ‖spatialLatticeVector ab.1‖
  let y := ‖spatialLatticeVector ab.2‖
  let t := 1 + x + y
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have ht : 0 < t := by dsimp only [t]; positivity
  have loss : (1 + x) ^ 6 * (1 + y) ^ 6 ≤ t ^ 12 := by
    have left : 1 + x ≤ t := le_add_of_nonneg_right hy
    have right : 1 + y ≤ t := by dsimp only [t]; linarith only [hx]
    rw [show (12 : ℕ) = 6 + 6 by decide, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) left _) (pow_le_pow_left₀ (by positivity) right _)
      (by positivity) (by positivity)
  have norm_bound : ‖modePairLatticeVector ab‖ ≤ x + y := by
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg hx hy)).mp
    rw [modePairLatticeVector_norm_sq]
    change x ^ 2 + y ^ 2 ≤ (x + y) ^ 2
    nlinarith only [mul_nonneg hx hy]
  have weight_bound : 1 + ‖modePairLatticeVector ab‖ ≤ t := by dsimp only [t]; linarith only [norm_bound]
  change 1 / t ^ 40 * ((1 + x) ^ 6 * (1 + y) ^ 6) ≤ modePairMajorant ab
  calc
    _ ≤ t ^ 12 / t ^ 40 := by
      rw [div_eq_mul_inv, one_mul, div_eq_mul_inv, mul_comm (t ^ 40)⁻¹]
      exact mul_le_mul_of_nonneg_right loss (by positivity)
    _ = 1 / t ^ 28 := by
      rw [show (40 : ℕ) = 12 + 28 by decide, pow_add, div_mul_eq_div_div, div_self (pow_ne_zero _ ht.ne')]
    _ ≤ modePairMajorant ab := by
      unfold modePairMajorant
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) weight_bound _)

theorem summable_modePairMajorant : Summable modePairMajorant := by
  let decay (a : FourierMode) : ℝ := 1 / spatialLatticeWeight a ^ 14
  have summable_decay : Summable decay := by
    simpa only [decay, pow_zero] using summable_spatial_lattice_weighted_decay 14 0 (by decide) (by decide)
  have nonnegative (a : FourierMode) : 0 ≤ decay a := by unfold decay spatialLatticeWeight; positivity
  refine Summable.of_nonneg_of_le majorant_nonnegative ?_ (summable_decay.mul_of_nonneg summable_decay nonnegative nonnegative)
  intro ab
  have left : ‖spatialLatticeVector ab.1‖ ≤ ‖modePairLatticeVector ab‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [modePairLatticeVector_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have right : ‖spatialLatticeVector ab.2‖ ≤ ‖modePairLatticeVector ab‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [modePairLatticeVector_norm_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  let t := 1 + ‖modePairLatticeVector ab‖
  change 1 / t ^ 28 ≤ (1 / spatialLatticeWeight ab.1 ^ 14) * (1 / spatialLatticeWeight ab.2 ^ 14)
  rw [← mul_div_mul_comm, one_mul, show (28 : ℕ) = 14 + 14 by decide, pow_add]
  apply one_div_le_one_div_of_le (by unfold spatialLatticeWeight; positivity)
  have left_weight : spatialLatticeWeight ab.1 ≤ t := by dsimp only [t, spatialLatticeWeight]; linarith only [left]
  have right_weight : spatialLatticeWeight ab.2 ≤ t := by dsimp only [t, spatialLatticeWeight]; linarith only [right]
  exact mul_le_mul (pow_le_pow_left₀ (by unfold spatialLatticeWeight; positivity) left_weight _)
    (pow_le_pow_left₀ (by unfold spatialLatticeWeight; positivity) right_weight _)
    (by unfold spatialLatticeWeight; positivity) (by dsimp only [t]; positivity)

def modePairSummationConstant : ℝ := ∑' ab, modePairMajorant ab

def radialGapDecay (s : ℕ) : ℝ := (1 / 2 : ℝ) ^ s

def weightedModeCoefficient (c : FourierModePair → ℂ) (ab : FourierModePair) : ℝ := ‖c ab‖ * modePairLoss ab

private theorem coefficient_nonnegative (c : FourierModePair → ℂ) (ab : FourierModePair) :
    0 ≤ weightedModeCoefficient c ab := mul_nonneg (norm_nonneg _) (loss_nonnegative _)

private theorem coefficient_bound {c : FourierModePair → ℂ} {A : ℝ} (hA : 0 ≤ A) {s : ℕ} {ab : FourierModePair}
    (h : ‖c ab‖ ≤ A * radialGapDecay s * modePairDecay ab) :
    weightedModeCoefficient c ab ≤ A * radialGapDecay s * modePairMajorant ab := calc
  _ ≤ (A * radialGapDecay s * modePairDecay ab) * modePairLoss ab := mul_le_mul_of_nonneg_right h (loss_nonnegative _)
  _ = (A * radialGapDecay s) * (modePairDecay ab * modePairLoss ab) := mul_assoc _ _ _
  _ ≤ _ := mul_le_mul_of_nonneg_left (modePairDecay_mul_loss_le _) (by unfold radialGapDecay; positivity)

private theorem summation_bound {ι : Type*} {f g : ι → ℝ} (nonnegative : ∀ i, 0 ≤ f i)
    (le_majorant : ∀ i, f i ≤ g i) (majorant : Summable g) :
    Summable f ∧ (∑' i, f i) ≤ (∑' i, g i) ∧ ∀ s : Finset ι, ∑ i ∈ s, f i ≤ ∑' i, g i := by
  have hsum := Summable.of_nonneg_of_le nonnegative le_majorant majorant
  have total := hsum.tsum_le_tsum le_majorant majorant
  exact ⟨hsum, total, fun s => (hsum.sum_le_tsum s (fun i _ => nonnegative i)).trans total⟩

theorem weighted_fourier_modes_at_gap (c : FourierModePair → ℂ) (A : ℝ) (hA : 0 ≤ A)
    (s : ℕ) (hc : ∀ ab, ‖c ab‖ ≤ A * radialGapDecay s * modePairDecay ab) :
    Summable (weightedModeCoefficient c) ∧
      (∑' ab, weightedModeCoefficient c ab) ≤ A * radialGapDecay s * modePairSummationConstant ∧
      ∀ modes : Finset FourierModePair, ∑ ab ∈ modes, weightedModeCoefficient c ab ≤ A * radialGapDecay s * modePairSummationConstant := by
  have majorant := summable_modePairMajorant.mul_left (A * radialGapDecay s)
  simpa only [modePairSummationConstant, summable_modePairMajorant.tsum_mul_left] using
    summation_bound (coefficient_nonnegative c) (fun ab => coefficient_bound hA (hc ab)) majorant

private def radialGapEquiv (cutoff : ℕ) : ℕ ≃ {s : ℕ // cutoff ≤ s} where
  toFun n := ⟨cutoff + n, Nat.le_add_right cutoff n⟩
  invFun s := s.1 - cutoff
  left_inv n := by simp
  right_inv s := Subtype.ext (Nat.add_sub_of_le s.2)

theorem hasSum_radialGapDecay (cutoff : ℕ) :
    HasSum (fun s : {s : ℕ // cutoff ≤ s} => radialGapDecay s.1) (radialGapDecay cutoff * 2) := by
  apply (radialGapEquiv cutoff).hasSum_iff.mp
  change HasSum (fun n : ℕ => radialGapDecay (cutoff + n)) (radialGapDecay cutoff * 2)
  simpa only [radialGapDecay, pow_add] using hasSum_geometric_two.mul_left (radialGapDecay cutoff)

theorem radial_gap_sum_bound (cutoff : ℕ) (v : {s : ℕ // cutoff ≤ s} → ℝ)
    (hv : ∀ s, 0 ≤ v s) (B : ℝ) (hle : ∀ s, v s ≤ B * radialGapDecay s.1) :
    Summable v ∧ (∑' s, v s) ≤ B * (radialGapDecay cutoff * 2) ∧
      ∀ gaps : Finset {s : ℕ // cutoff ≤ s}, ∑ s ∈ gaps, v s ≤ B * (radialGapDecay cutoff * 2) := by
  have majorant := (hasSum_radialGapDecay cutoff).mul_left B
  simpa only [majorant.tsum_eq] using summation_bound hv hle majorant.summable

theorem weighted_fourier_modes_over_radial_gaps (cutoff : ℕ) (c : ℕ → FourierModePair → ℂ)
    (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ s, cutoff ≤ s → ∀ ab, ‖c s ab‖ ≤ A * radialGapDecay s * modePairDecay ab) :
    let term := fun p : {s : ℕ // cutoff ≤ s} × FourierModePair => weightedModeCoefficient (c p.1.1) p.2
    Summable term ∧ (∑' p, term p) ≤ A * (radialGapDecay cutoff * 2) * modePairSummationConstant ∧
      ∀ truncation : Finset ({s : ℕ // cutoff ≤ s} × FourierModePair),
        ∑ p ∈ truncation, term p ≤ A * (radialGapDecay cutoff * 2) * modePairSummationConstant := by
  let gaps := {s : ℕ // cutoff ≤ s}
  let term (p : gaps × FourierModePair) := weightedModeCoefficient (c p.1.1) p.2
  let bound (p : gaps × FourierModePair) := (A * radialGapDecay p.1.1) * modePairMajorant p.2
  have sum_gaps := (hasSum_radialGapDecay cutoff).mul_left A
  have sum_bound : Summable bound := sum_gaps.summable.mul_of_nonneg summable_modePairMajorant
    (by intro s; unfold radialGapDecay; positivity) majorant_nonnegative
  have dominated (p : gaps × FourierModePair) : term p ≤ bound p := coefficient_bound hA (hc p.1.1 p.1.2 p.2)
  have bounds := summation_bound (fun p : gaps × FourierModePair => coefficient_nonnegative (c p.1.1) p.2) dominated sum_bound
  have total : (∑' p, bound p) = A * (radialGapDecay cutoff * 2) * modePairSummationConstant := by
    rw [sum_bound.tsum_prod' (fun s => summable_modePairMajorant.mul_left (A * radialGapDecay s.1))]
    simp_rw [bound, summable_modePairMajorant.tsum_mul_left]
    exact (sum_gaps.mul_right modePairSummationConstant).tsum_eq
  simpa only [total] using bounds

theorem radialGapDecay_tail_le_two (cutoff : ℕ) : radialGapDecay cutoff * 2 ≤ 2 := by
  unfold radialGapDecay
  have bound : (1 / 2 : ℝ) ^ cutoff ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith only [bound]

end AnalysisFormalization.A05
