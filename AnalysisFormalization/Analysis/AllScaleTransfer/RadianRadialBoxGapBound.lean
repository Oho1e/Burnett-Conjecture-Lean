module

public import AnalysisFormalization.Analysis.AllScaleTransfer.RadianBoxRadialSum
public import AnalysisFormalization.Analysis.AllScaleTransfer.EightDimensionalModeSummation

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

namespace AnalysisFormalization.A05

open MeasureTheory Metric
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A03 (spatialLatticeVector spatialLatticeWeight)
open AnalysisFormalization.A05.BoxFourier
open AnalysisFormalization.Analysis.CapFourier (radianTrilinearForm)
open scoped ContDiff ENNReal

private theorem joinedInputs_mem_normalized_box (ζ υ : E) (hζ : ‖ζ‖ < 2) (hυ : ‖υ‖ < 2) :
    joinedInputs ζ υ ∈ closedBall (0 : BoxSpace) 4 := by
  have norm_sq : ‖joinedInputs ζ υ‖^2 = ‖ζ‖^2 + ‖υ‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq ζ, EuclideanSpace.norm_sq_eq υ,
      Fintype.sum_sum_type]
    rfl
  rw [mem_closedBall_zero_iff]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [norm_sq]
  have hζ_sq := pow_le_pow_left₀ (norm_nonneg ζ) hζ.le 2
  have hυ_sq := pow_le_pow_left₀ (norm_nonneg υ) hυ.le 2
  norm_num at hζ_sq hυ_sq ⊢
  linarith only [hζ_sq, hυ_sq]

private theorem scaled_mode_loss (L : ℝ) (k : FourierMode) :
    1 + ‖L • spatialLatticeVector k‖ ≤ max 1 ‖L‖ * spatialLatticeWeight k ^ 6 := by
  let W := spatialLatticeWeight k
  have one_le_W : 1 ≤ W := le_add_of_nonneg_right (norm_nonneg _)
  have W_le : W ≤ W ^ 6 := by
    simpa only [pow_one] using pow_le_pow_right₀ one_le_W (by decide : (1 : ℕ) ≤ 6)
  calc
    _ ≤ max 1 ‖L‖ * W := by
      change 1 + ‖L • spatialLatticeVector k‖ ≤ max 1 ‖L‖ * (1 + ‖spatialLatticeVector k‖)
      rw [norm_smul, mul_add, mul_one]
      exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left W_le (zero_le_one.trans (le_max_left _ _))

private theorem triLpMass_finite (f g h : SchwartzMap E ℂ) : triLpMass f g h 3 3 3 < ⊤ := by
  have finite (i : SchwartzMap E ℂ) :
      eLpNorm (i : E → ℂ) (ENNReal.ofReal 3) (volume : Measure E) < ⊤ :=
    (i.memLp (ENNReal.ofReal 3) (volume : Measure E)).eLpNorm_lt_top
  unfold triLpMass
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (finite f) (finite g)) (finite h)

/-- The true trilinear integrals of the radial box sums have the gap decay
of their Fourier coefficients, giving the geometric tail bound. -/
theorem exists_radianRadialBoxGap_bound (P : ℝ) (hP : 4 < P)
    (a b d : SchwartzMap E ℂ) (ha : HasCompactSupport (a : E → ℂ))
    (hb : HasCompactSupport (b : E → ℂ)) (ca : ∀ ξ, a ξ ≠ 0 → 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 2)
    (cb : ∀ ξ, b ξ ≠ 0 → 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (G : ℕ → BoxSpace → ℂ) (A : ℝ), 0 ≤ A →
      (∀ s, ContDiffOn ℝ 99 (G s) (ball (0 : BoxSpace) P)) →
      (∀ s n, n ≤ 40 → ∀ z ∈ ball (0 : BoxSpace) P,
        ‖iteratedFDeriv ℝ n (G s) z‖ ≤ A * radialGapDecay s) →
      ∀ (t u : ℕ → ℝ), (∀ s, 0 < t s) → (∀ s, 0 < u s) →
      ∀ (v : ℕ → ℤ → ℝ), (∀ s j, 0 < v s j) → ∀ (f g h : SchwartzMap E ℂ),
      let T (s : ℕ) := radianTrilinearForm
        (fun p => ∑' j : ℤ, radianBoxBlock a b d ((2 : ℝ)^(-j) * t s)
            ((2 : ℝ)^(-j) * u s) (v s j) (G s) p) f g h
      let M := (triLpMass f g h 3 3 3).toReal
      (∀ s, ‖T s‖ ≤ C * A * radialGapDecay s * M) ∧
      ∀ cutoff : ℕ,
        Summable (fun s : {s : ℕ // cutoff ≤ s} => ‖T s.val‖) ∧
        ‖∑' s : {s : ℕ // cutoff ≤ s}, T s.val‖ ≤ C * A * (radialGapDecay cutoff * 2) * M := by
  let α := 1 / (2 * P)
  let L := max 1 ‖α‖
  have L_nonneg : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  obtain ⟨χ, Cbox, _, _, _, Cbox_nonneg, expand⟩ :=
    exists_normalized_gap_box_series 4 P (by norm_num) hP
  obtain ⟨Crad, Crad_finite, radialBound⟩ := integer_radial_mode_full_trilinear_bound a b d ha hb ca cb
  have sumConstant_nonneg : 0 ≤ modePairSummationConstant := by
    unfold modePairSummationConstant
    exact tsum_nonneg (fun k => by unfold modePairMajorant; positivity)
  let C := Crad.toReal * (L * L) * (Cbox * modePairSummationConstant)
  have C_nonneg : 0 ≤ C := by unfold C; positivity
  refine ⟨C, C_nonneg, ?_⟩
  intro G A A_nonneg smoothG jetG t u ht hu v hv f g h T M
  have mass_finite := triLpMass_finite f g h
  let D := Crad.toReal * (L * L) * M
  have D_nonneg : 0 ≤ D := by unfold D; positivity
  have eachGap (s : ℕ) : ‖T s‖ ≤ C * A * radialGapDecay s * M := by
    let c (k : FourierModePair) := boxCubeFourierCoefficient P (modeIndex k) (fun z => χ z • G s z)
    obtain ⟨coeffDecay, series⟩ := expand G A A_nonneg smoothG jetG s
    have decay (k : FourierModePair) : ‖c k‖ ≤ (Cbox * A) * radialGapDecay s * modePairDecay k :=
      coeffDecay k
    obtain ⟨weightsSummable, totalWeight, _⟩ :=
      weighted_fourier_modes_at_gap c (Cbox * A) (mul_nonneg Cbox_nonneg A_nonneg) s decay
    have coeffSummable : Summable fun k => ‖c k‖ :=
      Summable.of_nonneg_of_le (fun k => norm_nonneg _)
        (fun k => le_mul_of_one_le_right (norm_nonneg (c k)) (one_le_modePairLoss k)) weightsSummable
    let q (k : FourierModePair) := α • spatialLatticeVector k.1
    let r (k : FourierModePair) := α • spatialLatticeVector k.2
    let R (k : FourierModePair) (j : ℤ) := radianSeparatedWindowSymbol a b d
      ((2 : ℝ)^(-j) * t s) ((2 : ℝ)^(-j) * u s) (v s j) (q k) (r k)
    let Z (k : FourierModePair) := c k * radianTrilinearForm (fun p => ∑' j, R k j p) f g h
    have hZ : HasSum Z (T s) :=
      hasSum_radianTrilinearForm_radial_box_modes P (lt_trans (by norm_num) hP) a b d f g h
        (t s) (u s) (ht s) (v s) ca (G s) c coeffSummable
        (fun ζ υ hζ hυ => (series _ (joinedInputs_mem_normalized_box ζ υ (ca _ hζ).2 (cb _ hυ).2)).2)
    have modeBound (k : FourierModePair) : ‖Z k‖ ≤ D * weightedModeCoefficient c k := by
      have finite :
          Crad * ENNReal.ofReal (1 + ‖q k‖) * ENNReal.ofReal (1 + ‖r k‖) * triLpMass f g h 3 3 3 < ⊤ :=
        ENNReal.mul_lt_top
          (ENNReal.mul_lt_top (ENNReal.mul_lt_top Crad_finite ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
          mass_finite
      have normBound :
          ‖radianTrilinearForm (fun p => ∑' j, R k j p) f g h‖ ≤
            Crad.toReal * (1 + ‖q k‖) * (1 + ‖r k‖) * M := by
        have hnorm := ENNReal.toReal_mono finite.ne
          (radialBound (t s) (u s) (ht s) (hu s) (q k) (r k) (v s) (hv s) f g h)
        simpa only [R, M, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 + ‖q k‖),
          ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 + ‖r k‖), toReal_eNorm] using hnorm
      have modeLoss : (1 + ‖q k‖) * (1 + ‖r k‖) ≤ (L * L) * modePairLoss k := by
        have hLeft : 0 ≤ L * spatialLatticeWeight k.1 ^ 6 := by unfold spatialLatticeWeight; positivity
        calc
          _ ≤ (L * spatialLatticeWeight k.1 ^ 6) * (L * spatialLatticeWeight k.2 ^ 6) :=
            mul_le_mul (scaled_mode_loss α k.1) (scaled_mode_loss α k.2) (by positivity) hLeft
          _ = _ := by unfold modePairLoss; ring
      have finalMode : ‖radianTrilinearForm (fun p => ∑' j, R k j p) f g h‖ ≤ D * modePairLoss k := by
        calc
          _ ≤ _ := normBound
          _ = Crad.toReal * ((1 + ‖q k‖) * (1 + ‖r k‖)) * M := by ring
          _ ≤ Crad.toReal * ((L * L) * modePairLoss k) * M :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left modeLoss ENNReal.toReal_nonneg)
              ENNReal.toReal_nonneg
          _ = _ := by unfold D; ring
      change ‖c k * _‖ ≤ _
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left finalMode (norm_nonneg _)).trans_eq
        (by unfold weightedModeCoefficient; ring)
    have summableMajorant := weightsSummable.mul_left D
    have normsSummable := Summable.of_nonneg_of_le (fun k => norm_nonneg (Z k)) modeBound summableMajorant
    calc
      _ = ‖∑' k, Z k‖ := congrArg norm hZ.tsum_eq.symm
      _ ≤ ∑' k, ‖Z k‖ := norm_tsum_le_tsum_norm normsSummable
      _ ≤ ∑' k, D * weightedModeCoefficient c k := normsSummable.tsum_le_tsum modeBound summableMajorant
      _ = D * ∑' k, weightedModeCoefficient c k := weightsSummable.tsum_mul_left D
      _ ≤ D * (Cbox * A * radialGapDecay s * modePairSummationConstant) :=
        mul_le_mul_of_nonneg_left totalWeight D_nonneg
      _ = _ := by unfold D C; ring
  refine ⟨eachGap, fun cutoff => ?_⟩
  let S := {s : ℕ // cutoff ≤ s}
  let B := C * A * M
  have geometric := (hasSum_radialGapDecay cutoff).mul_left B
  have term (s : S) : ‖T s.val‖ ≤ B * radialGapDecay s.val :=
    (eachGap s.val).trans_eq (by dsimp only [B]; ring)
  have hNorms : Summable (fun s : S => ‖T s.val‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) term geometric.summable
  refine ⟨hNorms, ?_⟩
  calc
    _ ≤ ∑' s : S, ‖T s.val‖ := norm_tsum_le_tsum_norm hNorms
    _ ≤ ∑' s : S, B * radialGapDecay s.val := hNorms.tsum_le_tsum term geometric.summable
    _ = B * (radialGapDecay cutoff * 2) := geometric.tsum_eq
    _ = _ := by dsimp only [B]; ring

end AnalysisFormalization.A05
