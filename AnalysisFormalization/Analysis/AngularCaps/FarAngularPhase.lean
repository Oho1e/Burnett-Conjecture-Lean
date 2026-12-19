module

public import AnalysisFormalization.Analysis.AngularCaps.WedgeTriad
public import AnalysisFormalization.Analysis.AngularCaps.UniformLorentzAngle

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

/-- Increment of the quadratic frequency symbol along the first input. -/
def signedQuadraticPhase (m : Form) (p ξ : Vec) : ℝ :=
  quadratic m (ξ + p) - quadratic m ξ

theorem signedQuadraticPhase_eq {m : Form} (hm : Symmetric m) (p ξ : Vec) :
    signedQuadraticPhase m p ξ = 2 * pairing m p ξ + quadratic m p := by
  rw [signedQuadraticPhase, quadratic_add hm, pairing_symm hm ξ p]
  ring

/-- Frequencies whose quadratic error is bounded by the relative cone width. -/
def InRelativeCone (m : Form) (ε : ℝ) (p : Vec) : Prop :=
  |quadratic m p| ≤ ε * ‖p‖^2

private theorem abs_signedPhase_ge_pairing_sub {m : Form} (hm : Symmetric m) (p q : Vec) :
    2 * |pairing m p q| ≤ |signedQuadraticPhase m p q| + |quadratic m p| := by
  have split : signedQuadraticPhase m p q - quadratic m p = 2 * pairing m p q := by
    rw [signedQuadraticPhase_eq hm, add_sub_cancel_right]
  calc
    _ = |signedQuadraticPhase m p q - quadratic m p| := by
      rw [split, abs_mul (2 : ℝ), abs_of_nonneg (show (0 : ℝ) ≤ 2 from zero_le_two)]
    _ ≤ _ := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (signedQuadraticPhase m p q) (-quadratic m p)

/-- A cone width proportional to `κ δ²` makes both the absolute mixed
form and the signed phase uniformly large on the low–far support. -/
theorem exists_uniform_lowFar_signedQuadraticPhase_gap {K : Set Form} (hK : IsCompact K)
    (hFrame : ∀ m ∈ K, Nonempty (AnalysisFormalization.RicciSymbol.TensorFrame.LorentzFrame m))
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ c₀ b : ℝ, 0 < c₀ ∧ 0 < b ∧
      ∀ m ∈ K, ∀ κ : ℝ, 0 < κ → κ < 1/16 →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∀ ϑ : ℝ → ℝ, (∀ t : ℝ, 1 ≤ t → ϑ t = 0) →
      (∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → ϑ t = 1) →
      ∀ p q r : Vec, p ≠ 0 → q ≠ 0 → r ≠ 0 →
        InRelativeCone m (C*(c*κ*δ^2)) p →
        InRelativeCone m (C*(c*κ*δ^2)) q →
        InRelativeCone m (C*(c*κ*δ^2)) r →
        InLowFarTriadSupport ϑ κ δ p q r →
        b*δ^2*(‖p‖*‖q‖) ≤ |pairing m p q| ∧
        b*δ^2*(‖p‖*‖q‖) ≤ |signedQuadraticPhase m p q| := by
  obtain ⟨A, A_pos, angleEstimate⟩ := exists_uniform_projectiveWedgeSq_le_nearNullPairing hK hFrame
  let c₀ : ℝ := 1 / (64 * A * (1 + C))
  let b : ℝ := 1 / (32 * A)
  have oneC_pos : 0 < 1 + C := by linarith only [hC]
  have c₀_pos : 0 < c₀ := one_div_pos.mpr (by positivity)
  have b_pos : 0 < b := one_div_pos.mpr (by positivity)
  refine ⟨c₀, b, c₀_pos, b_pos, ?_⟩
  intro m hm κ hκ κ_small δ hδ _ c hc c_le ϑ hCut hFlat p q r hp hq hr hp_cone hq_cone _ hActive
  let ε := C * (c * κ * δ^2)
  have ε_nonneg : 0 ≤ ε := by unfold ε; positivity
  have p_error : |quadratic m p| ≤ ε * ‖p‖^2 := hp_cone
  have q_error : |quadratic m q| ≤ ε * ‖q‖^2 := hq_cone
  obtain ⟨lowBound, separated, _⟩ :=
    lowFarTriadSupport_separated hCut hFlat hκ κ_small hδ hp hq hr hActive
  have width_le : C * c * κ ≤ 1 / (64 * A) := by
    have κ_le : κ ≤ 1 := by linarith only [κ_small]
    calc
      _ ≤ (C * c) * 1 := mul_le_mul_of_nonneg_left κ_le (mul_nonneg hC hc.le)
      _ ≤ (1 + C) * c := by linarith only [hc]
      _ ≤ (1 + C) * c₀ := mul_le_mul_of_nonneg_left c_le oneC_pos.le
      _ = _ := by dsimp only [c₀]; field_simp [A_pos.ne', oneC_pos.ne']
  have scaledWidth : A * ε ≤ δ^2 / 64 := by
    calc
      A * ε = A * (C * c * κ * δ^2) := by dsimp only [ε]; ring
      _ ≤ A * ((1 / (64 * A)) * δ^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right width_le (sq_nonneg δ)) A_pos.le
      _ = _ := by field_simp [A_pos.ne']
  let M := ‖p‖ * ‖q‖
  have M_pos : 0 < M := mul_pos (norm_pos_iff.mpr hp) (norm_pos_iff.mpr hq)
  have scaledGap : A * (b * δ^2) = δ^2 / 32 := by dsimp only [b]; field_simp [A_pos.ne']
  have angleToPair : δ^2 / 16 ≤ A * (ε + |pairing m p q| / M) :=
    separated.trans (angleEstimate m hm p q hp hq ε p_error q_error)
  have pairingBound : b * δ^2 * M ≤ |pairing m p q| := by
    apply (le_div_iff₀ M_pos).mp
    apply (mul_le_mul_iff_of_pos_left A_pos).mp
    rw [scaledGap]
    linarith only [angleToPair, scaledWidth, sq_nonneg δ]
  have widthBound : ε ≤ b * δ^2 := by
    apply (mul_le_mul_iff_of_pos_left A_pos).mp
    rw [scaledGap]
    linarith only [scaledWidth, sq_nonneg δ]
  have low_le : ‖p‖ ≤ ‖q‖ :=
    lowBound.trans (mul_le_of_le_one_left (norm_nonneg q) (by linarith only [κ_small]))
  have p_sq : ‖p‖^2 ≤ M := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left low_le (norm_nonneg p)
  have errorBound : |quadratic m p| ≤ b * δ^2 * M :=
    p_error.trans ((mul_le_mul_of_nonneg_left p_sq ε_nonneg).trans
      (mul_le_mul_of_nonneg_right widthBound M_pos.le))
  have phaseBound := abs_signedPhase_ge_pairing_sub ((hFrame m hm).elim lorentzFrame_symm) p q
  exact ⟨pairingBound, by linarith only [phaseBound, errorBound, pairingBound]⟩

end AnalysisFormalization.Analysis.ProjectiveNullCaps
