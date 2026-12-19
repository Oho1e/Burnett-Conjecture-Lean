module

public import AnalysisFormalization.Analysis.AngularCaps.CapFrequencyCoordinates
public import AnalysisFormalization.Analysis.AngularCaps.UniformNullCapCharts
public import AnalysisFormalization.Analysis.AngularCaps.ActualBaseCapJets
public import AnalysisFormalization.Analysis.AngularCaps.SmoothCapFamily

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 12000000

noncomputable section

namespace AnalysisFormalization.Analysis.CapFourier

open Set Metric ProjectiveNullCaps
open scoped ContDiff BigOperators

private def coordinateNormProduct : ℝ :=
  ‖frequencyCoordinates.symm.toContinuousLinearMap‖ * ‖frequencyCoordinates.toContinuousLinearMap‖

private theorem sphereJet_of_weighted {b : NullFrequencyCoordinates → ℝ} {D : ℝ}
    {j : ℕ} (h : ∀ u : NullFrequencyCoordinates, u ≠ 0 →
      ‖u‖^j * ‖iteratedFDeriv ℝ j b u‖ ≤ D)
    {x : Space} (hx : x ∈ sphere (0 : Space) 1) :
    ‖iteratedFDeriv ℝ j (b ∘ frequencyCoordinates) x‖ ≤ D * coordinateNormProduct^j := by
  let J := frequencyCoordinates
  let U : Set NullFrequencyCoordinates := {u | u ≠ 0}
  have openU : IsOpen U := isOpen_ne
  have preimage_open : IsOpen (J ⁻¹' U) := openU.preimage J.continuous
  have unit : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have nonzero : x ≠ 0 := fun zero => by simp [zero] at unit
  have member : J x ∈ U := fun zero => nonzero (J.injective (zero.trans J.map_zero.symm))
  have chain := J.iteratedFDerivWithin_comp_right b openU.uniqueDiffOn member j
  rw [iteratedFDerivWithin_of_isOpen j preimage_open (x := x) member,
    iteratedFDerivWithin_of_isOpen j openU (x := J x) member] at chain
  have derivative_norm :
      ‖iteratedFDeriv ℝ j (b ∘ J) x‖ ≤
        ‖iteratedFDeriv ℝ j b (J x)‖ * ‖J.toContinuousLinearMap‖^j := by
    rw [chain]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ j b (J x)) (fun _ : Fin j => J.toContinuousLinearMap))
  have inverse_bound := J.symm.toContinuousLinearMap.le_opNorm (J x)
  change ‖J.symm (J x)‖ ≤ _ at inverse_bound
  rw [J.symm_apply_apply, unit] at inverse_bound
  have norm_factor := pow_le_pow_left₀ zero_le_one inverse_bound j
  rw [one_pow, mul_pow] at norm_factor
  have controlled : ‖iteratedFDeriv ℝ j b (J x)‖ ≤ ‖J.symm.toContinuousLinearMap‖^j * D := by
    calc
      _ = 1 * ‖iteratedFDeriv ℝ j b (J x)‖ := (one_mul _).symm
      _ ≤ (‖J.symm.toContinuousLinearMap‖^j * ‖J x‖^j) * ‖iteratedFDeriv ℝ j b (J x)‖ :=
        mul_le_mul_of_nonneg_right norm_factor (norm_nonneg _)
      _ = ‖J.symm.toContinuousLinearMap‖^j * (‖J x‖^j * ‖iteratedFDeriv ℝ j b (J x)‖) :=
        mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (h (J x) member) (by positivity)
  calc
    _ ≤ ‖iteratedFDeriv ℝ j b (J x)‖ * ‖J.toContinuousLinearMap‖^j := derivative_norm
    _ ≤ (‖J.symm.toContinuousLinearMap‖^j * D) * ‖J.toContinuousLinearMap‖^j :=
      mul_le_mul_of_nonneg_right controlled (by positivity)
    _ = _ := by
      unfold coordinateNormProduct
      change (‖J.symm.toContinuousLinearMap‖^j * D) * ‖J.toContinuousLinearMap‖^j =
        D * (‖J.symm.toContinuousLinearMap‖ * ‖J.toContinuousLinearMap‖)^j
      rw [mul_pow]
      ring

/-- A single chart per center controls the first six derivatives of both cap multipliers. -/
theorem exists_uniform_capMultiplier_sphere_jets {K : Set Form} (hK : IsCompact K)
    (hFrame : ∀ m ∈ K, Nonempty (AnalysisFormalization.RicciSymbol.TensorFrame.LorentzFrame m))
    (hND : ∀ m ∈ K, Nondegenerate m)
    {inner outer enlarged : ℝ} (hIn : 0 ≤ inner) (hIO : inner < outer) (hOE : outer < enlarged) :
    ∃ D c₀ δ₀ : ℝ, 0 < D ∧ 0 < c₀ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ κ : ℝ, 0 < κ → κ < 1/16 → ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∃ J₀ : ℝ, 0 ≤ J₀ ∧ ∀ m ∈ K, ∀ δ : ℝ, ∀ hδ : 0 < δ, δ ≤ δ₀ →
        ∃ S : SmoothThinConeCaps m δ (c*κ*δ^2) inner outer enlarged D,
          ∀ w ∈ S.centers, ∃ F : NullCapChart m w,
            ∀ j : ℕ, j ≤ 6 → ∀ x ∈ sphere (0 : Space) 1,
              ‖iteratedFDeriv ℝ j
                (capMultiplier S.centers m δ (c*κ*δ^2) inner outer w ∘ capFrequencyEquiv F hδ.ne') x‖ ≤ J₀ ∧
              ‖iteratedFDeriv ℝ j
                (enlargedCapMultiplier m δ (c*κ*δ^2) outer enlarged w ∘ capFrequencyEquiv F hδ.ne') x‖ ≤ J₀ := by
  have symmetric (m : Form) (hm : m ∈ K) : Symmetric m := (hFrame m hm).elim lorentzFrame_symm
  obtain ⟨B, B_pos, charts⟩ := exists_uniform_nullCapCharts hK hFrame hND
  obtain ⟨D, c₀, D_pos, c₀_pos, caps⟩ := exists_smooth_thinCone_capMultipliers hK symmetric hND hIn hIO hOE
  let δ₀ := min 1 (1 / (20 * B))
  have scale_pos : 0 < 20 * B := mul_pos (by norm_num) B_pos
  refine ⟨D, c₀, δ₀, D_pos, c₀_pos, lt_min zero_lt_one (one_div_pos.mpr scale_pos),
    min_le_left _ _, ?_⟩
  intro κ κ_pos κ_small c c_pos c_small
  have tube_pos := mul_pos c_pos κ_pos
  choose base base_pos base_bound using fun j : Fin 7 =>
    actual_capMultiplier_parabolic_jets B inner outer tube_pos hIn hIO j.val
  choose enlarged_bound enlarged_pos plus_bound using fun j : Fin 7 =>
    actual_enlargedCapMultiplier_parabolic_jets B outer enlarged tube_pos (hIn.trans hIO.le) hOE j.val
  have condition_nonneg : 0 ≤ coordinateNormProduct := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let budget (i : Fin 7) := max (base i) (enlarged_bound i) * coordinateNormProduct^i.val
  have budget_nonneg (i : Fin 7) : 0 ≤ budget i :=
    mul_nonneg ((base_pos i).le.trans (le_max_left _ _)) (pow_nonneg condition_nonneg _)
  refine ⟨∑ i : Fin 7, budget i, Finset.sum_nonneg (fun i _ => budget_nonneg i), ?_⟩
  intro m hm δ hδ δ_small
  have δ_le_one := δ_small.trans (min_le_left _ _)
  have scaled : δ * (20 * B) ≤ 1 :=
    (le_div_iff₀ scale_pos).mp (δ_small.trans (min_le_right _ _))
  have small_enlarged : 4 * B * (5 * δ) ≤ 1 := by linarith only [scaled]
  have small_base : 4 * B * (4 * δ) ≤ 1 := by
    linarith only [scaled, mul_nonneg B_pos.le hδ.le]
  obtain ⟨S⟩ := caps m hm κ κ_pos κ_small δ hδ δ_le_one c c_pos c_small
  refine ⟨S, fun w hw => ?_⟩
  have center := S.centers_null hw
  obtain ⟨F, chart_bound, inverse_bound⟩ := charts m hm w center
  refine ⟨F, fun j hj x hx => ?_⟩
  let i : Fin 7 := ⟨j, Nat.lt_succ_of_le hj⟩
  have term_bound : budget i ≤ ∑ v : Fin 7, budget v :=
    Finset.single_le_sum (fun v _ => budget_nonneg v) (Finset.mem_univ i)
  have base_jet := sphereJet_of_weighted (j := j) (x := x)
    (base_bound i m w F center.1 chart_bound inverse_bound δ hδ δ_le_one small_base
      S.centers S.centers_null S.centers_separated) hx
  have enlarged_jet := sphereJet_of_weighted (j := j) (x := x)
    (plus_bound i m w F center.1 chart_bound inverse_bound δ hδ δ_le_one small_enlarged) hx
  exact ⟨base_jet.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg condition_nonneg _)).trans
      term_bound),
    enlarged_jet.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg condition_nonneg _)).trans
      term_bound)⟩

end AnalysisFormalization.Analysis.CapFourier
