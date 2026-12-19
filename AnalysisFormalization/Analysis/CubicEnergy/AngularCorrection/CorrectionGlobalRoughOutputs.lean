module

public import AnalysisFormalization.Analysis.CubicEnergy.AngularCorrection.OriginalWeakDivergenceCommutator
public import AnalysisFormalization.Analysis.CubicEnergy.AngularCorrection.CorrectionAngularFullBounds
public import AnalysisFormalization.Analysis.CubicEnergy.AngularCorrection.CorrectionLipschitzDensity
public import AnalysisFormalization.Analysis.CubicEnergy.AngularCorrection.CorrectionLipschitzFourierLimit
public import AnalysisFormalization.Analysis.CubicEnergy.AngularCorrection.CorrectionSymbolRepresentative

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 8000000

noncomputable section

namespace AnalysisFormalization.A08

open Filter MeasureTheory AnalysisFormalization.A08 AnalysisFormalization.A07 AnalysisFormalization.A06 AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.Fourier
open scoped ComplexConjugate ENNReal NNReal Topology


local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev CorrectionGlobalRoughOutputsAux.Test := SchwartzMap E ℂ
open CorrectionGlobalRoughOutputsAux

abbrev CorrectionGlobalRoughOutputsAux.LP2 := FirstOrderLp 2

private theorem inner_realSchwartzCoefficient (d : SchwartzMap E ℝ) (w : SchwartzMap E ℂ)
    (y : FirstOrderLp 2) :
    inner ℂ (w.toLp 2 volume) (symbolCLM (realSchwartzCoefficient d) y) =
      inner ℂ ((realSchwartzMultiply d w).toLp 2 volume) y := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [w.coeFn_toLp 2 volume, (realSchwartzMultiply d w).coeFn_toLp 2 volume,
    symbolL2_ae (realSchwartzCoefficient d) y] with x hx hw hd
  change inner ℂ ((w.toLp 2 volume) x) (symbolL2 (realSchwartzCoefficient d) y x) =
    inner ℂ (((realSchwartzMultiply d w).toLp 2 volume) x) (y x)
  rw [hx, hw, hd, realSchwartzMultiply_apply]
  simp only [RCLike.inner_apply', map_mul, realSchwartzCoefficient, Complex.conj_ofReal]
  ring

private theorem inner_coefficientCommutatorOutput (d : SchwartzMap E ℝ)
    (T : Test → FirstOrderLp 2) (v w : Test) :
    inner ℂ (w.toLp 2 volume) (coefficientCommutatorOutput d T v) =
      inner ℂ ((realSchwartzMultiply d w).toLp 2 volume) (T v) -
        inner ℂ (w.toLp 2 volume) (T (realSchwartzMultiply d v)) := by
  rw [coefficientCommutatorOutput, inner_sub_right, inner_realSchwartzCoefficient]

private theorem existsLp2_of_tested_limit
    (q : ℕ → LP2) (l : Test → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hLim : ∀ w, Tendsto (fun n => inner ℂ (q n) (w.toLp 2 volume)) atTop (𝓝 (l w)))
    (hNorm : ∀ w, ‖l w‖ ≤ K * ‖w.toLp 2 volume‖) :
    ∃ y : LP2, ‖y‖ ≤ K ∧ ∀ w : Test, inner ℂ y (w.toLp 2 volume) = l w := by
  let a (n : ℕ) : Test →ₗ[ℂ] ℂ :=
    (innerSL ℂ (q n)).toLinearMap.comp (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap
  have ha (w : Test) : Tendsto (fun n => a n w) atTop (𝓝 (l w)) := hLim w
  let A : Test →ₗ[ℂ] ℂ :=
    { toFun := l
      map_add' := fun f g => tendsto_nhds_unique (ha (f+g))
        (by simpa only [map_add] using (ha f).add (ha g))
      map_smul' := fun c f => tendsto_nhds_unique (ha (c • f))
        (by simpa only [map_smul, RingHom.id_apply] using (ha f).const_smul c) }
  let e := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E)).toLinearMap
  have he : DenseRange e := CMBilinearDual.schwartz_toLp_denseRange 2 (by norm_num)
  have hA (v : Test) : ‖A v‖ ≤ K * ‖e v‖ := hNorm v
  let U := A.extendOfNorm e
  have hU : ‖U‖ ≤ K := LinearMap.opNorm_extendOfNorm_le he hK hA
  have hApply (v : SchwartzMap E ℂ) : U (v.toLp 2 volume) = A v :=
    LinearMap.extendOfNorm_eq he ⟨K, hA⟩ v
  let y := (InnerProductSpace.toDual ℂ LP2).symm U
  refine ⟨y, by simpa only [y, LinearIsometryEquiv.norm_map] using hU, ?_⟩
  intro w
  rw [InnerProductSpace.toDual_symm_apply, hApply]
  rfl

private theorem realSchwartzRoughOutput_pair
    (b : Joint → ℂ) (H : E → ℂ) (T : Test → LP2)
    (hT : ∀ u w : Test, inner ℂ (w.toLp 2 volume) (T u) = radianHighPair b H u w)
    (d : SchwartzMap E ℝ) (v w : Test) :
    inner ℂ (w.toLp 2 volume) (coefficientCommutatorOutput d T v) =
      -radianHighCommutatorPair b d H v w := by
  have mul_eq (u : Test) : (realSchwartzMultiply d u : E → ℂ) =
      fun x => (d x : ℂ) * u x := funext (realSchwartzMultiply_apply d u)
  rw [inner_coefficientCommutatorOutput, hT, hT, mul_eq, mul_eq, radianHighCommutatorPair, neg_sub]

/-- The original two operator commutators on the high slot extend from
Schwartz coefficients to any globally Lipschitz real coefficient. Both
L² outputs realize the distributional Fourier pairings with the actual
symbol and its actual high adjoint. -/
theorem exists_full_globalLipschitz_rough_outputs :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ {η χ : ℝ → ℝ} {F : Joint × RotationSpace → ℂ} {M C₀ C₁ : ℝ}
      (_ : OriginalAngularCutoff η χ F M C₀ C₁)
      {b : Joint → ℂ} {B : ℝ}, Measurable b → 0 ≤ B →
      (∀ p, ‖b p‖ ≤ B * (1 + ‖p.1‖ + ‖p.2‖)) →
      b =ᵐ[volume] originalRegularizedAngularSymbol η χ F →
      ∀ (d : E → ℝ) (L : ℝ≥0), LipschitzWith L d → ∀ H v : Test,
      let B₀ := 2 * (C₁ * M * ((C*L : ℝ≥0) : ℝ) * ‖H.toLp 4 volume‖) * ‖v.toLp 4 volume‖
      ∃ U V : LP2, ‖U‖ ≤ B₀ ∧ ‖V‖ ≤ B₀ ∧ ∀ w : Test,
        inner ℂ (w.toLp 2 volume) U =
          -radianHighCommutatorPair (originalRegularizedAngularSymbol η χ F) d H v w ∧
        inner ℂ (w.toLp 2 volume) V =
          -radianHighCommutatorPair (highAdjointSymbol (originalRegularizedAngularSymbol η χ F))
            d (fun x => conj (H x)) v w := by
  obtain ⟨C,hC,approx⟩ := exists_realSchwartz_normalized_Lipschitz_approximation
  refine ⟨C,hC,?_⟩
  intro η χ F M C₀ C₁ P b B hb hB hsize hRep d L hd H v B₀
  obtain ⟨D,hDzero,hDlip,hDlim⟩ := approx d L hd
  let a := originalRegularizedAngularSymbol η χ F
  have hC₁ := P.nonnegRough
  have hM := P.nonnegM
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hLimit (u w : Test) :
      Tendsto (fun n => radianHighCommutatorPair a (D n) H u w) atTop
        (𝓝 (radianHighCommutatorPair a d H u w)) := by
    have h := tendsto_radianHighCommutatorPair_normalizedCoefficient
      b hb B hB hsize (fun n x => D n x) (fun x => d x-d 0) (C*L) hDlip hDzero hDlim H u w
    rw [radianHighCommutatorPair_sub_value_at_zero b hb B hB hsize d L hd H u w] at h
    simpa only [radianHighCommutatorPair_congr_ae_symbol hRep] using h
  let U' (n : ℕ) := coefficientCommutatorOutput (D n) (P.fullForward H) v
  let V' (n : ℕ) := coefficientCommutatorOutput (D n) (P.fullAdjoint H) v
  let targetU (w : Test) := -conj (radianHighCommutatorPair a d H v w)
  let targetV (w : Test) := radianHighCommutatorPair a d H w v
  have hTestU (n : ℕ) (w : Test) :
      inner ℂ (U' n) (w.toLp 2 volume) = -conj (radianHighCommutatorPair a (D n) H v w) := by
    rw [← inner_conj_symm]
    rw [show inner ℂ (w.toLp 2 volume) (U' n) = _ from
      realSchwartzRoughOutput_pair a H (P.fullForward H) (fun u w => (P.fullPairs H u w).1) (D n) v w, map_neg]
  have hTestV (n : ℕ) (w : Test) :
      inner ℂ (V' n) (w.toLp 2 volume) = radianHighCommutatorPair a (D n) H w v := by
    rw [← inner_conj_symm]
    rw [show inner ℂ (w.toLp 2 volume) (V' n) = _ from
      realSchwartzRoughOutput_pair (highAdjointSymbol a) (fun x => conj (H x)) (P.fullAdjoint H)
        (fun u w => (P.fullPairs H u w).2) (D n) v w]
    rw [radianHighCommutatorPair_highAdjoint, neg_neg, starRingEnd_self_apply]
  have hLimU (w : Test) : Tendsto (fun n => inner ℂ (U' n) (w.toLp 2 volume)) atTop (𝓝 (targetU w)) :=
    ((Complex.continuous_conj.continuousAt.tendsto.comp (hLimit v w)).neg).congr (fun n => (hTestU n w).symm)
  have hLimV (w : Test) : Tendsto (fun n => inner ℂ (V' n) (w.toLp 2 volume)) atTop (𝓝 (targetV w)) :=
    (hLimit w v).congr (fun n => (hTestV n w).symm)
  have normU (w : Test) : ‖targetU w‖ ≤ B₀ * ‖w.toLp 2 volume‖ := by
    simp only [targetU, norm_neg, Complex.norm_conj]
    exact le_of_tendsto' (hLimit v w).norm
      (fun n => (P.full_realSchwartz_rough_bounds (D n) (C*L) (hDlip n) H v w).1)
  have normV (w : Test) : ‖targetV w‖ ≤ B₀ * ‖w.toLp 2 volume‖ := by
    exact le_of_tendsto' (hLimit w v).norm (fun n => by
      simpa only [B₀, mul_assoc, mul_comm, mul_left_comm] using
        (P.full_realSchwartz_rough_bounds (D n) (C*L) (hDlip n) H w v).2)
  obtain ⟨U,hU,testU⟩ := existsLp2_of_tested_limit U' targetU B₀ hB₀ hLimU normU
  obtain ⟨V,hV,testV⟩ := existsLp2_of_tested_limit V' targetV B₀ hB₀ hLimV normV
  refine ⟨U,V,hU,hV,fun w => ⟨?_,?_⟩⟩
  · rw [← inner_conj_symm, testU]
    change conj (-conj (radianHighCommutatorPair a d H v w)) = _
    rw [map_neg, starRingEnd_self_apply]
  · rw [← inner_conj_symm, testV, radianHighCommutatorPair_highAdjoint, neg_neg]

end AnalysisFormalization.A08
