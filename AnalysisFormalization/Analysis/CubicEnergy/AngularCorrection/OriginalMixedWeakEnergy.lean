module

public import AnalysisFormalization.Analysis.CubicEnergy.AngularCorrection.OriginalHermitianWeakEnergy

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4400
set_option maxHeartbeats 7200000

noncomputable section

namespace AnalysisFormalization.A08

open AnalysisFormalization.A07 AnalysisFormalization.A06 AnalysisFormalization.A02.FrequencySplit
open Set Metric MeasureTheory
open scoped BigOperators ComplexConjugate ContDiff ENNReal NNReal

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev OriginalMixedWeakEnergyAux.Field := SchwartzMap E ℂ
open OriginalMixedWeakEnergyAux

abbrev OriginalMixedWeakEnergyAux.LP2 := FirstOrderLp 2
abbrev OriginalMixedWeakEnergyAux.Index := Fin 4

private theorem inner_eq_of_schwartz {x y : FirstOrderLp 2}
    (h : ∀ w : SchwartzMap E ℂ, inner ℂ (w.toLp 2 volume) x = inner ℂ (w.toLp 2 volume) y) :
    x = y := by
  apply ext_inner_left ℂ
  intro v
  exact (CMBilinearDual.schwartz_toLp_denseRange 2 (by norm_num)).induction_on v
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) h

private theorem schwartzGradientNorm_nonneg (p : ℝ≥0∞) (u : Field) :
    0 ≤ schwartzGradientNorm p u := ENNReal.toReal_nonneg

private def derivativeArray (u : Field) (x : E) : PiLp 2 (fun _ : Index => ℂ) :=
  WithLp.toLp 2 (fun a => coordinateDerivative a u x)

private theorem memLp_derivativeArray (p : ℝ≥0∞) (u : Field) :
    MemLp (derivativeArray u) p volume := by
  classical
  let A (a : Index) (x : E) : PiLp 2 (fun _ : Index => ℂ) :=
    PiLp.single 2 a (coordinateDerivative a u x)
  have hsum : derivativeArray u = ∑ a, A a := by
    funext x
    ext b
    rw [Finset.sum_apply]
    change _ = PiLp.proj (𝕜 := ℝ) 2 (fun _ : Index => ℂ) b (∑ a, A a x)
    rw [map_sum]
    simp [A, derivativeArray, PiLp.single_apply]
  rw [hsum]
  refine memLp_finsetSum' _ fun a _ => ?_
  have hsingle : Isometry
      (fun y : ℂ => (PiLp.single 2 a y : PiLp 2 (fun _ : Index => ℂ))) :=
    fun y z => PiLp.edist_single_same 2 (fun _ : Index => ℂ) a y z
  exact hsingle.lipschitzWith.comp_memLp (by simp) ((coordinateDerivative a u).memLp p volume)

private theorem coordinateDerivative_norm_le_gradient (p : ℝ≥0∞) (v : Field) (a : Index) :
    ‖(coordinateDerivative a v).toLp p volume‖ ≤ schwartzGradientNorm p v := by
  rw [SchwartzMap.norm_toLp]
  change (eLpNorm (coordinateDerivative a v : E → ℂ) p volume).toReal ≤
    (eLpNorm (derivativeArray v) p volume).toReal
  have hPoint (x : E) : ‖coordinateDerivative a v x‖ ≤ ‖derivativeArray v x‖ :=
    PiLp.norm_apply_le (derivativeArray v x) a
  exact ENNReal.toReal_mono (memLp_derivativeArray p v).eLpNorm_lt_top.ne
    (eLpNorm_mono_ae (coordinateDerivative a v).continuous.aestronglyMeasurable
      (ae_of_all volume hPoint))

private theorem highDerivativeLp4Sum_le_gradient (v : Field) :
    highDerivativeLp4Sum v ≤ 4 * schwartzGradientNorm 4 v := by
  calc
    _ ≤ ∑ _a : Index, schwartzGradientNorm 4 v :=
      Finset.sum_le_sum fun a _ => coordinateDerivative_norm_le_gradient 4 v a
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

private theorem multiplier_norm_le (d : SchwartzMap E ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hd : ∀ x, |d x| ≤ D) (v : Field) :
    ‖(realSchwartzMultiply d v).toLp 2 volume‖ ≤ D * ‖v.toLp 2 volume‖ := by
  have heg : eLpNorm (realSchwartzMultiply d v : E → ℂ) 2 volume ≤
      ENNReal.ofReal D * eLpNorm (v : E → ℂ) 2 volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (realSchwartzMultiply d v).continuous.aestronglyMeasurable ?_ 2
    filter_upwards with x
    rw [realSchwartzMultiply_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hd x) (norm_nonneg _)
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp, ← ENNReal.toReal_ofReal hD, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (v.eLpNorm_lt_top 2 volume)).ne heg

/-- The original frozen-wave commutator with different high input and test
entries. The two actual source pairings involve the operator and its adjoint. -/
theorem weakConstantWaveCommutatorPair_eq_mixedSource
    (m : Index → Index → ℝ) (d : Index → Index → SchwartzMap E ℝ)
    (T S : Field → LP2) (dual : ∀ v w : Field,
      inner ℂ (w.toLp 2 volume) (T v) = inner ℂ (S w) (v.toLp 2 volume)) (u w : Field) :
    let source (v : Field) := (constantWave m v + schwartzDivergence d v).toLp 2 volume
    weakConstantWaveCommutatorPair m T u w =
      inner ℂ (source w) (T u) - inner ℂ (S w) (source u) -
        weakDivergenceCommutatorPair d T u w := by
  have split (v : Field) : (constantWave m v + schwartzDivergence d v).toLp 2 volume =
      (constantWave m v).toLp 2 volume + (schwartzDivergence d v).toLp 2 volume :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_add _ _
  dsimp only
  rw [weakConstantWaveCommutatorPair, weakDivergenceCommutatorPair, split, split,
    inner_add_left, inner_add_right, dual (constantWave m u) w,
    dual (schwartzDivergence d u) w]
  ring

/-- Control every mixed high-slot entry of the same angular correction.
Keeping the adjoint pairing recovers the tensor correction with its true
matrix transpose. -/
theorem exists_originalAngular_mixed_weak_energy
    (η χ : ℝ → ℝ) {r ρ R₀ : ℝ}
    (hr : 0 < r) (hρ : 0 ≤ ρ) (hsmall : ρ < 1/2) (hR : 1 ≤ R₀)
    (hη : ContDiff ℝ ∞ η) (hzero : ∀ x ≤ r, η x = 0) (hone : ∀ x ≥ R₀, η x = 1)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x ≥ ρ ^ 2, χ x = 0) :
    let Q := closedBall (0 : E) ρ ×ˢ sphere (0 : E) 1
    ∃ (K : ℕ) (Corder Cweak : ℝ), 0 ≤ Corder ∧ 0 ≤ Cweak ∧
      ∀ {F : Joint × RotationSpace → ℂ} {W : Set (Joint × RotationSpace)},
      IsOpen W → Q ×ˢ sphere (0 : RotationSpace) 1 ⊆ W → ContDiffOn ℝ ∞ F W →
      ∀ M : ℝ, 0 ≤ M →
      (∀ n ≤ K, ∀ p ∈ Q, ∀ x : RoundSphere3,
        ‖iteratedFDeriv ℝ n F (p, (x : RotationSpace))‖ ≤ M) →
      ∀ (d : Index → Index → SchwartzMap E ℝ), (∀ a b, d a b = d b a) →
      ∀ (D : ℝ), 0 ≤ D → (∀ a b x, |d a b x| ≤ D) →
      ∀ (L : ℝ≥0), (∀ a b x, ‖fderiv ℝ (d a b : E → ℝ) x‖ ≤ (L : ℝ)) →
      ∀ H : Field, ∃ T S : Field → LP2,
        (∀ u w : Field,
          inner ℂ (w.toLp 2 volume) (T u) =
            radianHighPair (originalRegularizedAngularSymbol η χ F) H u w ∧
          inner ℂ (w.toLp 2 volume) (T u) = inner ℂ (S w) (u.toLp 2 volume)) ∧
        (∀ u, ‖T u‖ ≤ Corder * M * ‖H.toLp 4 volume‖ * highDerivativeLp4Sum u ∧
          ‖S u‖ ≤ Corder * M * ‖H.toLp 4 volume‖ * highDerivativeLp4Sum u) ∧
        ∀ (m : Index → Index → ℝ) (u w : Field),
          let source (v : Field) := (constantWave m v + schwartzDivergence d v).toLp 2 volume
          ‖Complex.I * weakConstantWaveCommutatorPair m T u w‖ ≤
            ‖source w‖ * ‖T u‖ + ‖S w‖ * ‖source u‖ +
            Cweak * M *
              (D * schwartzGradientNorm 4 H *
                (schwartzGradientNorm 2 w * schwartzGradientNorm 4 u +
                  schwartzGradientNorm 2 u * schwartzGradientNorm 4 w) +
                (L : ℝ) * ‖H.toLp 4 volume‖ * schwartzGradientNorm 2 w * schwartzGradientNorm 4 u) := by
  obtain ⟨K₀, C₀, _, hWeak⟩ := exists_originalAngular_weakDivergence_commutator_bound
    η χ hr hρ hsmall hR hη hzero hone hχ hcut
  obtain ⟨Corder, hCorder, hFirst⟩ := exists_originalAngular_highAdjoint_firstOrder_and_coordinate_commutator
    η χ hr hρ (hsmall.trans (by norm_num)) hR hη hzero hone hχ hcut
  obtain ⟨Kr, Cr, hCr, hRough⟩ := exists_originalAngular_realSchwartz_roughCommutator
    η χ hr hρ hsmall hR hη hzero hone hχ hcut
  let C := 4 * Corder + Cr
  have hC : 0 ≤ C := add_nonneg (mul_nonneg (by norm_num) hCorder) hCr
  refine ⟨max K₀ (max 27 Kr), Corder, 16 * C, hCorder, mul_nonneg (by norm_num) hC, ?_⟩
  intro F W hW hQ hF M hM hJet d hd D hD hMag L hSlope H
  obtain ⟨P, A, B, hP, hAB, hTerms, _⟩ := hWeak hW hQ hF M hM
    (fun n hn => hJet n (hn.trans (Nat.le_max_left K₀ _))) d hd D hD hMag L hSlope H
  obtain ⟨T, S, hT, hS, hPair, _⟩ := hFirst hW hQ hF M hM
    (fun n hn => hJet n (hn.trans ((Nat.le_max_left 27 Kr).trans (Nat.le_max_right K₀ _))))
  have jetKr n (hn : n ≤ Kr) := hJet n
    (hn.trans ((Nat.le_max_right 27 Kr).trans (Nat.le_max_right K₀ _)))
  have same (v : Field) : T v (H.toLp 4 volume) = P v :=
    inner_eq_of_schwartz (fun w => (hPair H v w).1.trans (hP v w).symm)
  have dual (v w : Field) : inner ℂ (w.toLp 2 volume) (P v) = inner ℂ (S H w) (v.toLp 2 volume) := by
    rw [← inner_conj_symm (S H w), (hPair H w v).2.2, starRingEnd_self_apply, same]
  refine ⟨P, S H, fun u w => ⟨hP u w, dual u w⟩,
    fun u => ⟨(same u) ▸ hT u (H.toLp 4 volume), hS H u⟩, ?_⟩
  intro m u w
  let U (v : Field) := C * M * schwartzGradientNorm 4 H * schwartzGradientNorm 4 v
  let V (v : Field) := C * M * (L : ℝ) * ‖H.toLp 4 volume‖ * schwartzGradientNorm 4 v
  have hG₂ (v : Field) : 0 ≤ schwartzGradientNorm 2 v := schwartzGradientNorm_nonneg _ _
  have hG₄ (v : Field) : 0 ≤ schwartzGradientNorm 4 v := schwartzGradientNorm_nonneg _ _
  have hU (v : Field) : 0 ≤ U v :=
    mul_nonneg (mul_nonneg (mul_nonneg hC hM) (hG₄ H)) (hG₄ v)
  have oneDerivative (a : Index) (v : Field) {x : LP2}
      (hx : ‖x‖ ≤ Corder * M * ‖(coordinateDerivative a H).toLp 4 volume‖ * highDerivativeLp4Sum v) :
      ‖x‖ ≤ U v := by
    calc
      _ ≤ Corder * M * schwartzGradientNorm 4 H * (4 * schwartzGradientNorm 4 v) :=
        hx.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (coordinateDerivative_norm_le_gradient 4 H a) (mul_nonneg hCorder hM))
          (highDerivativeLp4Sum_le_gradient v) (highDerivativeLp4Sum_nonneg v)
          (mul_nonneg (mul_nonneg hCorder hM) (hG₄ H)))
      _ = (4 * Corder) * M * schwartzGradientNorm 4 H * schwartzGradientNorm 4 v := by ring
      _ ≤ U v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCr) hM) (hG₄ H)) (hG₄ v)
  have boundA (b : Index) : ‖A b u‖ ≤ U u := by
    have eq : A b u = T u ((coordinateDerivative b H).toLp 4 volume) :=
      inner_eq_of_schwartz (fun v => (hAB b u v).1.trans (hPair (coordinateDerivative b H) u v).1.symm)
    rw [eq]
    exact oneDerivative b u (hT u _)
  have boundB (a : Index) : ‖B a w‖ ≤ U w := by
    have eq : B a w = S (coordinateDerivative a H) w :=
      inner_eq_of_schwartz (fun v => (hAB a w v).2.trans (hPair (coordinateDerivative a H) w v).2.1.symm)
    rw [eq]
    exact oneDerivative a w (hS _ w)
  have roughBound (a b : Index) :
      ‖coefficientCommutatorOutput (d a b) P (coordinateDerivative b u)‖ ≤ V u := by
    let f := coordinateDerivative b u
    have lip : LipschitzWith L (d a b : E → ℝ) :=
      lipschitzWith_of_nnNorm_fderiv_le (d a b).differentiable (fun x => hSlope a b x)
    obtain ⟨P₁, P₂, identities, normR, _⟩ := hRough hW hQ hF M hM jetKr (d a b) L lip f
    have eq₁ : P₁ (H.toLp 4 volume) = P f :=
      inner_eq_of_schwartz (fun v => (identities H v).1.trans (hP f v).symm)
    have eq₂ : P₂ (H.toLp 4 volume) = P (realSchwartzMultiply (d a b) f) :=
      inner_eq_of_schwartz (fun v => (identities H v).2.trans (hP _ v).symm)
    have bound := normR (H.toLp 4 volume)
    rw [eq₁, eq₂] at bound
    have hK : 0 ≤ Cr * M * (L : ℝ) * ‖H.toLp 4 volume‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg hCr hM) L.coe_nonneg) (norm_nonneg _)
    refine bound.trans ((mul_le_mul_of_nonneg_left (coordinateDerivative_norm_le_gradient 4 u b) hK).trans ?_)
    have hCrC : Cr ≤ C := le_add_of_nonneg_left (mul_nonneg (by norm_num) hCorder)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCrC hM) L.coe_nonneg)
      (norm_nonneg _)) (hG₄ u)
  have boundMultiplied (a b j : Index) (v : Field) :
      ‖(realSchwartzMultiply (d a b) (coordinateDerivative j v)).toLp 2 volume‖ ≤
        D * schwartzGradientNorm 2 v :=
    (multiplier_norm_le (d a b) D hD (hMag a b) _).trans
      (mul_le_mul_of_nonneg_left (coordinateDerivative_norm_le_gradient 2 v j) hD)
  have weakBound : ‖weakDivergenceCommutatorPair d P u w‖ ≤ 16 * C * M *
      (D * schwartzGradientNorm 4 H *
        (schwartzGradientNorm 2 w * schwartzGradientNorm 4 u +
          schwartzGradientNorm 2 u * schwartzGradientNorm 4 w) +
        (L : ℝ) * ‖H.toLp 4 volume‖ * schwartzGradientNorm 2 w * schwartzGradientNorm 4 u) := by
    rw [hTerms u w]
    calc
      _ ≤ ∑ _a : Index, ∑ _b : Index,
          ((D * schwartzGradientNorm 2 w) * U u + schwartzGradientNorm 2 w * V u +
            U w * (D * schwartzGradientNorm 2 u)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · exact (norm_inner_le_norm _ _).trans
            (mul_le_mul (boundMultiplied a b a w) (boundA b) (norm_nonneg _) (mul_nonneg hD (hG₂ w)))
        · exact (norm_inner_le_norm _ _).trans
            (mul_le_mul (coordinateDerivative_norm_le_gradient 2 w a) (roughBound a b) (norm_nonneg _) (hG₂ w))
        · exact (norm_inner_le_norm _ _).trans
            (mul_le_mul (boundB a) (boundMultiplied a b b u) (norm_nonneg _) (hU w))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, U, V]
        ring
  rw [norm_mul, Complex.norm_I, one_mul, weakConstantWaveCommutatorPair_eq_mixedSource m d P (S H) dual u w]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))) weakBound)

end AnalysisFormalization.A08
