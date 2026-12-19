module

public import AnalysisFormalization.Analysis.CubicEnergy.AngularCorrection.LipschitzWeakCoefficientPair

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 6500000

noncomputable section

namespace AnalysisFormalization.A08

open Filter MeasureTheory AnalysisFormalization.A06 AnalysisFormalization.A07 AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.Fourier
open scoped BigOperators ComplexConjugate ENNReal NNReal Topology

local instance roughAngularCoefficientTailLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance roughAngularCoefficientTailLpFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev RoughAngularCoefficientTailAux.Test := SchwartzMap E ℂ
open RoughAngularCoefficientTailAux

abbrev RoughAngularCoefficientTailAux.LP2 := FirstOrderLp 2

private theorem coefficientProductInner_integral (d : BoundedSymbol E) (v : Test) (y : LP2) :
    inner ℂ (symbolCLM d (v.toLp 2 volume)) y = ∫ x, conj (d x * v x) * y x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [symbolL2_ae d (v.toLp 2 volume), v.coeFn_toLp 2 volume] with x h₁ h₂
  change inner ℂ (symbolL2 d (v.toLp 2 volume) x) (y x) = _
  rw [h₁, h₂, RCLike.inner_apply']

private theorem schwartzProductInner_integral (d : SchwartzMap E ℝ) (v : Test) (y : LP2) :
    inner ℂ ((realSchwartzMultiply d v).toLp 2 volume) y =
      ∫ x, conj ((d x : ℂ) * v x) * y x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(realSchwartzMultiply d v).coeFn_toLp 2 volume] with x hx
  rw [hx, realSchwartzMultiply_apply, RCLike.inner_apply']

private theorem coefficientProductInner_tendsto
    (D : ℕ → SchwartzMap E ℝ) (d : E → ℝ) (L : ℝ≥0)
    (hLip : ∀ n, LipschitzWith L (D n)) (hzero : ∀ n, D n 0 = 0)
    (hlim : ∀ x, Tendsto (fun n => D n x) atTop (𝓝 (d x)))
    (dL2 : BoundedSymbol E) (hRep : ∀ x, dL2 x = (d x : ℂ)) (v : Test) (y : LP2) :
    Tendsto (fun n => inner ℂ ((realSchwartzMultiply (D n) v).toLp 2 volume) y) atTop
      (𝓝 (inner ℂ (symbolCLM dL2 (v.toLp 2 volume)) y)) := by
  simp only [schwartzProductInner_integral, coefficientProductInner_integral, hRep]
  let S : ℝ := SchwartzMap.seminorm ℝ 0 0 v
  let W (x : E) := ((L : ℝ)^2 * S) * (‖x‖^2 * ‖v x‖) + ‖y x‖^2
  have hy : Integrable (fun x : E => ‖y x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable y)).mp (Lp.memLp y)
  have hW : Integrable W := ((v.integrable_pow_mul volume 2).const_mul ((L : ℝ)^2 * S)).add hy
  refine tendsto_integral_of_dominated_convergence W ?_ hW ?_ ?_
  · intro n
    have h : Continuous (fun x => conj ((D n x : ℂ) * v x)) :=
      Complex.continuous_conj.comp ((Complex.continuous_ofReal.comp (D n).continuous).mul v.continuous)
    exact h.aestronglyMeasurable.mul (Lp.aestronglyMeasurable y)
  · intro n
    filter_upwards with x
    have hD : |D n x| ≤ (L : ℝ) * ‖x‖ := by
      simpa only [hzero n, sub_zero, Real.norm_eq_abs] using (hLip n).norm_sub_le x 0
    have hv : ‖v x‖ ^ 2 ≤ S * ‖v x‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (v.norm_le_seminorm ℝ x) (norm_nonneg _)
    calc
      ‖conj ((D n x : ℂ) * v x) * y x‖ = |D n x| * ‖v x‖ * ‖y x‖ := by
        rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ((L : ℝ)*‖x‖*‖v x‖) * ‖y x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (norm_nonneg _)) (norm_nonneg _)
      _ ≤ ((L : ℝ)*‖x‖*‖v x‖)^2 + ‖y x‖^2 := by
        nlinarith [sq_nonneg (((L : ℝ)*‖x‖*‖v x‖) - ‖y x‖)]
      _ = ((L : ℝ)^2 * ‖x‖^2) * ‖v x‖^2 + ‖y x‖^2 := by ring
      _ ≤ W x := by
        have hNonneg : 0 ≤ (L : ℝ)^2 * ‖x‖^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
        refine add_le_add ((mul_le_mul_of_nonneg_left hv hNonneg).trans_eq ?_) le_rfl
        ring
  · filter_upwards with x
    have h₁ := (Complex.continuous_ofReal.continuousAt.tendsto.comp (hlim x)).mul
      (tendsto_const_nhds (x := v x))
    have h₂ := Complex.continuous_conj.continuousAt.tendsto.comp h₁
    exact h₂.mul (tendsto_const_nhds (x := y x))

private theorem coefficientProduct_sub_const (d d₀ : BoundedSymbol E) (r : ℝ)
    (hRep : ∀ x, d₀ x = d x - (r : ℂ)) (v : LP2) :
    symbolCLM d₀ v = symbolCLM d v - (r : ℂ) • v := by
  change symbolL2 d₀ v = symbolL2 d v - (r : ℂ) • v
  apply Lp.ext
  filter_upwards [symbolL2_ae d₀ v, symbolL2_ae d v,
    Lp.coeFn_sub (symbolL2 d v) ((r : ℂ) • v), Lp.coeFn_smul (r : ℂ) v] with x h₁ h₂ h₃ h₄
  rw [h₁, h₃]
  simp only [Pi.sub_apply, h₂, h₄, Pi.smul_apply, smul_eq_mul, hRep, sub_mul]

/-- The coefficient commutator of a forward action and its high adjoint,
tested after physical multiplication on the two Schwartz vectors. -/
def testedHighCoefficientPair (T S : Test → LP2) (multiply : Test → LP2) (u w : Test) : ℂ :=
  inner ℂ (multiply w) (T u) - inner ℂ (S w) (multiply u)

theorem testedHighCoefficientPair_sub (T S T' S' multiply : Test → LP2) (u w : Test) :
    testedHighCoefficientPair (fun v => T v - T' v) (fun v => S v - S' v) multiply u w =
      testedHighCoefficientPair T S multiply u w - testedHighCoefficientPair T' S' multiply u w := by
  simp only [testedHighCoefficientPair, inner_sub_right, inner_sub_left]
  abel

namespace OriginalAngularCutoff

variable {η χ : ℝ → ℝ} {F : Joint × RotationSpace → ℂ} {M C₀ C₁ : ℝ}

/-- The exact difference between the degree cutoff and the full forward series. -/
def forwardAngularTail (P : OriginalAngularCutoff η χ F M C₀ C₁) (L : ℕ) (H u : Test) : LP2 :=
  P.partialForward L H u - P.fullForward H u

/-- The exact difference of the high adjoints of the same series. -/
def adjointAngularTail (P : OriginalAngularCutoff η χ F M C₀ C₁) (L : ℕ) (H u : Test) : LP2 :=
  P.partialAdjoint L H u - P.fullAdjoint H u

theorem partialAdjoint_duality (P : OriginalAngularCutoff η χ F M C₀ C₁) (L : ℕ) (H u w : Test) :
    inner ℂ (P.partialAdjoint L H w) (u.toLp 2 volume) =
      inner ℂ (w.toLp 2 volume) (P.partialForward L H u) := by
  rw [← inner_conj_symm, (P.partialPairs L H w u).2, (P.partialPairs L H u w).1, map_sum]
  simp only [radianHighPair_highAdjoint, Complex.conj_conj]

theorem fullAdjoint_duality (P : OriginalAngularCutoff η χ F M C₀ C₁) (H u w : Test) :
    inner ℂ (P.fullAdjoint H w) (u.toLp 2 volume) =
      inner ℂ (w.toLp 2 volume) (P.fullForward H u) := by
  rw [← inner_conj_symm, (P.fullPairs H w u).2, (P.fullPairs H u w).1,
    radianHighPair_highAdjoint, Complex.conj_conj]

theorem adjointAngularTail_duality (P : OriginalAngularCutoff η χ F M C₀ C₁) (L : ℕ) (H u w : Test) :
    inner ℂ (P.adjointAngularTail L H w) (u.toLp 2 volume) =
      inner ℂ (w.toLp 2 volume) (P.forwardAngularTail L H u) := by
  simp only [forwardAngularTail, adjointAngularTail, inner_sub_right, inner_sub_left,
    P.partialAdjoint_duality, P.fullAdjoint_duality]

private theorem schwartzAngularSeries (P : OriginalAngularCutoff η χ F M C₀ C₁)
    (d : SchwartzMap E ℝ) (H u w : Test) :
    HasSum (fun i => radianHighCommutatorPair (angularModeSymbol η χ F i) d H u w)
      (radianHighCommutatorPair (originalRegularizedAngularSymbol η χ F) d H u w) := by
  have hm (v : Test) : (realSchwartzMultiply d v : E → ℂ) = fun x => (d x : ℂ) * v x :=
    funext (realSchwartzMultiply_apply d v)
  simpa only [radianHighCommutatorPair, hm] using
    (P.originalSeries H (realSchwartzMultiply d u) w).sub (P.originalSeries H u (realSchwartzMultiply d w))

private theorem schwartzCoefficientTail_eq (P : OriginalAngularCutoff η χ F M C₀ C₁)
    (L : ℕ) (d : SchwartzMap E ℝ) (H u w : Test) :
    testedHighCoefficientPair (P.forwardAngularTail L H) (P.adjointAngularTail L H)
      (fun v => (realSchwartzMultiply d v).toLp 2 volume) u w =
        radianHighCommutatorPair (originalRegularizedAngularSymbol η χ F) d H u w -
          ∑ i ∈ angularDegreeFinset L, radianHighCommutatorPair (angularModeSymbol η χ F i) d H u w := by
  have hm (v : Test) : (realSchwartzMultiply d v : E → ℂ) = fun x => (d x : ℂ) * v x :=
    funext (realSchwartzMultiply_apply d v)
  unfold forwardAngularTail adjointAngularTail
  rw [testedHighCoefficientPair_sub]
  unfold testedHighCoefficientPair
  rw [P.partialAdjoint_duality, P.fullAdjoint_duality, (P.partialPairs L H u (realSchwartzMultiply d w)).1,
    (P.partialPairs L H (realSchwartzMultiply d u) w).1, (P.fullPairs H u (realSchwartzMultiply d w)).1,
    (P.fullPairs H (realSchwartzMultiply d u) w).1]
  simp only [radianHighCommutatorPair, hm, Finset.sum_sub_distrib]
  abel

/-- The genuine tested forward coefficient commutator has both cubic mode
tails. The adjoint uses the second bound by swapping the two high slots. -/
theorem schwartzCoefficientAngularTail (P : OriginalAngularCutoff η χ F M C₀ C₁)
    (L : ℕ) (d : SchwartzMap E ℝ) (ℓ : ℝ≥0) (hLip : LipschitzWith ℓ d) (H u w : Test) :
    let value := testedHighCoefficientPair (P.forwardAngularTail L H) (P.adjointAngularTail L H)
      (fun v => (realSchwartzMultiply d v).toLp 2 volume) u w
    let C := C₁ * M * (ℓ : ℝ) * ‖H.toLp 4 volume‖
    ‖value‖ ≤ C * ‖u.toLp 4 volume‖ * ‖w.toLp 2 volume‖ / ((L : ℝ) + 1)^2 ∧
    ‖value‖ ≤ C * ‖u.toLp 2 volume‖ * ‖w.toLp 4 volume‖ / ((L : ℝ) + 1)^2 := by
  dsimp only
  rw [P.schwartzCoefficientTail_eq]
  have hC₁ := P.nonnegRough
  have hM := P.nonnegM
  let term (i : HarmonicMode) := radianHighCommutatorPair (angularModeSymbol η χ F i) d H u w
  have bound {A : ℝ} (hA : 0 ≤ A) (hterm : ∀ i, ‖term i‖ ≤ A / ((i.1 : ℝ) + 1)^5) :
      ‖radianHighCommutatorPair (originalRegularizedAngularSymbol η χ F) d H u w -
        ∑ i ∈ angularDegreeFinset L, term i‖ ≤ A / ((L : ℝ) + 1)^2 := by
    have tail := (harmonic_series_estimate term hA hterm).tailBound L
    rw [(P.schwartzAngularSeries d H u w).tsum_eq] at tail
    simpa only [angularDegreeFinset, Finset.sum_sigma] using tail
  exact ⟨bound (by positivity) (fun i => P.data.roughForward i d ℓ hLip H u w),
    bound (by positivity) (fun i => P.data.roughAdjoint i d ℓ hLip H u w)⟩

/-- Both true angular tails extend to every bounded real Lipschitz coefficient.
The density cost is chosen once, before the cutoffs, symbol, degree or fields. -/
theorem exists_boundedLipschitzCoefficientAngularTail :
    ∃ K : ℝ≥0, 1 ≤ K ∧
      ∀ {η χ : ℝ → ℝ} {F : Joint × RotationSpace → ℂ} {M C₀ C₁ : ℝ}
        (P : OriginalAngularCutoff η χ F M C₀ C₁) (L : ℕ)
        (d : E → ℝ) (D : ℝ) (hD : 0 ≤ D) (hbound : ∀ x, |d x| ≤ D)
        (ℓ : ℝ≥0) (hLip : LipschitzWith ℓ d) (H u w : Test),
        let e := boundedRealCoefficient d D hD hLip.continuous.measurable hbound
        let value := testedHighCoefficientPair (P.forwardAngularTail L H) (P.adjointAngularTail L H)
          (fun v => symbolCLM e (v.toLp 2 volume)) u w
        let C := C₁ * M * (K : ℝ) * lipschitzGradientLInfty d * ‖H.toLp 4 volume‖
        ‖value‖ ≤ C * ‖u.toLp 4 volume‖ * ‖w.toLp 2 volume‖ / ((L : ℝ) + 1)^2 ∧
        ‖value‖ ≤ C * ‖u.toLp 2 volume‖ * ‖w.toLp 4 volume‖ / ((L : ℝ) + 1)^2 := by
  obtain ⟨K,hK,density⟩ := exists_realSchwartz_normalized_Lipschitz_approximation
  refine ⟨K,hK,?_⟩
  intro η χ F M C₀ C₁ P L d D hD hbound ℓ hLip H u w e value C
  let ℓ₀ := (lipschitzGradientLInfty d).toNNReal
  have hℓ : LipschitzWith ℓ₀ d := lipschitzWith_lipschitzGradientLInfty hLip
  have hgrad : 0 ≤ lipschitzGradientLInfty d := ENNReal.toReal_nonneg
  have hCoe : ((K * ℓ₀ : ℝ≥0) : ℝ) = (K : ℝ) * lipschitzGradientLInfty d := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hgrad]
  obtain ⟨v,hv₀,hvLip,hvlim⟩ := density d ℓ₀ hℓ
  let h (x : E) := d x - d 0
  have hh (x : E) : |h x| ≤ 2 * D := by
    have hdiff : |d x - d 0| ≤ |d x| + |d 0| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (d x) (d 0)
    exact hdiff.trans (by linarith [hbound x, hbound 0])
  let e₀ := boundedRealCoefficient h (2 * D) (by positivity)
    (hLip.continuous.measurable.sub measurable_const) hh
  have shifted (x : E) : e₀ x = e x - (d 0 : ℂ) := Complex.ofReal_sub _ _
  let T := P.forwardAngularTail L H
  let S := P.adjointAngularTail L H
  have leftLim := coefficientProductInner_tendsto v h (K * ℓ₀) hvLip hv₀ hvlim e₀ (fun _ => rfl) w (T u)
  have rightLim : Tendsto (fun n => inner ℂ (S w) ((realSchwartzMultiply (v n) u).toLp 2 volume))
      atTop (𝓝 (inner ℂ (S w) (symbolCLM e₀ (u.toLp 2 volume)))) := by
    have limit := coefficientProductInner_tendsto v h (K * ℓ₀) hvLip hv₀ hvlim e₀ (fun _ => rfl) u (S w)
    simpa only [Function.comp_def, inner_conj_symm] using
      Complex.continuous_conj.continuousAt.tendsto.comp limit
  have normal : testedHighCoefficientPair T S (fun z => symbolCLM e₀ (z.toLp 2 volume)) u w = value := by
    change _ = testedHighCoefficientPair T S (fun z => symbolCLM e (z.toLp 2 volume)) u w
    simp only [testedHighCoefficientPair]
    rw [coefficientProduct_sub_const e e₀ (d 0) shifted, coefficientProduct_sub_const e e₀ (d 0) shifted]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have dual : inner ℂ (S w) (u.toLp 2 volume) = inner ℂ (w.toLp 2 volume) (T u) :=
      P.adjointAngularTail_duality L H u w
    rw [dual]
    ring
  have pairLim : Tendsto (fun n => testedHighCoefficientPair T S
      (fun z => (realSchwartzMultiply (v n) z).toLp 2 volume) u w) atTop (𝓝 value) := by
    rw [← normal]
    exact leftLim.sub rightLim
  constructor
  · apply le_of_tendsto' pairLim.norm
    intro n
    simpa only [C, hCoe, mul_assoc] using (P.schwartzCoefficientAngularTail L (v n) (K * ℓ₀) (hvLip n) H u w).1
  · apply le_of_tendsto' pairLim.norm
    intro n
    simpa only [C, hCoe, mul_assoc] using (P.schwartzCoefficientAngularTail L (v n) (K * ℓ₀) (hvLip n) H u w).2

end OriginalAngularCutoff

end AnalysisFormalization.A08
