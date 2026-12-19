module

public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.CMBilinearDualDensity
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.QuantitativeFixedWindowFreezing

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A03

open Filter Function MeasureTheory Metric Set AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A02.FrequencySplit.CMBilinearDual (schwartzBump schwartzBump_apply)
open scoped ComplexConjugate ContDiff NNReal Topology

/-- The same real window localizes the output and input spatial variables. -/
def freezingWindowAmplitude (ψ : ContDiffBump (0 : E)) (amp : E → E → E → ℂ) :
    E → E → E → ℂ :=
  fun x y ξ => (ψ x : ℂ) * (ψ y : ℂ) * amp x y ξ

/-- The corresponding localization of the smoothing kernel. -/
def freezingWindowKernel (ψ : ContDiffBump (0 : E)) (K : E → E → ℂ) : E → E → ℂ :=
  fun x y => (ψ x : ℂ) * (ψ y : ℂ) * K x y

/-- The fixed window is identically one near each point of both localization sets. -/
theorem freezingWindow_plateau (outer : SchwartzMap E ℂ)
    (hc : HasCompactSupport (outer : E → ℂ)) (Rb : ℝ) {x : E}
    (hx : x ∈ tsupport (outer : E → ℂ) ∪ closedBall 0 Rb) :
    (freezingWindow outer hc Rb : E → ℝ) =ᶠ[𝓝 x] 1 :=
  (freezingWindow outer hc Rb).eventuallyEq_one_of_mem_ball
    ((freezingWindow_bounds outer hc Rb).1 hx)

theorem freezingWindow_mul_outer (outer : SchwartzMap E ℂ)
    (hc : HasCompactSupport (outer : E → ℂ)) (Rb : ℝ) (x : E) :
    (freezingWindow outer hc Rb x : ℂ) * outer x = outer x := by
  by_cases hx : x ∈ tsupport (outer : E → ℂ)
  · have one : freezingWindow outer hc Rb x = 1 :=
      (freezingWindow_plateau outer hc Rb (Or.inl hx)).self_of_nhds
    simp only [one, Complex.ofReal_one, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

theorem freezingWindowAmplitude_smooth (ψ : ContDiffBump (0 : E)) (amp : E → E → E → ℂ)
    (h : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2)) :
    ContDiff ℝ ∞ (fun p : E × E × E => freezingWindowAmplitude ψ amp p.1 p.2.1 p.2.2) := by
  have smooth : ContDiff ℝ ∞ (fun x : E => (ψ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ψ.contDiff
  exact ((smooth.comp contDiff_fst).mul (smooth.comp (contDiff_fst.comp contDiff_snd))).mul h

private theorem window_zero_outside (ψ : ContDiffBump (0 : E)) {x : E}
    (hx : x ∉ closedBall (0 : E) ψ.rOut) : ψ x = 0 :=
  ψ.zero_of_le_dist (le_of_lt (lt_of_not_ge hx))

theorem freezingWindowAmplitude_outputSupport (ψ : ContDiffBump (0 : E)) (amp : E → E → E → ℂ)
    (x y ξ : E) (hx : x ∉ closedBall (0 : E) ψ.rOut) : freezingWindowAmplitude ψ amp x y ξ = 0 := by
  simp [freezingWindowAmplitude, window_zero_outside ψ hx]

theorem freezingWindowAmplitude_inputSupport (ψ : ContDiffBump (0 : E)) (amp : E → E → E → ℂ)
    (x y ξ : E) (hy : y ∉ closedBall (0 : E) ψ.rOut) : freezingWindowAmplitude ψ amp x y ξ = 0 := by
  simp [freezingWindowAmplitude, window_zero_outside ψ hy]

theorem freezingWindowKernel_contDiff (ψ : ContDiffBump (0 : E)) (K : E → E → ℂ)
    (h : ContDiff ℝ 1 (uncurry K)) : ContDiff ℝ 1 (uncurry (freezingWindowKernel ψ K)) := by
  have smooth : ContDiff ℝ 1 (fun x : E => (ψ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ψ.contDiff
  exact ((smooth.comp contDiff_fst).mul (smooth.comp contDiff_snd)).mul h

theorem freezingWindowKernel_support (ψ : ContDiffBump (0 : E)) (K : E → E → ℂ)
    (x y : E) (h : x ∉ closedBall (0 : E) ψ.rOut ∨ y ∉ closedBall (0 : E) ψ.rOut) :
    freezingWindowKernel ψ K x y = 0 := by
  rcases h with hx | hy
  · simp [freezingWindowKernel, window_zero_outside ψ hx]
  · simp [freezingWindowKernel, window_zero_outside ψ hy]

/-- The two window derivatives each cost one copy of the fixed first seminorm. -/
def freezingWindowKernelC1Factor (ψ : ContDiffBump (0 : E)) : ℝ≥0 :=
  ⟨1 + 2 * SchwartzMap.seminorm ℝ 0 1 (schwartzBump ψ),
    add_nonneg zero_le_one (mul_nonneg (by norm_num) (apply_nonneg _ _))⟩

private theorem norm_fderiv_product_le {f g : E × E → ℂ} {p : E × E}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    ‖fderiv ℝ (f * g) p‖ ≤ ‖f p‖ * ‖fderiv ℝ g p‖ + ‖g p‖ * ‖fderiv ℝ f p‖ := by
  rw [fderiv_mul hf hg]
  exact (norm_add_le _ _).trans (add_le_add
    (ContinuousLinearMap.opNorm_smul_le (f p) (fderiv ℝ g p))
    (ContinuousLinearMap.opNorm_smul_le (g p) (fderiv ℝ f p)))

theorem freezingWindowKernel_c1Budget (ψ : ContDiffBump (0 : E)) (K : E → E → ℂ)
    {MK : ℝ} (hK : ContDiff ℝ 1 (uncurry K)) (budget : CompactKernelC1Budget K MK) :
    CompactKernelC1Budget (freezingWindowKernel ψ K) ((freezingWindowKernelC1Factor ψ : ℝ) * MK) := by
  let w := schwartzBump ψ
  let S := SchwartzMap.seminorm ℝ 0 1 w
  have wNorm (z : E) : ‖w z‖ ≤ 1 := by
    change ‖(ψ z : ℂ)‖ ≤ 1
    rw [Complex.norm_of_nonneg ψ.nonneg]
    exact ψ.le_one
  have projBound (π : E × E →L[ℝ] E) (hπ : ‖π‖ ≤ 1) (p : E × E) :
      ‖fderiv ℝ ((w : E → ℂ) ∘ π) p‖ ≤ S := by
    rw [fderiv_comp p w.differentiableAt π.differentiableAt, π.fderiv]
    calc
      _ ≤ ‖fderiv ℝ w (π p)‖ * ‖π‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ w (π p)‖ := mul_le_of_le_one_right (norm_nonneg _) hπ
      _ ≤ S := by
        simpa only [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero] using
          w.norm_iteratedFDeriv_le_seminorm ℝ 1 (π p)
  let f := (w : E → ℂ) ∘ ContinuousLinearMap.fst ℝ E E
  let g := (w : E → ℂ) ∘ ContinuousLinearMap.snd ℝ E E
  have df : Differentiable ℝ f := w.differentiable.comp differentiable_fst
  have dg : Differentiable ℝ g := w.differentiable.comp differentiable_snd
  intro x y
  let p : E × E := (x, y)
  have weight : ‖(f * g) p‖ ≤ 1 := (norm_mul (w x) (w y)).le.trans
    ((mul_le_of_le_one_right (norm_nonneg _) (wNorm y)).trans (wNorm x))
  have dweight : ‖fderiv ℝ (f * g) p‖ ≤ 2 * S := calc
    _ ≤ ‖f p‖ * ‖fderiv ℝ g p‖ + ‖g p‖ * ‖fderiv ℝ f p‖ := norm_fderiv_product_le (df p) (dg p)
    _ ≤ 1 * S + 1 * S := add_le_add
      (mul_le_mul (wNorm x) (projBound _ (ContinuousLinearMap.norm_snd_le ℝ E E) p)
        (norm_nonneg _) zero_le_one)
      (mul_le_mul (wNorm y) (projBound _ (ContinuousLinearMap.norm_fst_le ℝ E E) p)
        (norm_nonneg _) zero_le_one)
    _ = 2 * S := by ring
  obtain ⟨value, deriv⟩ := budget x y
  have MK0 : 0 ≤ MK := (norm_nonneg _).trans value
  change ‖(f * g) p * K x y‖ ≤ _ ∧ ‖fderiv ℝ ((f * g) * uncurry K) p‖ ≤ _
  constructor
  · rw [norm_mul]
    have factor : 1 ≤ (freezingWindowKernelC1Factor ψ : ℝ) :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) (apply_nonneg _ _))
    exact (mul_le_mul weight value (norm_nonneg _) zero_le_one).trans
      (mul_le_mul_of_nonneg_right factor MK0)
  · calc
      _ ≤ ‖(f * g) p‖ * ‖fderiv ℝ (uncurry K) p‖ + ‖K x y‖ * ‖fderiv ℝ (f * g) p‖ :=
        norm_fderiv_product_le ((df.mul dg) p) (hK.differentiable (by norm_num) p)
      _ ≤ 1 * MK + MK * (2 * S) := add_le_add
        (mul_le_mul weight deriv (norm_nonneg _) zero_le_one)
        (mul_le_mul value dweight (norm_nonneg _) MK0)
      _ = (freezingWindowKernelC1Factor ψ : ℝ) * MK := by
        change 1 * MK + MK * (2 * S) = (1 + 2 * S) * MK
        ring

/-- At each frequency cutoff the input window multiplies the Schwartz test
inside the physical integral, and the output window factors out. -/
theorem radianTwoPointCutoffAction_freezingWindowAmplitude (ψ : ContDiffBump (0 : E))
    (amp : E → E → E → ℂ) (κ u : SchwartzMap E ℂ) :
    radianTwoPointCutoffAction (freezingWindowAmplitude ψ amp) κ u =
      fun x => (ψ x : ℂ) * radianTwoPointCutoffAction amp κ (energyProduct (schwartzBump ψ) u) x := by
  funext x
  have inner (ξ : E) :
      (∫ y : E, patchFourierPhase (-ξ) y * freezingWindowAmplitude ψ amp x y (tau • ξ) * u y) =
        (ψ x : ℂ) * ∫ y : E, patchFourierPhase (-ξ) y * amp x y (tau • ξ) *
          energyProduct (schwartzBump ψ) u y := by
    rw [← integral_const_mul (ψ x : ℂ)]
    apply integral_congr_ae
    filter_upwards with y
    simp only [freezingWindowAmplitude, energyProduct_apply, schwartzBump_apply]
    ring
  unfold radianTwoPointCutoffAction
  rw [← integral_const_mul (ψ x : ℂ)]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [inner]
  ac_rfl

theorem compactKernelAction_freezingWindowKernel (ψ : ContDiffBump (0 : E))
    (K : E → E → ℂ) (u : SchwartzMap E ℂ) :
    compactKernelAction (freezingWindowKernel ψ K) u =
      fun x => (ψ x : ℂ) * compactKernelAction K (energyProduct (schwartzBump ψ) u) x := by
  funext x
  unfold compactKernelAction
  rw [← integral_const_mul (ψ x : ℂ)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [freezingWindowKernel, energyProduct_apply, schwartzBump_apply]
  ring

/-- The real window may pass to the conjugated test slot of the pairing. -/
theorem weylLebesguePairing_freezingWindow (ψ : ContDiffBump (0 : E)) (f : E → ℂ)
    (v : SchwartzMap E ℂ) :
    weylLebesguePairing (fun x => (ψ x : ℂ) * f x) v =
      weylLebesguePairing f (energyProduct (schwartzBump ψ) v) := by
  unfold weylLebesguePairing
  apply integral_congr_ae
  filter_upwards with x
  simp only [energyProduct_apply, schwartzBump_apply, map_mul, Complex.conj_ofReal]
  ac_rfl

/-- Localizing both kernels preserves P2's weak representation with the
same frequency cutoffs, outer cutoff and operator. -/
theorem freezingWindow_representation (outer : SchwartzMap E ℂ)
    (hc : HasCompactSupport (outer : E → ℂ)) (Rb : ℝ)
    (amp : E → E → E → ℂ) (K : E → E → ℂ) (κ : ℕ → SchwartzMap E ℂ)
    (B : SchwartzMap E ℂ → SchwartzMap E ℂ)
    (representation : ∀ u v : SchwartzMap E ℂ,
      Tendsto (fun n => weylLebesguePairing (radianTwoPointCutoffAction amp (κ n) u) v)
        atTop (𝓝 (weylLebesguePairing
          (sandwichedScalarTest outer (fun w => (B w : E → ℂ)) u - compactKernelAction K u) v))) :
    let ψ := freezingWindow outer hc Rb
    ∀ u v : SchwartzMap E ℂ,
      Tendsto (fun n => weylLebesguePairing
        (radianTwoPointCutoffAction (freezingWindowAmplitude ψ amp) (κ n) u) v)
        atTop (𝓝 (weylLebesguePairing (sandwichedScalarTest outer (fun w => (B w : E → ℂ)) u -
          compactKernelAction (freezingWindowKernel ψ K) u) v)) := by
  intro ψ u v
  let uψ := energyProduct (schwartzBump ψ) u
  let Q := sandwichedScalarTest outer (fun w => (B w : E → ℂ))
  have absorb (x : E) : (ψ x : ℂ) * outer x = outer x :=
    freezingWindow_mul_outer outer hc Rb x
  have input : energyProduct outer uψ = energyProduct outer u := by
    ext x
    simp only [uψ, energyProduct_apply, schwartzBump_apply]
    rw [mul_left_comm, ← mul_assoc, absorb]
  have sandwich (x : E) : (ψ x : ℂ) * Q uψ x = Q u x := by
    simp only [Q, sandwichedScalarTest, input, ← mul_assoc, absorb]
  have target : (fun x => (ψ x : ℂ) * ((Q uψ - compactKernelAction K uψ) x)) =
      Q u - compactKernelAction (freezingWindowKernel ψ K) u := by
    funext x
    rw [compactKernelAction_freezingWindowKernel]
    change (ψ x : ℂ) * (Q uψ x - compactKernelAction K uψ x) =
      Q u x - (ψ x : ℂ) * compactKernelAction K uψ x
    rw [mul_sub, sandwich]
  simp_rw [radianTwoPointCutoffAction_freezingWindowAmplitude, weylLebesguePairing_freezingWindow]
  rw [← target, weylLebesguePairing_freezingWindow]
  exact representation _ _

end AnalysisFormalization.A03
