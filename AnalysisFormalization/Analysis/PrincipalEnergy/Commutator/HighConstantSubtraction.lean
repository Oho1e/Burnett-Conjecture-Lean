module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Commutator.HighApproximateConstant
public import AnalysisFormalization.Analysis.PrincipalEnergy.Commutator.HighOffSupportAction
public import AnalysisFormalization.Analysis.PrincipalEnergy.Commutator.RenormalizedKernel
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace AnalysisFormalization.Analysis.FirstOrderDyadic

open Filter MeasureTheory Set Metric AnalysisFormalization.Microlocal.AngularDyadicKernel
open scoped Topology ContDiff

private def expandingCompactSchwartz (χ : SchwartzMap E ℂ) (hχ : HasCompactSupport (χ : E → ℂ))
    {s : ℝ} (hs : 0 < s) : SchwartzMap E ℂ := by
  let e : E ≃ₜ E := Homeomorph.smulOfNeZero (s⁻¹) (inv_ne_zero hs.ne')
  have hc : HasCompactSupport (fun x : E => χ (s⁻¹ • x)) := hχ.comp_homeomorph e
  have hSmooth : ContDiff ℝ ∞ (χ : E → ℂ) := χ.smooth _
  have hDil : ContDiff ℝ ∞ (fun x : E => s⁻¹ • x) := contDiff_const_smul (s⁻¹)
  exact hc.toSchwartzMap (hSmooth.comp hDil)

private theorem inverse_fifth_le_shifted {r δ : ℝ} (hδ : 0 < δ) (hr : δ ≤ r) :
    (r^5)⁻¹ ≤ (1+δ⁻¹)^5 * ((1+r)^5)⁻¹ := by
  have hR : 0 < r := hδ.trans_le hr
  have hz : 1 ≤ δ⁻¹ * r := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hδ).mpr (by simpa using hr)
  have hm : 1+r ≤ (1+δ⁻¹)*r := by nlinarith
  rw [← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ (pow_pos hR _) (pow_pos (by positivity : 0 < 1+r) _)).mpr
  rw [one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hm _

private theorem shifted_inverse_fifth_integrable (x : E) :
    Integrable (fun y : E => ((1 + ‖x-y‖)^5)⁻¹) (volume : Measure E) := by
  let f (y : E) : ℝ := (1 + ‖y‖) ^ (-(5 : ℝ))
  have hdim : (Module.finrank ℝ E : ℝ) < 5 := by norm_num [finrank_euclideanSpace_fin]
  have hf : Integrable f (volume : Measure E) :=
    integrable_one_add_norm (μ := (volume : Measure E)) hdim
  have hShift : MeasurePreserving (fun y : E => x - y) (volume : Measure E) (volume : Measure E) :=
    (volume : Measure E).measurePreserving_sub_left x
  have hPull : Integrable (f ∘ (fun y : E => x - y)) (volume : Measure E) :=
    hShift.integrable_comp_of_integrable hf
  refine hPull.congr (Eventually.of_forall fun y => ?_)
  change (1 + ‖x-y‖) ^ (-(5 : ℝ)) = ((1 + ‖x-y‖)^5)⁻¹
  rw [Real.rpow_neg (by positivity)]
  norm_num [Real.rpow_natCast]

/-- If the input is locally constant at the evaluation point, the actual
high-frequency action equals the integral against that constant-subtracted
input. The subtraction at infinity is justified by genuine expanding tests. -/
theorem firstOrderHighAction_eq_kernel_sub_constant {a : E → E → ℂ}
    (ha : FrequencyOrderOne a) (g χ : SchwartzMap E ℂ)
    (hχC : HasCompactSupport (χ : E → ℂ)) (hχOne : ∀ y : E, ‖y‖ ≤ 1 → χ y = 1)
    (hχBound : ∀ y : E, ‖χ y‖ ≤ 1)
    (x : E) (c : ℂ) (δ : ℝ) (hδ : 0 < δ) (hNear : ∀ y ∈ ball x δ, g y = c) :
    Integrable (fun y => firstOrderKernel a x (x-y) * (g y-c)) ∧
      firstOrderHighAction a g x = ∫ y, firstOrderKernel a x (x-y) * (g y-c) := by
  obtain ⟨N,hN⟩ := exists_nat_ge (‖x‖+δ)
  let s (n : ℕ) : ℝ := ((n+N : ℕ) : ℝ) + 1
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  let χn (n : ℕ) : SchwartzMap E ℂ := expandingCompactSchwartz χ hχC (hs n)
  have hχn (n : ℕ) : (χn n : E → ℂ) = expandingInput χ (s n) := rfl
  have hχNorm (n : ℕ) (y : E) : ‖χn n y‖ ≤ 1 := by
    rw [congrFun (hχn n) y]
    exact hχBound ((s n)⁻¹ • y)
  have hPlateau (n : ℕ) (y : E) (hy : ‖y‖ ≤ s n) : χn n y = 1 := by
    rw [congrFun (hχn n) y]
    change χ ((s n)⁻¹ • y) = 1
    apply hχOne
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs n).le), ← div_eq_inv_mul]
    exact (div_le_one (hs n)).mpr hy
  let g' (n : ℕ) : SchwartzMap E ℂ := g - c • χn n
  have hg' (n : ℕ) (y : E) (hy : y ∈ ball x δ) : g' n y = 0 := by
    have hDist : ‖y-x‖ < δ := by simpa only [mem_ball,dist_eq_norm] using hy
    have hSize : ‖y‖ ≤ ‖y-x‖ + ‖x‖ := by simpa using norm_add_le (y-x) x
    have hR : (N : ℝ) ≤ s n := by
      have ha : N ≤ n+N := Nat.le_add_left _ _
      unfold s
      have hb : (N : ℝ) ≤ ((n+N : ℕ) : ℝ) := by exact_mod_cast ha
      linarith
    have hSmall : ‖y‖ ≤ s n := by linarith
    simp only [g', sub_apply, smul_apply, hNear y hy, hPlateau n y hSmall,
      smul_eq_mul, mul_one, sub_self]
  have hxSupport (n : ℕ) : x ∉ tsupport (g' n : E → ℂ) := by
    have hsupp : Function.support (g' n : E → ℂ) ⊆ (ball x δ)ᶜ :=
      fun y hy h => hy (hg' n y h)
    exact fun h => (closure_minimal hsupp isOpen_ball.isClosed_compl h) (mem_ball_self hδ)
  obtain ⟨p,C,hC,hp,hBound⟩ := exists_normalizedInverseProfiles ha
  let K (y : E) : ℂ := firstOrderKernel a x (x-y)
  let Ebound (y : E) : ℝ := (34*C*(1+δ⁻¹)^5 * (SchwartzMap.seminorm ℝ 0 0 g + ‖c‖)) *
    ((1+‖x-y‖)^5)⁻¹
  have hBound₁ : Integrable Ebound := (shifted_inverse_fifth_integrable x).const_mul _
  have hDom (n : ℕ) (y : E) : ‖K y * g' n y‖ ≤ Ebound y := by
    by_cases hy : y ∈ ball x δ
    · rw [hg' n y hy, mul_zero, norm_zero]
      unfold Ebound
      positivity
    have hDist : δ ≤ ‖x-y‖ := by
      simpa only [mem_ball,dist_comm y x,dist_eq_norm,not_lt] using hy
    have hNev : x-y ≠ 0 := norm_pos_iff.mp (hδ.trans_le hDist)
    have hK := ((firstOrderKernel_size a p hp C hC hBound x (x-y) hNev).2 0).2
    have hG : ‖g' n y‖ ≤ SchwartzMap.seminorm ℝ 0 0 g + ‖c‖ := by
      change ‖g y - c • χn n y‖ ≤ _
      refine (norm_sub_le _ _).trans (add_le_add (SchwartzMap.norm_le_seminorm ℝ g y) ?_)
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hχNorm n y)
    rw [norm_mul]
    refine (mul_le_mul hK hG (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ ≤ (34*C*((1+δ⁻¹)^5 * ((1+‖x-y‖)^5)⁻¹)) *
          (SchwartzMap.seminorm ℝ 0 0 g + ‖c‖) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (inverse_fifth_le_shifted hδ hDist) (by positivity)) (by positivity)
      _ = _ := by unfold Ebound; ring
  have hConv (y : E) : Tendsto (fun n => K y * g' n y) atTop (𝓝 (K y * (g y-c))) := by
    apply tendsto_const_nhds.congr'
    obtain ⟨M,hM⟩ := exists_nat_ge ‖y‖
    filter_upwards [eventually_ge_atTop M] with n hn
    have hnn : (M : ℝ) ≤ ((n+N : ℕ) : ℝ) := by exact_mod_cast (hn.trans (Nat.le_add_right n N))
    have he : ‖y‖ ≤ s n := by unfold s; linarith
    simp only [g',sub_apply,smul_apply,smul_eq_mul,hPlateau n y he,mul_one]
  have hM (n : ℕ) : AEStronglyMeasurable (fun y => K y * g' n y) volume :=
    (firstOrderHighAction_offSupport ha (g' n) x (hxSupport n)).1.aestronglyMeasurable
  have hOut : Integrable (fun y => K y * (g y-c)) :=
    hBound₁.mono' (aestronglyMeasurable_of_tendsto_ae atTop hM (Eventually.of_forall hConv))
      (Eventually.of_forall fun y => le_of_tendsto (hConv y).norm (Eventually.of_forall fun n => hDom n y))
  have hIntegrals : Tendsto
      (fun n : ℕ => ∫ y : E, K y * g' n y) atTop (𝓝 (∫ y : E, K y * (g y-c))) :=
    tendsto_integral_of_dominated_convergence Ebound hM hBound₁
      (fun n => Eventually.of_forall (hDom n)) (Eventually.of_forall hConv)
  have hShift : Tendsto (fun n : ℕ => n+N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id
  have hConst : Tendsto (fun n : ℕ => firstOrderHighAction a (expandingInput χ (s n)) x)
      atTop (𝓝 (0 : ℂ)) :=
    (firstOrderHighAction_expandingInput_tendsto_zero a ha χ (fun _ => x)).comp hShift
  have hZero : Tendsto (fun n : ℕ => firstOrderHighAction a (χn n) x) atTop (𝓝 (0 : ℂ)) :=
    hConst.congr' (Eventually.of_forall fun n =>
      (congrArg (fun f : E → ℂ => firstOrderHighAction a f x) (hχn n)).symm)
  have hBase : Tendsto (fun _ : ℕ => firstOrderHighAction a g x)
      atTop (𝓝 (firstOrderHighAction a g x)) := tendsto_const_nhds
  have hCoef : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  have hSub : Tendsto (fun n : ℕ => firstOrderHighAction a g x - c * firstOrderHighAction a (χn n) x)
      atTop (𝓝 (firstOrderHighAction a g x)) := by
    simpa only [mul_zero, sub_zero] using hBase.sub (hCoef.mul hZero)
  have hFreq : Tendsto (fun n : ℕ => firstOrderHighAction a (g' n) x)
      atTop (𝓝 (firstOrderHighAction a g x)) :=
    hSub.congr' (Eventually.of_forall fun n => (firstOrderHighAction_sub_smul a ha x g (χn n) c).symm)
  refine ⟨hOut,tendsto_nhds_unique hFreq ?_⟩
  exact hIntegrals.congr' (Eventually.of_forall fun n =>
    (firstOrderHighAction_offSupport ha (g' n) x (hxSupport n)).2.symm)

end AnalysisFormalization.Analysis.FirstOrderDyadic
