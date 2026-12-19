module

public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualLowEndpointParaproductLp3
public import AnalysisFormalization.Analysis.AllScaleTransfer.RadianTrilinearChange

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4200000

noncomputable section

namespace AnalysisFormalization.A05

open AnalysisFormalization.Analysis.DyadicSquare hiding Space
open AnalysisFormalization.Analysis.SignedFourierWindow
open MeasureTheory Filter AnalysisFormalization.Fourier AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.Microlocal.AngularCommutator
open AnalysisFormalization.Analysis.CapFourier (radianTrilinearForm radianTrilinearWeight radialLowCutoff
  radialAnnularCutoff thickProductCutoff radialBallBump)
open AnalysisFormalization.A03 (spatialModePhase)
open scoped ENNReal RealInnerProductSpace FourierTransform

local instance : Fact (1 ≤ ENNReal.ofReal (3 : ℝ)) := ⟨by norm_num⟩

theorem endpointModeSymbol_measurable (P : ℝ) (a : FourierMode) :
    Measurable (endpointModeSymbol P a) := by
  have direction : Measurable endpointDirection := by unfold endpointDirection; fun_prop
  have phase : Continuous (spatialModePhase P a : E → ℝ) := by unfold spatialModePhase; fun_prop
  have exponential : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) := by fun_prop
  exact exponential.measurable.comp (phase.measurable.comp direction)

private def angularWindowSpectrum (P : ℝ) (a : FourierMode)
    (b f : SchwartzMap E ℂ) (s : ℝ) (ξ : E) : ℂ :=
  b (s • ξ) * endpointModeSymbol P a ξ * 𝓕 (f : E → ℂ) ξ

private theorem angularWindowSpectrum_measurable (P : ℝ) (a : FourierMode)
    (b f : SchwartzMap E ℂ) (s : ℝ) : Measurable (angularWindowSpectrum P a b f s) := by
  have window : Continuous (fun ξ : E => b (s • ξ)) := b.continuous.comp (continuous_const_smul _)
  exact (window.measurable.mul (endpointModeSymbol_measurable P a)).mul
    (𝓕 f : SchwartzMap E ℂ).continuous.measurable

private theorem angularWindowSpectrum_integrable (P : ℝ) (a : FourierMode)
    (b f : SchwartzMap E ℂ) (s : ℝ) : Integrable (angularWindowSpectrum P a b f s) := by
  have window : Continuous (fun ξ : E => b (s • ξ)) := b.continuous.comp (continuous_const_smul _)
  refine (𝓕 f : SchwartzMap E ℂ).integrable.bdd_mul (c := SchwartzMap.seminorm ℝ 0 0 b)
    (window.measurable.mul (endpointModeSymbol_measurable P a)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, endpointModeSymbol_norm, mul_one]
  exact b.norm_le_seminorm ℝ _

private theorem angularWindowLp3_eq_inverse (P : ℝ) (a : FourierMode)
    (b : SchwartzMap E ℂ) (hb : HasCompactSupport (b : E → ℂ)) (s : ℝ) (hs : 0 < s)
    (f : SchwartzMap E ℂ) (F : EndpointLp3)
    (hF : (F : E → ℂ) =ᵐ[volume]
      (fourierMultiplier (endpointModeBoundedSymbol P a) (f.toLp 2 volume) : E → ℂ)) :
    (endpointWindowLp3 b s hs F : E → ℂ) =ᵐ[volume] 𝓕⁻ (angularWindowSpectrum P a b f s) := by
  let M := endpointModeBoundedSymbol P a
  let B := rescaleSymbol (modulatedWindowSymbol b 0) s hs
  let X := fourierMultiplier M (f.toLp 2 volume)
  have square_integrable : MemLp (F : E → ℂ) 2 volume := (Lp.memLp X).ae_eq hF.symm
  have input_eq : square_integrable.toLp (F : E → ℂ) = X :=
    Lp.ext (square_integrable.coeFn_toLp.trans hF)
  have window_eq := endpointWindowLp3_intersection b hb s hs (F : E → ℂ) square_integrable (Lp.memLp F)
  rw [Lp.toLp_coeFn, input_eq] at window_eq
  let Y := symbolL2 B (fourierL2Equiv X)
  have spectrum_eq : (Y : E → ℂ) =ᵐ[volume] angularWindowSpectrum P a b f s := by
    have angular_eq : fourierL2Equiv X = symbolL2 M (fourierL2Equiv (f.toLp 2 volume)) :=
      fourier_fourierMultiplier M _
    unfold Y
    rw [angular_eq]
    filter_upwards [symbolL2_ae B (symbolL2 M (fourierL2Equiv (f.toLp 2 volume))),
      symbolL2_ae M (fourierL2Equiv (f.toLp 2 volume)), fourierL2Equiv_schwartz_ae f]
      with ξ hB hM hf
    rw [hB, hM, hf]
    change rescaleSymbol (modulatedWindowSymbol b 0) s hs ξ * (endpointModeSymbol P a ξ * _) = _
    rw [endpointWindowSymbol_eval, angularWindowSpectrum, mul_assoc]
  have spectrum_mem := (Lp.memLp Y).ae_eq spectrum_eq
  have Y_eq : Y = spectrum_mem.toLp (angularWindowSpectrum P a b f s) :=
    Lp.ext (spectrum_eq.trans spectrum_mem.coeFn_toLp.symm)
  refine window_eq.trans ?_
  change (fourierL2Equiv.symm Y : E → ℂ) =ᵐ[volume] _
  rw [Y_eq]
  exact fourierL2Equiv_symm_eq_inverse_ae_of_integrable _
    (angularWindowSpectrum_integrable P a b f s) spectrum_mem

private def inversionPhase (r : ℝ) : ℂ := Complex.exp ((↑(tau * r) : ℂ) * Complex.I)

private theorem inversionPhase_norm (r : ℝ) : ‖inversionPhase r‖ = 1 := by
  simp [inversionPhase, Complex.norm_exp]

private theorem inversionPhase_add (r s : ℝ) :
    inversionPhase (r + s) = inversionPhase r * inversionPhase s := by
  unfold inversionPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Integrable spectra suffice for the first two inverses paired against a Schwartz function. -/
private theorem inverse_spectra_product_integral (F G : E → ℂ) (mF : Measurable F) (mG : Measurable G)
    (hF : Integrable F) (hG : Integrable G) (H : SchwartzMap E ℂ) :
    (∫ x, 𝓕⁻ F x * 𝓕⁻ G x * H x) =
      ∫ p : Joint, F p.1 * G p.2 * 𝓕 (H : E → ℂ) (-(p.1+p.2)) := by
  let U (p : Joint) := F p.1 * G p.2
  let phase (x : E) (p : Joint) := inversionPhase (inner ℝ p.1 x + inner ℝ p.2 x)
  let integrand (x : E) (p : Joint) := U p * (phase x p * H x)
  have intU : Integrable U := by rw [Measure.volume_eq_prod E E]; exact hF.mul_prod hG
  have mU : Measurable U := (mF.comp measurable_fst).mul (mG.comp measurable_snd)
  have absolute : Integrable (Function.uncurry integrand) ((volume : Measure E).prod volume) := by
    have mPhase : Measurable (fun z : E × Joint => phase z.1 z.2) := by
      unfold phase inversionPhase
      fun_prop
    have mH : Measurable (fun z : E × Joint => H z.1) := H.continuous.measurable.comp measurable_fst
    refine (H.integrable.norm.mul_prod intU.norm).mono'
      (((mU.comp measurable_snd).mul (mPhase.mul mH)).aestronglyMeasurable) ?_
    filter_upwards with z
    change ‖U z.2 * (phase z.1 z.2 * H z.1)‖ ≤ ‖H z.1‖ * ‖U z.2‖
    simp only [phase, norm_mul, inversionPhase_norm, one_mul]
    exact le_of_eq (mul_comm _ _)
  have physical (x : E) : 𝓕⁻ F x * 𝓕⁻ G x * H x = ∫ p, integrand x p := by
    rw [Real.fourierInv_eq', Real.fourierInv_eq']
    change ((∫ ξ, inversionPhase (inner ℝ ξ x) * F ξ) *
      (∫ η, inversionPhase (inner ℝ η x) * G η)) * H x = _
    rw [← integral_prod_mul (fun ξ => inversionPhase (inner ℝ ξ x) * F ξ)
      (fun η => inversionPhase (inner ℝ η x) * G η), ← integral_mul_const, ← Measure.volume_eq_prod E E]
    apply integral_congr_ae
    filter_upwards with p
    simp only [integrand, U, phase, inversionPhase_add]
    ring
  have theta (p : Joint) :
      (∫ x, phase x p * H x) = 𝓕 (H : E → ℂ) (-(p.1+p.2)) := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with x
    simp only [phase, inversionPhase, inner_neg_right, inner_add_right, real_inner_comm x p.1,
      real_inner_comm x p.2, smul_eq_mul, neg_mul, mul_neg, neg_neg]
  simp_rw [physical]
  rw [integral_integral_swap absolute]
  apply integral_congr_ae
  filter_upwards with p
  change (∫ x, U p * (phase x p * H x)) = _
  rw [integral_const_mul, theta]

private theorem radianForm_eq_cycles (m : Joint → ℂ) (f g w : SchwartzMap E ℂ) :
    radianTrilinearForm m f g w =
      ∫ p : Joint, m (tau • p) * (𝓕 (f : E → ℂ) p.1 * 𝓕 (g : E → ℂ) p.2) *
        𝓕 (w : E → ℂ) (-(p.1+p.2)) := by
  let := jointVolume_haar
  have dimE : Module.finrank ℝ E = 4 := finrank_euclideanSpace_fin
  have dimJoint : Module.finrank ℝ Joint = 8 := by rw [Module.finrank_prod, dimE]
  have substitution := Measure.integral_comp_smul_of_nonneg (volume : Measure Joint)
    (radianTrilinearWeight m f g w) tau (hR := (mul_pos (by norm_num) Real.pi_pos).le)
  rw [dimJoint] at substitution
  rw [radianTrilinearForm, ← substitution]
  apply integral_congr_ae
  filter_upwards with p
  simp only [radianTrilinearWeight, radianWeight, Complex.ofReal_one, one_mul, Prod.smul_fst,
    Prod.smul_snd, ← smul_add, ← smul_neg, radianFourier_scaled, mul_assoc]

/-- The thick radial window uses the third frequency determined by the first two. -/
def lowEndpointRadianWindows (gap : ℕ) (j : ℤ) (p : Joint) : ℂ :=
  (radialLowCutoff ((2 : ℝ)^j / (2 : ℝ)^gap) p.1 : ℂ) *
    (radialAnnularCutoff ((2 : ℝ)^j) p.2 : ℂ) *
    (thickProductCutoff ((2 : ℝ)^j) (-(p.1+p.2)) : ℂ)

theorem lowEndpointRadianWindows_eq_profiles (gap : ℕ) (j : ℤ) (p : Joint) :
    lowEndpointRadianWindows gap j p =
      endpointLowProfile (((2 : ℝ)^gap * endpointScale j) • (tau⁻¹ • p.1)) *
        endpointHighProfile (endpointScale j • (tau⁻¹ • p.2)) *
        endpointThickProfile (endpointScale j • (tau⁻¹ • (-(p.1+p.2)))) := by
  let r := (2 : ℝ)^j
  have low_scale : tau * (r / (2 : ℝ)^gap)⁻¹ = (2 : ℝ)^gap * endpointScale j := by
    rw [inv_div, div_eq_mul_inv, endpointScale, zpow_neg]
    dsimp only [r]
    ring
  have high_scale : tau * r⁻¹ = endpointScale j := by
    simp only [endpointScale, r, zpow_neg, mul_comm]
  have low := (endpoint_profiles_at_radian_frequency r gap p.1).1
  have high := (endpoint_profiles_at_radian_frequency r gap p.2).2.1
  have thick := (endpoint_profiles_at_radian_frequency r gap (-(p.1+p.2))).2.2
  rw [low_scale] at low
  rw [high_scale] at high thick
  rw [low, high, thick]
  rfl

def angularLowEndpointModeSymbol (P : ℝ) (ab : FourierModePair) (gap : ℕ) (j : ℤ) (p : Joint) : ℂ :=
  endpointModeSymbol P ab.1 p.1 * endpointModeSymbol P ab.2 p.2 * lowEndpointRadianWindows gap j p

private theorem angularLowEndpoint_mode_term (P : ℝ) (ab : FourierModePair) (gap : ℕ) (j : ℤ)
    (f g w : SchwartzMap E ℂ) (F G : EndpointLp3)
    (hF : (F : E → ℂ) =ᵐ[volume]
      (fourierMultiplier (endpointModeBoundedSymbol P ab.1) (f.toLp 2 volume) : E → ℂ))
    (hG : (G : E → ℂ) =ᵐ[volume]
      (fourierMultiplier (endpointModeBoundedSymbol P ab.2) (g.toLp 2 volume) : E → ℂ)) :
    (∫ x, endpointLowWindowLp3 gap j F x * endpointHighWindowLp3 j G x *
      endpointThickWindowLp3 j (w.toLp (ENNReal.ofReal 3) volume) x) =
      radianTrilinearForm (angularLowEndpointModeSymbol P ab gap j) f g w := by
  let s := (2 : ℝ)^gap * endpointScale j
  let t := endpointScale j
  have tau_pos : 0 < tau := mul_pos (by norm_num) Real.pi_pos
  have t_pos : 0 < t := mul_pos (by positivity) tau_pos
  have s_pos : 0 < s := mul_pos (by positivity) t_pos
  have compactLow : HasCompactSupport (endpointLowProfile : E → ℂ) :=
    radialBallBump.hasCompactSupport.comp_left Complex.ofReal_zero
  let U := angularWindowSpectrum P ab.1 endpointLowProfile f s
  let V := angularWindowSpectrum P ab.2 endpointHighProfile g t
  let H := windowTest endpointThickProfile w t
  have low : (endpointLowWindowLp3 gap j F : E → ℂ) =ᵐ[volume] 𝓕⁻ U :=
    angularWindowLp3_eq_inverse P ab.1 endpointLowProfile compactLow s s_pos f F hF
  have high : (endpointHighWindowLp3 j G : E → ℂ) =ᵐ[volume] 𝓕⁻ V :=
    angularWindowLp3_eq_inverse P ab.2 endpointHighProfile endpointHighProfile_properties.2.1 t t_pos g G hG
  have thick :
      (endpointThickWindowLp3 j (w.toLp (ENNReal.ofReal 3) volume) : E → ℂ) =ᵐ[volume] (H : E → ℂ) := by
    refine (endpointWindowLp3_Schwartz endpointThickProfile w t t_pos).trans (Eventually.of_forall fun x => ?_)
    simpa only [H, neg_zero, zero_div, smul_zero, sub_zero] using
      (windowTest_translate endpointThickProfile w t 0 t_pos x (0 : E)).symm
  have physical_eq : (∫ x, endpointLowWindowLp3 gap j F x * endpointHighWindowLp3 j G x *
      endpointThickWindowLp3 j (w.toLp (ENNReal.ofReal 3) volume) x) =
      ∫ x, 𝓕⁻ U x * 𝓕⁻ V x * H x := by
    apply integral_congr_ae
    filter_upwards [low, high, thick] with x hx hy hz
    rw [hx, hy, hz]
  rw [physical_eq, inverse_spectra_product_integral U V (angularWindowSpectrum_measurable ..)
    (angularWindowSpectrum_measurable ..) (angularWindowSpectrum_integrable ..)
    (angularWindowSpectrum_integrable ..) H, radianForm_eq_cycles]
  apply integral_congr_ae
  filter_upwards with p
  rw [show 𝓕 (H : E → ℂ) (-(p.1+p.2)) =
    𝓕 (w : E → ℂ) (-(p.1+p.2)) * endpointThickProfile (t • (-(p.1+p.2))) from
      windowTest_fourier endpointThickProfile w t _]
  simp only [U, V, angularWindowSpectrum, angularLowEndpointModeSymbol, lowEndpointRadianWindows_eq_profiles,
    Prod.smul_fst, Prod.smul_snd, endpointModeSymbol_pos_smul P _ tau tau_pos,
    smul_smul, inv_mul_cancel₀ tau_pos.ne', mul_one, ← smul_add, ← smul_neg]
  dsimp only [s,t]
  ring

/-- At each integer scale the spatial pairing equals the signed-frequency integral. -/
theorem lowEndpointParaproductLp3_mode_radian (P : ℝ) (ab : FourierModePair) (gap : ℕ)
    {n : ℕ} (j : Fin n ↪ ℤ) (f g w : SchwartzMap E ℂ) (F G : EndpointLp3)
    (hF : (F : E → ℂ) =ᵐ[volume]
      (fourierMultiplier (endpointModeBoundedSymbol P ab.1) (f.toLp 2 volume) : E → ℂ))
    (hG : (G : E → ℂ) =ᵐ[volume]
      (fourierMultiplier (endpointModeBoundedSymbol P ab.2) (g.toLp 2 volume) : E → ℂ)) :
    lowEndpointParaproductLp3 gap j F G (w.toLp (ENNReal.ofReal 3) volume) =
      ∑ i : Fin n, radianTrilinearForm (angularLowEndpointModeSymbol P ab gap (j i)) f g w := by
  rw [(lowEndpointParaproductLp3_eq_integral gap j _ _ _).2]
  exact Finset.sum_congr rfl (fun i _ => angularLowEndpoint_mode_term P ab gap (j i) f g w F G hF hG)

end AnalysisFormalization.A05
