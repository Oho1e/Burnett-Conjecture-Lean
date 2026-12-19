module

public import AnalysisFormalization.Analysis.AllScaleTransfer.EndpointAngularModeJets
public import AnalysisFormalization.Analysis.CubicEnergy.CompleteEnergy.QuantitativeMikhlinApplications

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace AnalysisFormalization.A05

open MeasureTheory Filter AnalysisFormalization.Fourier AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.Microlocal.AngularCommutator
open AnalysisFormalization.A03 (spatialLatticeWeight spatialModePhase)
open scoped ContDiff FourierTransform ENNReal RealInnerProductSpace

local instance : Fact (1 ≤ ENNReal.ofReal (3 : ℝ)) := ⟨by norm_num⟩

abbrev EndpointLp3 := Lp ℂ (ENNReal.ofReal 3) (volume : Measure E)

def endpointModeBoundedSymbol (P : ℝ) (a : FourierMode) : BoundedSymbol E where
  toFun := endpointModeSymbol P a
  measurable := by
    have direction : Measurable endpointDirection := by unfold endpointDirection; fun_prop
    have phase : Continuous (spatialModePhase P a : E → ℝ) := by unfold spatialModePhase; fun_prop
    have exponential : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) := by fun_prop
    exact (exponential.measurable.comp (phase.measurable.comp direction)).aestronglyMeasurable
  bound := 1
  bound_nonneg := zero_le_one
  norm_le := fun ξ => (endpointModeSymbol_norm P a ξ).le

private theorem endpointModeSymbol_eq_trig (P : ℝ) (a : FourierMode) (ξ : E) :
    endpointModeSymbol P a ξ =
      (Real.cos (endpointModePhase P a ξ) : ℂ) + Complex.I * (Real.sin (endpointModePhase P a ξ) : ℂ) := by
  rw [endpointModeSymbol, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-- Radian Fourier action of the complex angular exponential. -/
def endpointModeRadianAction (P : ℝ) (a : FourierMode) (f : SchwartzMap E ℂ) (x : E) : ℂ :=
  (tau ^ 4)⁻¹ • ∫ ξ, Complex.exp ((inner ℝ ξ x : ℂ) * Complex.I) *
    (endpointModeSymbol P a ξ * radianFourier f ξ)

private theorem endpointModeRadianAction_eq_inverse (P : ℝ) (a : FourierMode)
    (f : SchwartzMap E ℂ) (x : E) :
    endpointModeRadianAction P a f x =
      𝓕⁻ (fun ξ => endpointModeSymbol P a ξ * 𝓕 (f : E → ℂ) ξ) x := by
  let integrand (ξ : E) := Complex.exp ((inner ℝ ξ x : ℂ) * Complex.I) *
    (endpointModeSymbol P a ξ * radianFourier f ξ)
  have tau_pos : 0 < tau := mul_pos (by norm_num) Real.pi_pos
  have scale := Measure.integral_comp_smul_of_nonneg (volume : Measure E) integrand tau (hR := tau_pos.le)
  rw [show Module.finrank ℝ E = 4 from finrank_euclideanSpace_fin] at scale
  unfold endpointModeRadianAction
  rw [← scale, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [integrand, real_inner_smul_left, radianFourier_scaled, smul_eq_mul,
    endpointModeSymbol_pos_smul P a tau tau_pos ξ, tau]

theorem endpointMode_fourierMultiplier_Schwartz (P : ℝ) (a : FourierMode) (f : SchwartzMap E ℂ) :
    (fourierMultiplier (endpointModeBoundedSymbol P a) (f.toLp 2 volume) : E → ℂ)
      =ᵐ[volume] endpointModeRadianAction P a f := by
  let M := endpointModeBoundedSymbol P a
  let F : SchwartzMap E ℂ := 𝓕 f
  let G (ξ : E) := M ξ * F ξ
  have integrable : Integrable G := F.integrable.bdd_mul M.measurable (Eventually.of_forall M.norm_le)
  let L2product := symbolL2 M (fourierL2Equiv (f.toLp 2 volume))
  have agrees : (L2product : E → ℂ) =ᵐ[volume] G := by
    filter_upwards [symbolL2_ae M (fourierL2Equiv (f.toLp 2 volume)), fourierL2Equiv_schwartz_ae f]
      with ξ prod_eq transform_eq
    change L2product ξ = M ξ * F ξ
    rw [prod_eq, transform_eq]
    rfl
  have G_mem : MemLp G 2 volume := (Lp.memLp L2product).ae_eq agrees
  have product_eq : L2product = G_mem.toLp G := Lp.ext (agrees.trans G_mem.coeFn_toLp.symm)
  change (fourierMultiplier M (f.toLp 2 volume) : E → ℂ) =ᵐ[volume] _
  rw [fourierMultiplier_apply, show symbolL2 M (fourierL2Equiv (f.toLp 2 volume)) = G_mem.toLp G from product_eq]
  refine (fourierL2Equiv_symm_eq_inverse_ae_of_integrable G integrable G_mem).trans
    (Eventually.of_forall fun x => ?_)
  rw [endpointModeRadianAction_eq_inverse]
  rfl

private theorem endpointMode_fourierMultiplier_split (P : ℝ) (a : FourierMode)
    (Mc Ms : BoundedSymbol E)
    (hc : ∀ ξ, Mc ξ = (Real.cos (endpointModePhase P a ξ) : ℂ))
    (hs : ∀ ξ, Ms ξ = (Real.sin (endpointModePhase P a ξ) : ℂ)) (f : ComplexL2 E) :
    fourierMultiplier (endpointModeBoundedSymbol P a) f =
      fourierMultiplier Mc f + Complex.I • fourierMultiplier Ms f := by
  apply fourierL2Equiv.injective
  rw [map_add, map_smul, fourier_fourierMultiplier, fourier_fourierMultiplier, fourier_fourierMultiplier]
  let F := fourierL2Equiv f
  let M := endpointModeBoundedSymbol P a
  apply Lp.ext
  filter_upwards [symbolL2_ae M F, symbolL2_ae Mc F, symbolL2_ae Ms F,
    Lp.coeFn_add (symbolL2 Mc F) (Complex.I • symbolL2 Ms F),
    Lp.coeFn_smul Complex.I (symbolL2 Ms F)] with ξ mode cos sin add smul
  change symbolL2 M F ξ = (symbolL2 Mc F + Complex.I • symbolL2 Ms F) ξ
  rw [mode, add, Pi.add_apply, cos, smul, Pi.smul_apply, sin, hc, hs]
  change endpointModeSymbol P a ξ * F ξ =
    (Real.cos (endpointModePhase P a ξ) : ℂ) * F ξ +
      Complex.I * ((Real.sin (endpointModePhase P a ξ) : ℂ) * F ξ)
  rw [endpointModeSymbol_eq_trig]
  ring

/-- The full complex L³ angular-mode operator has sixth-power lattice
growth and agrees with the L² and radian actions. -/
theorem exists_endpointMode_L3_bound (P : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : FourierMode,
      ∃ R : EndpointLp3 →L[ℂ] EndpointLp3,
        (∀ f, ‖R f‖ ≤ C * spatialLatticeWeight a ^ 6 * ‖f‖) ∧
        (∀ (f : E → ℂ) (hf : MemLp f 2 volume) (h3 : MemLp f (ENNReal.ofReal 3) volume),
          (R (h3.toLp f) : E → ℂ) =ᵐ[volume]
            (fourierMultiplier (endpointModeBoundedSymbol P a) (hf.toLp f) : E → ℂ)) ∧
        ∀ f : SchwartzMap E ℂ,
          (R (f.toLp (ENNReal.ofReal 3) volume) : E → ℂ) =ᵐ[volume] endpointModeRadianAction P a f := by
  obtain ⟨C, C_nonneg, extend⟩ := homogeneous_multiplier_all_Lp_sphere_bound 3 (by norm_num)
  obtain ⟨D, D_nonneg, jets⟩ := exists_endpoint_trig_sphere_jets P
  refine ⟨2 * C * D, by positivity, fun a => ?_⟩
  let B := D * spatialLatticeWeight a ^ 6
  have B_nonneg : 0 ≤ B := by unfold B; positivity
  have phase := endpointModePhase_contDiffOn P a
  have homogeneous (T : ℝ → ℝ) (t : ℝ) (ht : 0 < t) (ξ : E) :
      (T ∘ endpointModePhase P a) (t • ξ) = (T ∘ endpointModePhase P a) ξ :=
    congrArg T (endpointModePhase_pos_smul P a t ht ξ)
  obtain ⟨Mc, Rc, symbol_c, bound_c, agree_c, _⟩ :=
    extend (Real.cos ∘ endpointModePhase P a) (Real.contDiff_cos.comp_contDiffOn phase)
      (homogeneous Real.cos) B B_nonneg fun n hn ξ hξ => (jets a n hn ξ hξ).1
  obtain ⟨Ms, Rs, symbol_s, bound_s, agree_s, _⟩ :=
    extend (Real.sin ∘ endpointModePhase P a) (Real.contDiff_sin.comp_contDiffOn phase)
      (homogeneous Real.sin) B B_nonneg fun n hn ξ hξ => (jets a n hn ξ hξ).2
  let R : EndpointLp3 →L[ℂ] EndpointLp3 := Rc + Complex.I • Rs
  have normR (f : EndpointLp3) : ‖R f‖ ≤ 2 * C * D * spatialLatticeWeight a ^ 6 * ‖f‖ := by
    change ‖Rc f + Complex.I • Rs f‖ ≤ _
    calc
      _ ≤ ‖Rc f‖ + ‖Complex.I • Rs f‖ := norm_add_le (Rc f) (Complex.I • Rs f)
      _ = ‖Rc f‖ + ‖Rs f‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      _ ≤ C * B * ‖f‖ + C * B * ‖f‖ := add_le_add (bound_c f) (bound_s f)
      _ = _ := by unfold B; ring
  have agrees (f : E → ℂ) (hf : MemLp f 2 volume) (h3 : MemLp f (ENNReal.ofReal 3) volume) :
      (R (h3.toLp f) : E → ℂ) =ᵐ[volume]
        (fourierMultiplier (endpointModeBoundedSymbol P a) (hf.toLp f) : E → ℂ) := by
    rw [endpointMode_fourierMultiplier_split P a Mc Ms (fun ξ => symbol_c ξ) (fun ξ => symbol_s ξ)]
    let Fc := fourierMultiplier Mc (hf.toLp f)
    let Fs := fourierMultiplier Ms (hf.toLp f)
    change ((Rc (h3.toLp f) + Complex.I • Rs (h3.toLp f) : EndpointLp3) : E → ℂ) =ᵐ[volume]
      ((Fc + Complex.I • Fs : ComplexL2 E) : E → ℂ)
    filter_upwards [agree_c f hf h3, agree_s f hf h3,
      Lp.coeFn_add (Rc (h3.toLp f)) (Complex.I • Rs (h3.toLp f)), Lp.coeFn_smul Complex.I (Rs (h3.toLp f)),
      Lp.coeFn_add Fc (Complex.I • Fs), Lp.coeFn_smul Complex.I Fs] with x xc xs xa xm ya ym
    rw [xa, ya, Pi.add_apply, Pi.add_apply, xm, ym, Pi.smul_apply, Pi.smul_apply, xc, xs]
  refine ⟨R, normR, agrees, fun f => ?_⟩
  simpa only [SchwartzMap.toLp] using
    (agrees f (f.memLp 2 volume) (f.memLp (ENNReal.ofReal 3) volume)).trans
      (endpointMode_fourierMultiplier_Schwartz P a f)

end AnalysisFormalization.A05
