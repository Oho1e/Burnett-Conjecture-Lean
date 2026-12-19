module

public import AnalysisFormalization.Analysis.AllScaleTransfer.EndpointAngularMultiplier
public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.MikhlinFinite
public import AnalysisFormalization.Analysis.SignedFourierWindow.FiniteLowWindow
public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.CMBilinearDualDensity

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

namespace AnalysisFormalization.A05

open AnalysisFormalization.Analysis.CenteredMaximal hiding Space
open AnalysisFormalization.Analysis.DyadicSquare hiding Space
open AnalysisFormalization.Analysis.ShiftedFourierWindow
open AnalysisFormalization.Analysis.SignedFourierWindow

open MeasureTheory Filter FourierTransform AnalysisFormalization.A02.FrequencySplit
  AnalysisFormalization.Fourier
open AnalysisFormalization.A02.FrequencySplit.CMBilinearDual (schwartz_toLp_denseRange)
open scoped FourierTransform ENNReal RealInnerProductSpace Topology

local instance : Fact (1 ≤ ENNReal.ofReal (3 : ℝ)) := ⟨by norm_num⟩

/-- Spatial kernel of the unmodulated endpoint window at scale `s`. -/
def endpointWindowKernel (a : SchwartzMap E ℂ) (s : ℝ) : E → ℂ :=
  shiftedSpatialKernel ((fourierCLE ℂ (SchwartzMap E ℂ)).symm a) s 0

theorem EndpointWindowLp3Aux.endpointWindowKernel_regular (a : SchwartzMap E ℂ) {s : ℝ} (hs : 0 < s) :
    let K := endpointWindowKernel a s
    Continuous K ∧ Integrable K ∧ MemLp K 2 volume ∧ ∃ D : ℝ, ∀ z, ‖K z‖ ≤ D := by
  let φ := (fourierCLE ℂ (SchwartzMap E ℂ)).symm a
  have singleton_kernel : finiteWindowKernel φ s 0 {0} (fun _ => 1) = endpointWindowKernel a s := by
    funext x
    simp [finiteWindowKernel, endpointWindowKernel, φ]
  rw [← singleton_kernel]
  exact finite_kernel_regular φ s hs 0 {0} (fun _ => 1)

open EndpointWindowLp3Aux

theorem EndpointWindowLp3Aux.endpoint_kernel_eLpNorm_bound (a : SchwartzMap E ℂ) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ (s : ℝ), 0 < s → ∀ (f : E → ℂ),
      MemLp f (ENNReal.ofReal 3) volume →
      eLpNorm (kernelApply (endpointWindowKernel a s) f) (ENNReal.ofReal 3) volume ≤
        B * eLpNorm f (ENNReal.ofReal 3) volume := by
  let φ := (fourierCLE ℂ (SchwartzMap E ℂ)).symm a
  obtain ⟨C, C_finite, majorant⟩ := shifted_schwartz_kernel_maximal φ
  have power_finite : maximalConstant 3 ^ (1/3 : ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) (maximalConstant_finite 3).ne
  refine ⟨C * maximalConstant 3 ^ (1/3 : ℝ), ENNReal.mul_lt_top C_finite power_finite, ?_⟩
  intro s hs f hf
  let u := hf.aestronglyMeasurable.mk f
  have hu : Measurable u := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have same_input : f =ᵐ[volume] u := hf.aestronglyMeasurable.ae_eq_mk
  let g (y : E) := ‖u y‖ₑ
  let K := endpointWindowKernel a s
  have same_output : kernelApply K f = kernelApply K u := by
    funext x
    exact integral_congr_ae (same_input.mono fun y hy => congrArg (fun v => K (x-y) * v) hy)
  have point (x : E) : ‖kernelApply K u x‖ₑ ≤ C * centeredMax g x := by
    apply (eNorm_integral_le_lintegral_eNorm _).trans
    have bound := majorant g hu.eNorm 0 x s hs
    simp only [norm_zero, add_zero, one_pow, ENNReal.ofReal_one, mul_one] at bound
    refine (lintegral_mono fun y => le_of_eq ?_).trans bound
    change ‖((s ^ 4)⁻¹ • φ (s⁻¹ • (x-y) + 0)) * u y‖ₑ =
      ENNReal.ofReal (‖φ (s⁻¹ • (x-y))‖ / s^4) * ‖u y‖ₑ
    rw [add_zero, ← ofReal_norm, norm_mul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hs.le _)), inv_mul_eq_div,
      ENNReal.ofReal_mul (by positivity), ofReal_norm]
  have measurable_output : AEStronglyMeasurable (kernelApply K u) volume :=
    (kernelApply_measurable_ae K (endpointWindowKernel_regular a hs).1 u
      hu.aestronglyMeasurable).aestronglyMeasurable
  have estimate := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (μ := (volume : Measure E))
    (f := kernelApply K u) (g := centeredMax g) (c := C) (ENNReal.ofReal 3) measurable_output
    (Eventually.of_forall point)
  rw [same_output, eLpNorm_congr_ae same_input]
  exact estimate.trans ((mul_le_mul_right (centeredMax_complex_Lp u hu 3 (by norm_num)) C).trans_eq
    (mul_assoc _ _ _).symm)

theorem EndpointWindowLp3Aux.endpointWindow_memLp (a : SchwartzMap E ℂ) {s : ℝ} (hs : 0 < s)
    (f : E → ℂ) (hf : MemLp f (ENNReal.ofReal 3) volume) :
    MemLp (kernelApply (endpointWindowKernel a s) f) (ENNReal.ofReal 3) volume := by
  obtain ⟨B, B_finite, estimate⟩ := endpoint_kernel_eLpNorm_bound a
  exact memLp_iff.mpr
    ((estimate s hs f hf).trans_lt (ENNReal.mul_lt_top B_finite hf.eLpNorm_lt_top))

def EndpointWindowLp3Aux.endpointWindowLinear (a : SchwartzMap E ℂ) {s : ℝ} (hs : 0 < s) :
    EndpointLp3 →ₗ[ℂ] EndpointLp3 where
  toFun f := (endpointWindow_memLp a hs f (Lp.memLp f)).toLp _
  map_add' f g := by
    let K := endpointWindowKernel a s
    obtain ⟨continuousK, integrableK, _, D, boundedK⟩ := endpointWindowKernel_regular a hs
    have integrand (v : EndpointLp3) (x : E) : Integrable (fun y => K (x-y) * v y) :=
      kernel_integrand_Lp K continuousK integrableK D boundedK 3 (by norm_num) v (Lp.memLp v) x
    change (endpointWindow_memLp a hs ((f+g : EndpointLp3) : E → ℂ) (Lp.memLp (f+g))).toLp _ =
      (endpointWindow_memLp a hs f (Lp.memLp f)).toLp _ + (endpointWindow_memLp a hs g (Lp.memLp g)).toLp _
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards with x
    change kernelApply K (⇑(f+g)) x = kernelApply K f x + kernelApply K g x
    unfold kernelApply
    rw [← integral_add (integrand f x) (integrand g x)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with y hy
    rw [hy, Pi.add_apply, mul_add]
  map_smul' c f := by
    let K := endpointWindowKernel a s
    change (endpointWindow_memLp a hs ((c • f : EndpointLp3) : E → ℂ) (Lp.memLp (c • f))).toLp _ =
      c • (endpointWindow_memLp a hs f (Lp.memLp f)).toLp _
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards with x
    change kernelApply K (⇑(c • f)) x = c * kernelApply K f x
    unfold kernelApply
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul]
    ring

/-- Bounded convolution by the endpoint window on complex L³. -/
def endpointWindowLp3 (a : SchwartzMap E ℂ) (s : ℝ) (hs : 0 < s) :
    EndpointLp3 →L[ℂ] EndpointLp3 := by
  let B := Classical.choose (endpoint_kernel_eLpNorm_bound a)
  have hB := Classical.choose_spec (endpoint_kernel_eLpNorm_bound a)
  refine (endpointWindowLinear a hs).mkContinuous B.toReal (fun f => ?_)
  have estimate := ENNReal.toReal_mono (ENNReal.mul_lt_top hB.1 (Lp.memLp f).eLpNorm_lt_top).ne
    (hB.2 s hs f (Lp.memLp f))
  change ‖(endpointWindow_memLp a hs f (Lp.memLp f)).toLp _‖ ≤ B.toReal * ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  simpa only [ENNReal.toReal_mul] using estimate

theorem endpointWindowLp3_ae (a : SchwartzMap E ℂ) (s : ℝ) (hs : 0 < s) (f : EndpointLp3) :
    (endpointWindowLp3 a s hs f : E → ℂ) =ᵐ[volume] kernelApply (endpointWindowKernel a s) f :=
  (endpointWindow_memLp a hs f (Lp.memLp f)).coeFn_toLp

theorem endpointWindowLp3_Schwartz (a f : SchwartzMap E ℂ) (s : ℝ) (hs : 0 < s) :
    (endpointWindowLp3 a s hs (f.toLp (ENNReal.ofReal 3) volume) : E → ℂ) =ᵐ[volume]
      shiftedWindowOperator a f s 0 := by
  refine (endpointWindowLp3_ae a s hs _).trans (Eventually.of_forall fun x => ?_)
  rw [shifted_window_physical a f s hs 0 x]
  exact integral_congr_ae ((f.coeFn_toLp (ENNReal.ofReal 3) volume).mono fun y hy =>
    congrArg (fun z => endpointWindowKernel a s (x-y) * z) hy)

theorem endpointWindowSymbol_eval (a : SchwartzMap E ℂ) {s : ℝ} (hs : 0 < s) (ξ : E) :
    rescaleSymbol (modulatedWindowSymbol a 0) s hs ξ = a (s • ξ) := by
  change Complex.exp ((↑(2*Real.pi*inner ℝ (s • ξ) (0:E)) : ℂ)*Complex.I) * a (s • ξ) = _
  simp

/-- On L² ∩ L³, real-space convolution agrees with the rescaled spectral window. -/
theorem endpointWindowLp3_intersection (a : SchwartzMap E ℂ) (hsupp : HasCompactSupport (a : E → ℂ))
    (s : ℝ) (hs : 0 < s) (f : E → ℂ) (h₂ : MemLp f 2 volume)
    (h₃ : MemLp f (ENNReal.ofReal 3) volume) :
    (endpointWindowLp3 a s hs (h₃.toLp f) : E → ℂ) =ᵐ[volume]
      (fourierMultiplier (rescaleSymbol (modulatedWindowSymbol a 0) s hs) (h₂.toLp f) : E → ℂ) := by
  classical
  let K := endpointWindowKernel a s
  let A := fourierMultiplier (rescaleSymbol (modulatedWindowSymbol a 0) s hs)
  obtain ⟨_, _, kernel_L2, _, _⟩ := endpointWindowKernel_regular a hs
  have dense := schwartz_toLp_denseRange (V := E) 2 (by norm_num)
  obtain ⟨v, in_range, converges⟩ := mem_closure_iff_seq_limit.mp (dense (h₂.toLp f))
  choose g represented using in_range
  have spectral_limit : Tendsto (fun n => A (v n)) atTop (𝓝 (A (h₂.toLp f))) :=
    A.continuous.continuousAt.tendsto.comp converges
  obtain ⟨ns, ns_mono, pointwise_limit⟩ :=
    (tendstoInMeasure_of_tendsto_Lp spectral_limit).exists_seq_tendsto_ae
  have agrees_on_tests : ∀ᵐ x ∂volume, ∀ n : ℕ, A (v n) x = kernelApply K (g n) x := by
    apply ae_all_iff.mpr
    intro n
    rw [← represented n]
    exact (shiftedWindow_L2_ae a hsupp (g n) s hs 0).trans
      (Eventually.of_forall fun x => shifted_window_physical a (g n) s hs 0 x)
  have agrees : (A (h₂.toLp f) : E → ℂ) =ᵐ[volume] kernelApply K f := by
    filter_upwards [pointwise_limit, agrees_on_tests] with x hlim htest
    obtain ⟨k, inner_formula⟩ := kernelApply_as_inner K kernel_L2 x
    have test_pairing (n : ℕ) : A (v n) x = inner ℂ k (v n) := by
      rw [htest n, ← represented n]
      exact inner_formula _ ((g n).memLp 2 volume)
    have convolution_limit : Tendsto (fun n => A (v (ns n)) x) atTop (𝓝 (kernelApply K f x)) := by
      simp_rw [test_pairing, inner_formula f h₂]
      exact tendsto_const_nhds.inner (converges.comp ns_mono.tendsto_atTop)
    exact tendsto_nhds_unique hlim convolution_limit
  have same_convolution : kernelApply K (h₃.toLp f) =ᵐ[volume] kernelApply K f :=
    Eventually.of_forall fun x => integral_congr_ae
      (h₃.coeFn_toLp.mono fun y hy => congrArg (fun z => K (x-y) * z) hy)
  exact (endpointWindowLp3_ae a s hs _).trans (same_convolution.trans agrees.symm)

end AnalysisFormalization.A05
