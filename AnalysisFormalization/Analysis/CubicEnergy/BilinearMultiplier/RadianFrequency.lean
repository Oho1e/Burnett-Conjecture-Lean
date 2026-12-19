module

public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.FourierConvention
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace AnalysisFormalization.A02.FrequencySplit
open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

abbrev tau : ℝ := 2 * Real.pi

private theorem tau_nonnegative : 0 ≤ tau :=
  mul_nonneg (by norm_num) Real.pi_pos.le

def radianFourier (f : E → ℂ) (ζ : E) : ℂ :=
  ∫ x, Complex.exp ((- (inner ℝ x ζ : ℝ) : ℂ) * Complex.I) * f x

theorem radianFourier_scaled (f : E → ℂ) (ν : E) :
    radianFourier f (tau • ν) = 𝓕 f ν := by
  rw [radianFourier, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  simp only [real_inner_smul_right, smul_eq_mul, neg_mul, tau,Complex.ofReal_neg]

def radianAction (b : E → ℝ) (v : SchwartzMap E ℂ) (x : E) : ℂ :=
  (tau^4)⁻¹ • ∫ ζ, Complex.exp ((inner ℝ ζ x : ℂ) * Complex.I) *
    ((b ζ : ℂ) * radianFourier v ζ)

theorem radianAction_eq_orderOne (b : E → ℝ) (v : SchwartzMap E ℂ) (x : E) :
    radianAction b v x = orderOneAction (fun ν => b (tau • ν)) v x := by
  let kernel (ζ : E) :=
    Complex.exp ((inner ℝ ζ x : ℂ) * Complex.I) * ((b ζ : ℂ) * radianFourier v ζ)
  calc
    _ = ∫ ν : E, kernel (tau • ν) := by
      have dimE : Module.finrank ℝ E = 4 := finrank_euclideanSpace_fin
      change (tau ^ 4)⁻¹ • (∫ ζ, kernel ζ) = _
      symm
      simpa only [dimE] using
        Measure.integral_comp_smul_of_nonneg (volume : Measure E) kernel tau (hR := tau_nonnegative)
    _ = _ := by
      rw [orderOneAction, Real.fourierInv_eq']
      refine integral_congr_ae (Filter.Eventually.of_forall fun ν => ?_)
      simp only [kernel, real_inner_smul_left, radianFourier_scaled, smul_eq_mul, tau]

def radianWeight (a : Joint → ℝ) (f v w : SchwartzMap E ℂ) (p : Joint) : ℂ :=
  (a p : ℂ) * radianFourier f p.1 * radianFourier v p.2 * radianFourier w (-(p.1+p.2))

theorem jointVolume_haar : (volume : Measure Joint).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod E E]
  infer_instance


theorem radianWeight_integral (a : Joint → ℝ) (f v w : SchwartzMap E ℂ) :
    (tau^8)⁻¹ • (∫ p, radianWeight a f v w p) =
      ∫ p, bilinearFourierWeight (fun q => a (tau • q)) f v w p := by
  let := jointVolume_haar
  calc
    _ = ∫ p : Joint, radianWeight a f v w (tau • p) := by
      have dimE : Module.finrank ℝ E = 4 := finrank_euclideanSpace_fin
      have dimJoint : Module.finrank ℝ Joint = 8 := by rw [Module.finrank_prod, dimE]
      symm
      simpa only [dimJoint] using Measure.integral_comp_smul_of_nonneg (volume : Measure Joint)
        (radianWeight a f v w) tau (hR := tau_nonnegative)
    _ = _ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp only [radianWeight, bilinearFourierWeight, Prod.smul_fst, Prod.smul_snd,
        ← smul_add, ← smul_neg, radianFourier_scaled]

end AnalysisFormalization.A02.FrequencySplit
