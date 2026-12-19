module

public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.MikhlinApplications
public import AnalysisFormalization.Analysis.H1FourierEnergy

@[expose] public section

/-! # Coordinate and radial derivatives in the radian Fourier convention -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Analysis.HminusWeightedDual (fourier_pderiv)
open MeasureTheory Finset FourierTransform LineDeriv
open scoped FourierTransform RealInnerProductSpace

def mikhlinDerivative (j : Index) (f : SchwartzMap E ℂ) : SchwartzMap E ℂ :=
  (-Complex.I) • (∂_{EuclideanSpace.single j (1 : ℝ)} f : SchwartzMap E ℂ)

theorem mikhlinDerivative_fourier (j : Index) (f : SchwartzMap E ℂ) (ξ : E) :
    𝓕 (mikhlinDerivative j f : E → ℂ) ξ = (tau * ξ j : ℝ) * 𝓕 (f : E → ℂ) ξ := by
  let v : E := EuclideanSpace.single j (1 : ℝ)
  let g := (∂_{v} f : SchwartzMap E ℂ)
  have linearity : 𝓕 (mikhlinDerivative j f : E → ℂ) ξ = -Complex.I * 𝓕 (g : E → ℂ) ξ :=
    congrArg (fun u : SchwartzMap E ℂ => u ξ) ((fourierCLE ℂ (SchwartzMap E ℂ)).map_smul (-Complex.I) g)
  rw [linearity, show 𝓕 (g : E → ℂ) ξ = _ from fourier_pderiv f v ξ]
  simp only [v, EuclideanSpace.inner_single_right, one_mul, conj_trivial, Complex.ofReal_mul, tau]
  ring_nf
  simp [Complex.I_sq]

private theorem riesz_sum (ξ : E) : ∑ j, mikhlinRiesz j ξ * ξ j = ‖ξ‖ := by
  have norm_sq : ∑ j, (ξ j) ^ 2 = ‖ξ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
  have term (j : Index) : mikhlinRiesz j ξ * ξ j = (ξ j) ^ 2 / ‖ξ‖ := by
    unfold mikhlinRiesz
    ring
  simp_rw [term]
  rw [← Finset.sum_div, norm_sq]
  by_cases hz : ξ = 0
  · simp [hz]
  · field_simp [norm_ne_zero_iff.mpr hz]

/-- The radial multiplier is the sum of the real Riesz symbols applied to the coordinate derivatives. -/
theorem mikhlin_radial_derivative_identity (f : SchwartzMap E ℂ) :
    radianAction (fun ξ => ‖ξ‖) f = ∑ j, radianAction (mikhlinRiesz j) (mikhlinDerivative j f) := by
  funext x
  let w (ξ : E) := Complex.exp ((↑(2 * Real.pi * inner ℝ ξ x) : ℂ) * Complex.I)
  let G (j : Index) (ξ : E) := (mikhlinRiesz j ξ : ℂ) * 𝓕 (mikhlinDerivative j f : E → ℂ) ξ
  have norm_w (ξ : E) : ‖w ξ‖ = 1 := by simp [w, Complex.norm_exp]
  have continuous_w : Continuous w := by
    dsimp only [w]
    fun_prop
  have integrable (j : Index) : Integrable (fun ξ => w ξ * G j ξ) := by
    obtain ⟨M, symbol⟩ := mikhlin_bounded_symbol _ (mikhlinRiesz_regular j).1 (mikhlinRiesz_regular j).2
    let g := fourierCLE ℂ (SchwartzMap E ℂ) (mikhlinDerivative j f)
    have ig : Integrable (fun ξ => M ξ * g ξ) :=
      g.integrable.bdd_mul M.measurable (Filter.Eventually.of_forall M.norm_le)
    have spectrum : G j = fun ξ => M ξ * g ξ := by
      funext ξ
      rw [symbol]
      rfl
    rw [spectrum]
    exact ig.bdd_mul continuous_w.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => (norm_w ξ).le)
  have riesz_integral (j : Index) : radianAction (mikhlinRiesz j) (mikhlinDerivative j f) x =
      ∫ ξ, w ξ * G j ξ := by
    have homogeneous : (fun ξ => mikhlinRiesz j (tau • ξ)) = mikhlinRiesz j :=
      funext ((mikhlinRiesz_regular j).2 _ (mul_pos (by norm_num) Real.pi_pos))
    rw [radianAction_eq_orderOne, homogeneous, orderOneAction, Real.fourierInv_eq']
    rfl
  rw [Finset.sum_apply]
  simp_rw [riesz_integral]
  rw [← integral_finsetSum _ (fun j _ => integrable j), radianAction_eq_orderOne, orderOneAction,
    Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  change w ξ * ((‖tau • ξ‖ : ℂ) * 𝓕 (f : E → ℂ) ξ) = _
  rw [norm_smul, Real.norm_of_nonneg (mul_pos (by norm_num) Real.pi_pos).le, ← Finset.mul_sum]
  apply congrArg (w ξ * ·)
  have term (j : Index) : G j ξ =
      (↑(mikhlinRiesz j ξ * ξ j) : ℂ) * ((tau : ℂ) * 𝓕 (f : E → ℂ) ξ) := by
    simp only [G, mikhlinDerivative_fourier, Complex.ofReal_mul]
    ring
  simp only [term, ← Finset.sum_mul]
  rw [← Complex.ofReal_sum, riesz_sum, Complex.ofReal_mul]
  ring

end AnalysisFormalization.A02.FrequencySplit
