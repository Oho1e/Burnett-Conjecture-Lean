module

public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.MikhlinIntersection
public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.RadianFrequency
public import AnalysisFormalization.Analysis.Microlocal.AngularCommutator.FourierRepresentation

@[expose] public section

/-! # Homogeneous Fourier symbols on Schwartz tests -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open AnalysisFormalization.Fourier AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Microlocal.AngularCommutator
open FourierTransform MeasureTheory Filter
open scoped Topology ContDiff ENNReal FourierTransform

/-- The real Riesz symbol in the convention where the derivative is divided by `I`. -/
def mikhlinRiesz (j : Index) (ξ : E) : ℝ := ξ j / ‖ξ‖

theorem mikhlinRiesz_regular (j : Index) :
    ContDiffOn ℝ ∞ (mikhlinRiesz j) {ξ | ξ ≠ 0} ∧
    ∀ t : ℝ, 0 < t → ∀ ξ, mikhlinRiesz j (t • ξ) = mikhlinRiesz j ξ := by
  constructor
  · intro ξ hξ
    exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.div
      (contDiffAt_id.norm ℝ hξ) (norm_ne_zero_iff.mpr hξ)).contDiffWithinAt
  · intro t ht ξ
    change (t * ξ j) / ‖t • ξ‖ = ξ j / ‖ξ‖
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_div_mul_left _ _ ht.ne']

theorem mikhlin_action_test (m : E → ℝ) (M : BoundedSymbol E) (hM : ∀ ξ, M ξ = (m ξ : ℂ))
    (hh : ∀ t : ℝ, 0 < t → ∀ ξ, m (t • ξ) = m ξ) (f : SchwartzMap E ℂ) :
    (fourierMultiplier M (f.toLp 2 volume) : E → ℂ) =ᵐ[volume] radianAction m f := by
  let F := fourierCLE ℂ (SchwartzMap E ℂ) f
  let G (ξ : E) := M ξ * F ξ
  have integrable_G : Integrable G :=
    F.integrable.bdd_mul M.measurable (Eventually.of_forall M.norm_le)
  have frequency_rep : (symbolL2 M (fourierL2Equiv (f.toLp 2 volume)) : E → ℂ) =ᵐ[volume] G := by
    filter_upwards [symbolL2_ae M (fourierL2Equiv (f.toLp 2 volume)),
      fourierL2Equiv_schwartz_ae f] with ξ hsymbol hF
    rw [hsymbol, hF]
    rfl
  have square_G : MemLp G 2 volume := (Lp.memLp _).ae_eq frequency_rep
  have frequency_eq : symbolL2 M (fourierL2Equiv (f.toLp 2 volume)) = square_G.toLp G :=
    Lp.ext (frequency_rep.trans square_G.coeFn_toLp.symm)
  rw [fourierMultiplier_apply, frequency_eq]
  refine (fourierL2Equiv_symm_eq_inverse_ae_of_integrable G integrable_G square_G).trans
    (Eventually.of_forall fun x => ?_)
  have scale : (fun ν => m (tau • ν)) = m := funext (hh _ (mul_pos (by norm_num) Real.pi_pos))
  rw [radianAction_eq_orderOne, scale]
  unfold orderOneAction
  have spectrum : G = fun ξ => (m ξ : ℂ) * 𝓕 (f : E → ℂ) ξ := by
    funext ξ
    change M ξ * F ξ = _
    rw [hM]
    rfl
  rw [spectrum]

theorem homogeneous_multiplier_Schwartz_bound (m : E → ℝ) (hm : ContDiffOn ℝ ∞ m {ξ | ξ ≠ 0})
    (hh : ∀ t : ℝ, 0 < t → ∀ ξ, m (t • ξ) = m ξ) (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : SchwartzMap E ℂ,
      eLpNorm (radianAction m f) (ENNReal.ofReal p) volume ≤ C * eLpNorm (f : E → ℂ) (ENNReal.ofReal p) volume := by
  obtain ⟨M, symbol⟩ := mikhlin_bounded_symbol m hm hh
  obtain ⟨C, finite_C, bound⟩ := homogeneous_multiplier_intersection_bound m hm hh M symbol p hp
  refine ⟨C, finite_C, fun f => ?_⟩
  rw [← eLpNorm_congr_ae (mikhlin_action_test m M symbol hh f)]
  exact bound f (f.memLp 2 volume) (f.memLp _ volume)

end AnalysisFormalization.A02.FrequencySplit
