module

public import AnalysisFormalization.Analysis.AllScaleTransfer.LowEndpointWindows
public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualRadialWindowSum

@[expose] public section

/-! # Low-endpoint paraproduct estimate over integer radial scales -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

namespace AnalysisFormalization.A05

open AnalysisFormalization.Analysis.ShiftedFourierWindow
open AnalysisFormalization.A02.FrequencySplit
open MeasureTheory Finset
open scoped ENNReal BigOperators

local instance : Fact (1 ≤ ENNReal.ofReal (3 : ℝ)) := ⟨by norm_num⟩

/-- The low-pass, high-annular and thick-output windows satisfy one (L^3)
estimate over all finite integer scale selections and all gaps. -/
theorem integer_low_endpoint_paraproduct_bound :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gap n : ℕ) (j : Fin n ↪ ℤ) (f g w : SchwartzMap E ℂ),
        let scale (i : Fin n) : ℝ := (2 : ℝ) ^ (-j i) * tau
        let T (i : Fin n) (x : E) :=
          shiftedWindowOperator endpointLowProfile f ((2 : ℝ) ^ gap * scale i) 0 x *
          shiftedWindowOperator endpointHighProfile g (scale i) 0 x *
          shiftedWindowOperator endpointThickProfile w (scale i) 0 x
        (∀ i, Integrable (T i)) ∧
          ‖∑ i, ∫ x, T i x‖ ≤ C *
            ‖f.toLp (ENNReal.ofReal 3) volume‖ * ‖g.toLp (ENNReal.ofReal 3) volume‖ *
            ‖w.toLp (ENNReal.ofReal 3) volume‖ := by
  classical
  choose constants finite_constants estimate using fun k : Fin 6 =>
    integer_radial_window_trilinear_bound endpointHighProfile (endpointThickPart k) endpointLowProfile
      endpointHighProfile_properties.2.1 (endpointThickPart_properties k).1
      endpointHighProfile_properties.2.2 (endpointThickPart_properties k).2
  let C : ℝ≥0∞ := ∑ k, constants k
  have finite_C : C < ⊤ := ENNReal.sum_lt_top.2 (fun k _ => finite_constants k)
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro gap n j f g w scale T
  have htau : 0 < tau := mul_pos (by norm_num) Real.pi_pos
  have scale_pos (i : Fin n) : 0 < scale i := mul_pos (by positivity : 0 < (2 : ℝ) ^ (-j i)) htau
  let part (k : Fin 6) (i : Fin n) (x : E) :=
    shiftedWindowOperator endpointHighProfile g (scale i) 0 x *
    shiftedWindowOperator (endpointThickPart k) w (endpointPartScale k * scale i) 0 x *
    shiftedWindowOperator endpointLowProfile f ((2 : ℝ) ^ gap * scale i) 0 x
  have bound_part (k : Fin 6) :
      (∀ i, Integrable (part k i)) ∧
        ‖∑ i, ∫ x, part k i x‖ₑ ≤ constants k * triLpMass g w f 3 3 3 := by
    have reindex_scale (i : Fin n) :
        (2 : ℝ) ^ (-j i) * (endpointPartScale k * tau) = endpointPartScale k * scale i := by
      dsimp only [scale]
      ring
    simpa only [reindex_scale, scale, part, norm_zero, add_zero, ENNReal.ofReal_one, mul_one] using
      estimate k tau (endpointPartScale k * tau) htau (mul_pos (endpointPartScale_pos k) htau)
        0 0 n j (fun i => (2 : ℝ) ^ gap * scale i) (fun i => mul_pos (by positivity) (scale_pos i)) g w f
  have split_output (i : Fin n) : T i = fun x => ∑ k : Fin 6, part k i x := by
    funext x
    dsimp only [T]
    rw [shiftedEndpointThickWindow_six_parts w (scale_pos i) x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [part]
    ring
  have integrable_sum (i : Fin n) : Integrable (T i) := by
    rw [split_output i]
    exact integrable_finsetSum _ (fun k _ => (bound_part k).1 i)
  refine ⟨integrable_sum, ?_⟩
  have regroup : (∑ i, ∫ x, T i x) = ∑ k : Fin 6, ∑ i, ∫ x, part k i x := by
    have integrate_part (i : Fin n) : (∫ x, T i x) = ∑ k : Fin 6, ∫ x, part k i x := by
      rw [split_output i, integral_finsetSum _ (fun k _ => (bound_part k).1 i)]
    simp_rw [integrate_part]
    exact Finset.sum_comm
  have estimate_sum : ‖∑ i, ∫ x, T i x‖ₑ ≤ C * triLpMass f g w 3 3 3 := by
    rw [regroup]
    calc
      _ ≤ ∑ k : Fin 6, ‖∑ i, ∫ x, part k i x‖ₑ := eNorm_sum_le _ _
      _ ≤ ∑ k : Fin 6, constants k * triLpMass g w f 3 3 3 :=
        Finset.sum_le_sum fun k _ => (bound_part k).2
      _ = _ := by rw [← Finset.sum_mul]; unfold C triLpMass; ac_rfl
  have finite_mass (v : SchwartzMap E ℂ) : eLpNorm (v : E → ℂ) (ENNReal.ofReal 3) volume < ⊤ :=
    (v.memLp (ENNReal.ofReal 3) volume).eLpNorm_lt_top
  have finite_product : triLpMass f g w 3 3 3 < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (finite_mass f) (finite_mass g)) (finite_mass w)
  have real_bound := ENNReal.toReal_mono (ENNReal.mul_lt_top finite_C finite_product).ne estimate_sum
  simpa only [toReal_eNorm, triLpMass, ENNReal.toReal_mul, SchwartzMap.norm_toLp, mul_assoc] using real_bound

end AnalysisFormalization.A05
