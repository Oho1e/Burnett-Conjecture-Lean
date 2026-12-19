module

public import AnalysisFormalization.Analysis.TransportWard.Weyl.BaseDerivativeBounds
public import AnalysisFormalization.Analysis.TransportWard.Weyl.FourierCoordinateAction
public import AnalysisFormalization.Analysis.TransportWard.Weyl.RadianParameterWeights

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 2000

noncomputable section

namespace AnalysisFormalization.V03

open AnalysisFormalization.A03 (RadianParameter radianFrequencyWeight radian_frequency_weight_pos)


open Function Filter MeasureTheory AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.Analysis.FirstOrderDyadic
open AnalysisFormalization.Analysis.CarlesonEmbedding (baseDirectionSymbol_joint_smooth firstOrderAction_contDiff_of_pureBaseOrder)
open AnalysisFormalization.Analysis.SymmetricEnergy (coordinateDirection)
open scoped ContDiff FourierTransform Topology

private def leftPhase (x ξ : E) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * inner ℝ ξ x) : ℂ) * Complex.I)

private def leftPhaseRate (e ξ : E) : ℂ :=
  (↑(2 * Real.pi * inner ℝ ξ e) : ℂ) * Complex.I

private theorem leftPhase_norm (x ξ : E) : ‖leftPhase x ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem leftPhase_continuous (x : E) : Continuous (leftPhase x) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)

private theorem leftPhaseRate_continuous (e : E) : Continuous (leftPhaseRate e) :=
  (Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const

private theorem leftPhaseRate_norm_le (e ξ : E) :
    ‖leftPhaseRate e ξ‖ ≤ (2 * Real.pi * ‖e‖) * (1 + ‖ξ‖) := by
  rw [leftPhaseRate, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  calc
    _ ≤ (2 * Real.pi) * (‖ξ‖ * ‖e‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    _ = (2 * Real.pi * ‖e‖) * ‖ξ‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem leftPhase_line_hasDerivAt (x e ξ : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => leftPhase (x + s • e) ξ)
      (leftPhase (x + t • e) ξ * leftPhaseRate e ξ) t := by
  have hAffine : HasDerivAt (fun s : ℝ => inner ℝ ξ x + s * inner ℝ ξ e) (inner ℝ ξ e) t := by
    simpa using ((hasDerivAt_id t).mul_const (inner ℝ ξ e)).const_add (inner ℝ ξ x)
  have h := ((hAffine.const_mul (2 * Real.pi)).ofReal_comp.mul_const Complex.I).cexp
  simpa only [leftPhase, leftPhaseRate, inner_add_right, real_inner_smul_right] using h

private theorem firstOrderAction_eq_integral (a : E → E → ℂ) (f : E → ℂ) (x : E) :
    firstOrderAction a f x = ∫ ξ, leftPhase x ξ * (a x ξ * (𝓕 f) ξ) := by
  rw [firstOrderAction, Real.fourierInv_eq']
  rfl

local notation "W" => radianFrequencyWeight

private theorem firstOrderAction_baseDerivative_of_orderZero
    {b : E → E → ℂ} (hs : ContDiff ℝ ∞ (uncurry b))
    (hb : BaseDerivativeBounds b (fun _ => 1)) (f : SchwartzMap E ℂ) (x e : E) :
    HasDerivAt (fun t : ℝ => firstOrderAction b f (x + t • e))
      (firstOrderAction (baseDirectionSymbol b e) f x +
        firstOrderAction b (LineDeriv.lineDerivOpCLM ℂ (SchwartzMap E ℂ) e f) x) 0 := by
  obtain ⟨M, hM, hMbound⟩ := hb.bound 0
  obtain ⟨D, hD, hDbound⟩ := hb.bound 1
  let F := SchwartzMap.fourierTransformCLM ℂ f
  let Q := baseDirectionSymbol b e
  let L (t : ℝ) (ξ : E) := leftPhase (x + t • e) ξ * (b (x + t • e) ξ * F ξ)
  let L' (t : ℝ) (ξ : E) :=
    leftPhase (x + t • e) ξ *
      ((Q (x + t • e) ξ + leftPhaseRate e ξ * b (x + t • e) ξ) * F ξ)
  let bound (ξ : E) := (D * ‖e‖ + (2 * Real.pi * ‖e‖) * M) * (W ξ * ‖F ξ‖)
  have hB (y ξ : E) : ‖b y ξ‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_zero, mul_one] using hMbound y ξ
  have hQ (y ξ : E) : ‖Q y ξ‖ ≤ D * ‖e‖ := by
    have hd := hDbound y ξ
    rw [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero, mul_one] at hd
    exact (ContinuousLinearMap.le_opNorm _ e).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have hCont (y : E) : Continuous (b y) := hs.continuous.comp (continuous_const.prodMk continuous_id)
  have hQCont (y : E) : Continuous (Q y) :=
    (baseDirectionSymbol_joint_smooth hs e).continuous.comp (continuous_const.prodMk continuous_id)
  have hIntL (t : ℝ) : Integrable (L t) volume := by
    refine (F.integrable.norm.const_mul M).mono'
      (((leftPhase_continuous _).mul ((hCont _).mul F.continuous))).aestronglyMeasurable ?_
    filter_upwards with ξ
    simp only [L,norm_mul,leftPhase_norm,one_mul]
    exact mul_le_mul_of_nonneg_right (hB _ ξ) (norm_nonneg _)
  have hMeas : AEStronglyMeasurable (L' 0) volume := by
    exact ((leftPhase_continuous _).mul
      (((hQCont _).add ((leftPhaseRate_continuous _).mul (hCont _))).mul F.continuous)).aestronglyMeasurable
  have hDerivative (t : ℝ) (ξ : E) : HasDerivAt (fun s => L s ξ) (L' t ξ) t := by
    have hLine : HasDerivAt (fun s : ℝ => x + s • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add x
    have hSymbol : HasDerivAt (fun s : ℝ => b (x + s • e) ξ) (Q (x + t • e) ξ) t := by
      let p := x + t • e
      have hDiff : HasFDerivAt (fun y : E => b y ξ) (fderiv ℝ (fun y : E => b y ξ) p) p :=
        ((hb.smooth ξ).differentiable (by simp) p).hasFDerivAt
      change HasDerivAt ((fun y : E => b y ξ) ∘ fun s : ℝ => x + s • e)
        (fderiv ℝ (fun y : E => b y ξ) p e) t
      exact hDiff.comp_hasDerivAt t hLine
    rw [show L' t ξ = leftPhase (x + t • e) ξ * leftPhaseRate e ξ * (b (x + t • e) ξ * F ξ) +
        leftPhase (x + t • e) ξ * (Q (x + t • e) ξ * F ξ) by dsimp only [L']; ring]
    exact (leftPhase_line_hasDerivAt x e ξ t).mul (hSymbol.mul_const (F ξ))
  have hBound (t : ℝ) (ξ : E) : ‖L' t ξ‖ ≤ bound ξ := by
    let y := x + t • e
    have hW : 1 ≤ W ξ := le_add_of_nonneg_right (norm_nonneg _)
    simp only [L',norm_mul,leftPhase_norm,one_mul,bound]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ ‖Q y ξ‖ + ‖leftPhaseRate e ξ * b y ξ‖ := norm_add_le _ _
      _ ≤ (D * ‖e‖) * W ξ + ((2 * Real.pi * ‖e‖) * W ξ) * M :=
        add_le_add ((hQ y ξ).trans (le_mul_of_one_le_right (mul_nonneg hD (norm_nonneg _)) hW))
          (by
            rw [norm_mul]
            exact mul_le_mul (leftPhaseRate_norm_le e ξ) (hB y ξ) (norm_nonneg _)
              (mul_nonneg (by positivity) (zero_le_one.trans hW)))
      _ = (D * ‖e‖ + (2 * Real.pi * ‖e‖) * M) * W ξ := by
        generalize W ξ = w
        ring
  have hMoment : Integrable (fun ξ => W ξ * ‖F ξ‖) (volume : Measure E) := by
    apply (F.integrable.norm.add (F.integrable_pow_mul (volume : Measure E) 1)).congr
    filter_upwards with ξ
    simp only [Pi.add_apply,radianFrequencyWeight,pow_one,add_mul,one_mul]
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := L) (F' := L') (x₀ := 0) (μ := (volume : Measure E))
    (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1)) (.of_forall fun t => (hIntL t).aestronglyMeasurable) (hIntL 0)
    hMeas (.of_forall fun ξ t _ => hBound t ξ) (hMoment.const_mul _)
    (.of_forall fun ξ t _ => hDerivative t ξ)).2
  have hForm : (fun t : ℝ => ∫ ξ, L t ξ) = fun t => firstOrderAction b f (x + t • e) := by
    funext t
    rw [firstOrderAction_eq_integral]
    rfl
  rw [hForm] at h
  let g := LineDeriv.lineDerivOpCLM ℂ (SchwartzMap E ℂ) e f
  have hFourier (ξ : E) : (𝓕 (g : E → ℂ)) ξ = leftPhaseRate e ξ * (𝓕 (f : E → ℂ)) ξ := by
    have h := AnalysisFormalization.Analysis.HminusWeightedDual.fourier_pderiv f e ξ
    change (𝓕 (g : E → ℂ)) ξ = (2 * Real.pi * Complex.I) * (inner ℝ ξ e : ℂ) * (𝓕 (f : E → ℂ)) ξ at h
    rw [h]
    unfold leftPhaseRate
    push_cast
    ring
  have hIntQ : Integrable (fun ξ => leftPhase x ξ * (Q x ξ * F ξ)) volume :=
    (F.integrable.norm.const_mul (D * ‖e‖)).mono'
      ((leftPhase_continuous _).mul ((hQCont x).mul F.continuous)).aestronglyMeasurable
      (.of_forall fun ξ => by
        rw [norm_mul,leftPhase_norm,one_mul,norm_mul]
        exact mul_le_mul_of_nonneg_right (hQ x ξ) (norm_nonneg _))
  let G := SchwartzMap.fourierTransformCLM ℂ g
  have hG (ξ : E) : G ξ = leftPhaseRate e ξ * F ξ := by
    simp only [G, F, SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe, hFourier]
  have hIntG : Integrable (fun ξ => leftPhase x ξ * (b x ξ * G ξ)) volume :=
    (G.integrable.norm.const_mul M).mono'
      ((leftPhase_continuous _).mul ((hCont x).mul G.continuous)).aestronglyMeasurable
      (.of_forall fun ξ => by
        rw [norm_mul,leftPhase_norm,one_mul,norm_mul]
        exact mul_le_mul_of_nonneg_right (hB x ξ) (norm_nonneg _))
  have hValue : firstOrderAction Q f x + firstOrderAction b g x = ∫ ξ, L' 0 ξ := by
    rw [firstOrderAction_eq_integral Q f x, firstOrderAction_eq_integral b g x]
    change (∫ ξ : E, leftPhase x ξ * (Q x ξ * F ξ)) +
      (∫ ξ : E, leftPhase x ξ * (b x ξ * G ξ)) = _
    rw [← integral_add hIntQ hIntG]
    apply integral_congr_ae
    refine .of_forall fun ξ => ?_
    simp only [L', zero_smul, add_zero, hG]
    ring
  rw [← hValue] at h
  exact h

/-- Differentiating a compact zero-order left action requires only pure
spatial seminorms and joint continuity, with the exact right derivative. -/
theorem physicalCoordinatePartial_leftAction_of_orderZero {b : E → E → ℂ}
    (hs : ContDiff ℝ ∞ (uncurry b)) (hb : BaseDerivativeBounds b (fun _ => 1))
    (j : Fin 4) (f : SchwartzMap E ℂ) (x : E) :
    physicalCoordinatePartial j (firstOrderAction b f) x =
      firstOrderAction (baseDirectionSymbol b (coordinateDirection j)) f x +
        firstOrderAction b (frozenSchwartzCoordinatePartial j f) x := by
  have hBounds (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ξ,
      ‖iteratedFDeriv ℝ n (fun z => b z ξ) y‖ ≤ C * (1 + ‖ξ‖) := by
    obtain ⟨C,hC,h⟩ := hb.bound n
    exact ⟨C,hC,fun y ξ => (h y ξ).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hC)⟩
  have hd := ((firstOrderAction_contDiff_of_pureBaseOrder hs hBounds f).differentiable
    (by simp) x).hasFDerivAt
  have hLine : HasDerivAt (fun t : ℝ => x + t • coordinateDirection j) (coordinateDirection j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (coordinateDirection j)).const_add x
  have hD : HasFDerivAt (firstOrderAction b f) (fderiv ℝ (firstOrderAction b f) x)
      ((fun t : ℝ => x + t • coordinateDirection j) 0) := by
    simpa only [zero_smul,add_zero] using hd
  have hComp := hD.comp_hasDerivAt (0 : ℝ) hLine
  have hComp' : HasDerivAt (fun t : ℝ => firstOrderAction b f (x + t • coordinateDirection j))
      (physicalCoordinatePartial j (firstOrderAction b f) x) 0 := by
    exact hComp
  have hZero := firstOrderAction_baseDerivative_of_orderZero hs hb f x (coordinateDirection j)
  change HasDerivAt (fun t : ℝ => firstOrderAction b f (x + t • coordinateDirection j))
    (firstOrderAction (baseDirectionSymbol b (coordinateDirection j)) f x +
      firstOrderAction b (frozenSchwartzCoordinatePartial j f) x) 0 at hZero
  exact hComp'.unique hZero

end AnalysisFormalization.V03
