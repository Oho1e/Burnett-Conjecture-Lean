module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.ClassicalAmplitudeLeftRemainderW13

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

noncomputable section

namespace AnalysisFormalization.A03

open Filter MeasureTheory Metric Set AnalysisFormalization.A02.FrequencySplit
open scoped ContDiff FourierTransform Topology

/-- Numerical bounds for ordinary directional jets of total order at most `N`,
counting the joint output/frequency derivatives and the input derivatives together. -/
def RadianFiniteDirectionalAmplitudeBudget (a : E → E → E → ℂ) (N : ℕ) (M : ℝ) : Prop :=
  ∀ n j : ℕ, n + j ≤ N → ∀ s : Finset (Fin n), ∀ p : RadianParameter, ∀ y : E,
    radianFrequencyWeight p.2 ^ s.card * ‖iteratedFDeriv ℝ j (fun z =>
      radianDirectionalParameterJet (radianTwoPointParameter a z) n s p) y‖ ≤ M*radianFrequencyWeight p.2

/-- The diagonal subtraction reads up to 17 output/frequency derivatives and
Fourier decay reads up to `volume.integrablePower + 17` input derivatives. -/
def radianAmplitudeRemainderBudgetOrder : ℕ := (volume : Measure E).integrablePower + 34

private def baseParameterProjection : RadianParameter →L[ℝ] RadianParameter :=
  (ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.fst ℝ E E)

private def frequencyParameterProjection : RadianParameter →L[ℝ] RadianParameter :=
  (ContinuousLinearMap.inr ℝ E E).comp (ContinuousLinearMap.snd ℝ E E)

private theorem scaled_amplitude_jet_of_directional_budget
    (a : E → E → E → ℂ) (Rx Ry : ℝ) (h : CompactRadianTwoPointOrderOne a Rx Ry)
    (N : ℕ) (M : ℝ) (budget : RadianFiniteDirectionalAmplitudeBudget a N M)
    (n j : ℕ) (hnj : n + j ≤ N) (p : RadianParameter) (y : E) :
    ‖iteratedFDeriv ℝ j (fun z => radianScaledParameterJet (radianTwoPointParameter a z) n p) y‖ ≤
      (2:ℝ)^n * M * radianFrequencyWeight p.2 := by
  classical
  let J (s : Finset (Fin n)) (z : E) := radianDirectionalParameterJet (radianTwoPointParameter a z) n s p
  let w (s : Finset (Fin n)) := radianFrequencyWeight p.2 ^ s.card
  let K (s : Finset (Fin n)) : RadianParameterJet n ℂ →L[ℝ] RadianParameterJet n ℂ :=
    ContinuousLinearMap.lsmul ℝ ℝ (w s)
  have d (s : Finset (Fin n)) : ContDiff ℝ ∞ (J s) := by
    let L : RadianParameterJet n ℂ →L[ℝ] RadianParameterJet n ℂ :=
      ContinuousMultilinearMap.compContinuousLinearMapL
        (fun i : Fin n => if i ∈ s then frequencyParameterProjection else baseParameterProjection)
    change ContDiff ℝ ∞ (L ∘ fun z => iteratedFDeriv ℝ n (radianTwoPointParameter a z) p)
    exact L.contDiff.comp ((radian_two_point_parameter_jet_joint_smooth a Rx Ry h n).comp
      (contDiff_id.prodMk contDiff_const))
  have sc (s : Finset (Fin n)) :
      iteratedFDeriv ℝ j (K s ∘ J s) y = w s • iteratedFDeriv ℝ j (J s) y := by
    rw [(K s).iteratedFDeriv_comp_left (d s).contDiffAt (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))]
    rfl
  have lows : (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  have ep : (fun z => radianScaledParameterJet (radianTwoPointParameter a z) n p) =
      (fun z => ∑ s : Finset (Fin n), (K s ∘ J s) z) := by
    funext z
    exact radian_scaled_parameter_jet_eq_directional_sum (radianTwoPointParameter a z) n p
  rw [ep, iteratedFDeriv_sum (u := (Finset.univ : Finset (Finset (Fin n))))
    (f := fun s => K s ∘ J s) (i := j) (𝕜 := ℝ)
    (fun s _ => ((K s).contDiff.comp (d s)).of_le lows)]
  simp only [Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => M*radianFrequencyWeight p.2)
    (fun s _ => ?_)).trans_eq ?_)
  · rw [sc s,norm_smul,Real.norm_of_nonneg (pow_nonneg (radian_frequency_weight_pos p.2).le _)]
    exact budget n j hnj s p y
  · simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private def compactFourierPowerCost (Ry : ℝ) (k : ℕ) : ℝ :=
  2^k * (Finset.range 1 ×ˢ Finset.range (k+1)).card * (volume (closedBall (0:E) Ry)).toReal

private theorem compactFourierPowerCost_nonneg (Ry : ℝ) (k : ℕ) :
    0 ≤ compactFourierPowerCost Ry k := by unfold compactFourierPowerCost; positivity

private theorem fourier_power_of_compact_jet_bounds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Ry : ℝ) (k : ℕ) (f : SchwartzMap E V) (M : ℝ)
    (jets : ∀ j : ℕ, j ≤ k → ∀ y : E, ‖iteratedFDeriv ℝ j (f : E → V) y‖ ≤
      (closedBall (0 : E) Ry).indicator (fun _ => M) y) (η : E) :
    ‖η‖^k * ‖𝓕 (f : E → V) η‖ ≤ compactFourierPowerCost Ry k * M := by
  have integrals (j : ℕ) (hj : j ≤ k) : (∫ y : E, ‖iteratedFDeriv ℝ j (f : E → V) y‖) ≤
      (volume (closedBall (0 : E) Ry)).toReal * M := by
    have hi : Integrable ((closedBall (0 : E) Ry).indicator (fun _ => M)) volume :=
      (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (isCompact_closedBall (0 : E) Ry).measure_ne_top)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hi
      (Eventually.of_forall (jets j hj))).trans_eq ?_
    rw [integral_indicator measurableSet_closedBall, setIntegral_const]
    rfl
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (k := 0) (n := k) (f.smooth ⊤)
    (fun a b _ _ => SchwartzMap.integrable_pow_mul_iteratedFDeriv volume f a b) le_top le_top η
  simp only [norm_iteratedFDeriv_zero, pow_zero, Nat.cast_zero, mul_zero, zero_add, one_mul] at h
  refine h.trans ?_
  let S := Finset.range 1 ×ˢ Finset.range (k+1)
  have bound : (∑ i ∈ S, ∫ y : E, ‖y‖^i.1 * ‖iteratedFDeriv ℝ i.2 (f : E → V) y‖) ≤
      ∑ _i ∈ S, (volume (closedBall (0 : E) Ry)).toReal * M := by
    apply Finset.sum_le_sum
    intro i hi
    have H := Finset.mem_product.mp hi
    have eq : i.1 = 0 := by simpa using H.1
    simpa only [eq,pow_zero,one_mul] using integrals i.2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp H.2))
  exact (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ (2:ℝ)^k)).trans_eq
    (by simp [compactFourierPowerCost,S,Finset.sum_const,nsmul_eq_mul,mul_assoc])

private def compactFourierDecayCost (Ry : ℝ) (k : ℕ) : ℝ :=
  2^k * (compactFourierPowerCost Ry 0 + compactFourierPowerCost Ry k)

private theorem compactFourierDecayCost_nonneg (Ry : ℝ) (k : ℕ) :
    0 ≤ compactFourierDecayCost Ry k := mul_nonneg (by positivity)
      (add_nonneg (compactFourierPowerCost_nonneg _ _) (compactFourierPowerCost_nonneg _ _))

private theorem fourier_decay_of_compact_jet_bounds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Ry : ℝ) (k : ℕ) (f : SchwartzMap E V) (M : ℝ)
    (jets : ∀ j : ℕ, j ≤ k → ∀ y : E, ‖iteratedFDeriv ℝ j (f : E → V) y‖ ≤
      (closedBall (0 : E) Ry).indicator (fun _ => M) y) (η : E) :
    ‖𝓕 (f : E → V) η‖ ≤ compactFourierDecayCost Ry k * (1+‖η‖)^(-(k:ℝ)) * M := by
  have h0 := fourier_power_of_compact_jet_bounds Ry 0 f M
    (fun j hj => jets j (hj.trans (Nat.zero_le _))) η
  have hk := fourier_power_of_compact_jet_bounds Ry k f M jets η
  have h := pow_mul_le_of_le_of_pow_mul_le (norm_nonneg η) (norm_nonneg (𝓕 (f : E → V) η))
    (show ‖𝓕 (f : E → V) η‖ ≤ compactFourierPowerCost Ry 0 * M by simpa only [pow_zero,one_mul] using h0)
    (show ‖η‖^(0+k) * ‖𝓕 (f : E → V) η‖ ≤ compactFourierPowerCost Ry k * M by simpa only [zero_add] using hk)
  simp only [pow_zero,one_mul] at h
  exact h.trans_eq (by unfold compactFourierDecayCost; ring)

private theorem norm_scaled_profile_jet_of_directional_budget
    (a : E → E → E → ℂ) (Rx Ry : ℝ) (h : CompactRadianScaledOrderOne a Rx Ry)
    (M : ℝ) (hM : 0 ≤ M) (budget : RadianFiniteDirectionalAmplitudeBudget a radianAmplitudeRemainderBudgetOrder M)
    (n k : ℕ) (hn : n ≤ 17) (hk : k ≤ (volume : Measure E).integrablePower + 17) (η : E) (p : RadianParameter) :
    ‖radianScaledParameterJet (compactRadianParameterProfile a Rx Ry h.toCompactRadianTwoPointOrderOne η) n p‖ ≤
      (compactFourierDecayCost Ry k * 2^17 * M) * (1+‖η‖)^(-(k:ℝ)) * radianFrequencyWeight p.2 := by
  let f := compactRadianScaledInputJet a Rx Ry h.toCompactRadianTwoPointOrderOne n p
  let B := (2:ℝ)^17 * M * radianFrequencyWeight p.2
  have bounds (j : ℕ) (hj : j ≤ k) (y : E) :
      ‖iteratedFDeriv ℝ j (f : E → RadianParameterJet n ℂ) y‖ ≤
        (closedBall (0 : E) Ry).indicator (fun _ => B) y := by
    by_cases hy : y ∈ closedBall (0 : E) Ry
    · rw [indicator_of_mem hy]
      refine (scaled_amplitude_jet_of_directional_budget a Rx Ry h.toCompactRadianTwoPointOrderOne
        _ M budget n j (by unfold radianAmplitudeRemainderBudgetOrder; omega) p y).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hM)
        (radian_frequency_weight_pos _).le
    · have hz : (f : E → RadianParameterJet n ℂ) =ᶠ[𝓝 y] (fun _ : E => 0) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
        change radianScaledParameterJet (radianTwoPointParameter a z) n p = 0
        unfold radianScaledParameterJet
        rw [radian_two_point_parameter_jet_zero_off_input a Rx Ry h.toCompactRadianTwoPointOrderOne n z p hz]
        rfl
      rw [indicator_of_notMem hy, (hz.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_fun_zero,
        Pi.zero_apply, norm_zero]
  rw [compact_radian_scaled_profile_jet_eq_fourier a Rx Ry h]
  exact (fourier_decay_of_compact_jet_bounds Ry k f B bounds η).trans_eq (by dsimp only [B]; ring)

private theorem norm_affine_projected_phase_jet_le (η : E) (p : RadianParameter) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun z : RadianParameter => patchFourierPhase η (p.1+z.1)) 0‖ ≤
      (tau*‖η‖)^i := by
  let L := ContinuousLinearMap.fst ℝ E E
  let P (z : E) := patchFourierPhase η (p.1+z)
  have hP : ContDiff ℝ ∞ P := (radian_base_phase_smooth η).comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ i (P ∘ L) 0‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hP 0 (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤))]
  have equ : iteratedFDeriv ℝ i P (L 0) = iteratedFDeriv ℝ i (patchFourierPhase η) p.1 := by
    simp only [P,map_zero,iteratedFDeriv_comp_add_left,add_zero]
  rw [equ]
  have r := (iteratedFDeriv ℝ i (patchFourierPhase η) p.1).norm_compContinuousLinearMap_le
    (fun _ : Fin i => L)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at r
  exact r.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (ContinuousLinearMap.norm_fst_le ℝ E E))).trans (norm_radian_base_phase_jet_le η p.1 i))

private theorem rapid_profile_section_smooth
    (F : E → RadianParameter → ℂ) (h : RadianRapidJointProfiles F) (η : E) :
    ContDiff ℝ ∞ (F η) := by
  let L (z : RadianParameter) : E × RadianParameter := (η,z)
  have sL : ContDiff ℝ ∞ L := contDiff_const.prodMk contDiff_id
  change ContDiff ℝ ∞ (Function.uncurry F ∘ L)
  exact h.smooth.comp sL

private theorem shifted_profile_section_smooth (f : RadianParameter → ℂ)
    (hf : ContDiff ℝ ∞ f) (v : E) : ContDiff ℝ ∞ (radianJointProfileShift f v) := by
  let L (z : RadianParameter) := z+((0 : E),v)
  have sL : ContDiff ℝ ∞ L := contDiff_id.add contDiff_const
  have c : ContDiff ℝ ∞ (f ∘ L) := hf.comp sL
  exact c.sub hf

set_option maxHeartbeats 2700000 in
private theorem norm_scaled_phased_joint_profile_shift_le_sum
    (F : E → RadianParameter → ℂ) (h : RadianRapidJointProfiles F) (k : ℕ)
    (η : E) (p : RadianParameter) :
    ‖radianScaledParameterJet (radianPhasedJointProfileShift F η) k p‖ ≤
      ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun z : RadianParameter => patchFourierPhase η (p.1+z.1)) 0‖ *
        ‖radianScaledParameterJet (radianJointProfileShift (F η) (tau • η)) (k-i) p‖ := by
  let s := radianFrequencyWeight p.2
  let P (z : RadianParameter) := patchFourierPhase η (p.1+z.1)
  let R := radianJointProfileShift (F η) (tau • η)
  let L (z : RadianParameter) := p+radianParameterScale s z
  let D := R ∘ L
  have sF : ContDiff ℝ ∞ (F η) := rapid_profile_section_smooth F h η
  have sR : ContDiff ℝ ∞ R := shifted_profile_section_smooth (F η) sF (tau • η)
  have pIn : ContDiff ℝ ∞ (fun z : RadianParameter => p.1+z.1) := contDiff_const.add contDiff_fst
  have sP : ContDiff ℝ ∞ P := (radian_base_phase_smooth η).comp pIn
  have sL : ContDiff ℝ ∞ L := contDiff_const.add (radianParameterScale s).contDiff
  have sD : ContDiff ℝ ∞ D := sR.comp sL
  have ph : ContDiff ℝ ∞ (fun z : RadianParameter => patchFourierPhase η z.1) :=
    (radian_base_phase_smooth η).comp contDiff_fst
  have sG : ContDiff ℝ ∞ (radianPhasedJointProfileShift F η) := ph.mul sR
  have expand : (fun z => radianPhasedJointProfileShift F η (p+radianParameterScale s z)) =
      (fun z => P z * D z) := by
    funext z
    change patchFourierPhase η (p+radianParameterScale s z).1 * D z = P z * D z
    simp only [radian_parameter_scale_apply,Prod.fst_add,P]
  have eq := radian_parameter_jet_affine _ sG k p s
  rw [expand] at eq
  have ek : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
  have eqD (j : ℕ) : iteratedFDeriv ℝ j D 0 = radianScaledParameterJet R j p :=
    radian_parameter_jet_affine R sR j p s
  rw [← show iteratedFDeriv ℝ k (fun z => P z * D z) 0 =
    radianScaledParameterJet (radianPhasedJointProfileShift F η) k p from eq]
  have b := norm_iteratedFDeriv_mul_le sP sD (0 : RadianParameter) ek
  simpa only [eqD] using b

private theorem norm_scaled_phased_joint_profile_shift_point
    (F : E → RadianParameter → ℂ) (h : RadianRapidJointProfiles F) (k : ℕ)
    (η : E) (p : RadianParameter) (W : ℝ) (W0 : 0 ≤ W)
    (estimate : ∀ j : ℕ, j ≤ k → ∀ q,
      ‖radianScaledParameterJet (F η) (j+1) q‖ ≤ W*radianFrequencyWeight q.2) :
    ‖radianScaledParameterJet (radianPhasedJointProfileShift F η) k p‖ ≤
      (∑ j ∈ Finset.range (k+1), (k.choose j : ℝ))*W*(1+tau*‖η‖)^(k+1) := by
  let M := 1+tau*‖η‖
  have τ : 0 ≤ tau := mul_nonneg (by norm_num) Real.pi_pos.le
  have m0 : 0 ≤ M := by dsimp only [M]; positivity
  have leM : tau*‖η‖ ≤ M := le_add_of_nonneg_left zero_le_one
  have vnorm : ‖tau • η‖ = tau*‖η‖ := by rw [norm_smul,Real.norm_of_nonneg τ]
  have sF : ContDiff ℝ ∞ (F η) := rapid_profile_section_smooth F h η
  have a (i : ℕ) : ‖iteratedFDeriv ℝ i (fun z : RadianParameter => patchFourierPhase η (p.1+z.1)) 0‖ ≤ M^i :=
    (norm_affine_projected_phase_jet_le η p i).trans (pow_le_pow_left₀ (mul_nonneg τ (norm_nonneg _)) leM i)
  have b (i : ℕ) (hi : i ≤ k) :
      ‖radianScaledParameterJet (radianJointProfileShift (F η) (tau • η)) i p‖ ≤ W*M^(i+1) := by
    have b := norm_scaled_radian_joint_profile_shift_le (F η) sF i p (tau • η) W W0 (estimate i hi)
    rw [vnorm] at b
    calc
      _ ≤ (W*M^i)*(tau*‖η‖) := b
      _ ≤ (W*M^i)*M := mul_le_mul_of_nonneg_left leM (mul_nonneg W0 (pow_nonneg m0 i))
      _ = W*M^(i+1) := by rw [pow_succ]; exact mul_assoc _ _ _
  have sumBound := norm_scaled_phased_joint_profile_shift_le_sum F h k η p
  apply sumBound.trans
  have normSum : ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (fun z : RadianParameter => patchFourierPhase η (p.1+z.1)) 0‖ *
      ‖radianScaledParameterJet (radianJointProfileShift (F η) (tau • η)) (k-i) p‖ ≤
      ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*(W*M^(k+1)) := by
    apply Finset.sum_le_sum
    intro i hi
    have ii : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have bi := b (k-i) (Nat.sub_le ..)
    have ca := mul_le_mul_of_nonneg_left (a i) (Nat.cast_nonneg (k.choose i))
    have nm : 0 ≤ (k.choose i : ℝ)*M^i := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg m0 _)
    calc
      _ ≤ ((k.choose i : ℝ)*M^i)*(W*M^(k-i+1)) := mul_le_mul ca bi (norm_nonneg _) nm
      _ = (k.choose i : ℝ)*(W*(M^i*M^(k-i+1))) := by ring
      _ = _ := by rw [← pow_add,show i+(k-i+1)=k+1 by omega]
  refine normSum.trans_eq ?_
  rw [← Finset.sum_mul,← mul_assoc]

private theorem dominated_phased_joint_profile_shift
    (F : E → RadianParameter → ℂ) (h : RadianRapidJointProfiles F) (bounds : RadianPhasedShiftBounds F) :
    DominatedIntegralJets (volume : Measure E) (fun p η => radianPhasedJointProfileShift F η p) := by
  have s : ContDiff ℝ ∞ (Function.uncurry (radianPhasedJointProfileShift F)) :=
    radian_phased_joint_profile_shift_smooth F h
  have sectionSmooth (η : E) : ContDiff ℝ ∞ (radianPhasedJointProfileShift F η) := by
    let arg (p : RadianParameter) : E × RadianParameter := (η,p)
    have sa : ContDiff ℝ ∞ arg := contDiff_const.prodMk contDiff_id
    change ContDiff ℝ ∞ (Function.uncurry (radianPhasedJointProfileShift F) ∘ arg)
    exact s.comp sa
  refine ⟨sectionSmooth,fun n p => ?_,fun n p => ?_⟩
  · let arg (η : E) : E × RadianParameter := (η,p)
    have ca : Continuous arg := continuous_id.prodMk continuous_const
    have c := smooth_right_slice_iterated_fderiv (radianPhasedJointProfileShift F) s n
    change AEStronglyMeasurable ((fun z : E × RadianParameter =>
      iteratedFDeriv ℝ n (radianPhasedJointProfileShift F z.1) z.2) ∘ arg) volume
    exact (c.continuous.comp ca).aestronglyMeasurable
  · let N := (volume : Measure E).integrablePower+(n+1)
    obtain ⟨C,_,cb⟩ := bounds n N
    refine ⟨1,zero_lt_one,_,(integrable_radian_shift_polynomial_decay (n+1)).const_mul C,fun q _ η => ?_⟩
    exact (radian_parameter_jet_norm_le_scaled (radianPhasedJointProfileShift F η) n q).trans (cb η q)

private theorem exists_scaled_remainder_jet_budget (Ry M : ℝ) (hM : 0 ≤ M) (k : ℕ) (hk : k ≤ 16) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : E → E → E → ℂ) (Rx : ℝ) (h : CompactRadianScaledOrderOne a Rx Ry),
      RadianFiniteDirectionalAmplitudeBudget a radianAmplitudeRemainderBudgetOrder M →
      ∀ p : RadianParameter,
        ‖radianScaledParameterJet (Function.uncurry (radianShiftedProfileRemainder
          (compactRadianParameterProfile a Rx Ry h.toCompactRadianTwoPointOrderOne))) k p‖ ≤ C := by
  let N := (volume : Measure E).integrablePower + (k+1)
  have hN : N ≤ (volume : Measure E).integrablePower + 17 := by dsimp only [N]; omega
  let Q := ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ)
  let S := compactFourierDecayCost Ry N * 2^17 * M
  let D (η : E) := (Q*S)*((1+‖η‖)^(-(N:ℝ)) * (1+tau*‖η‖)^(k+1))
  have τ : 0 ≤ tau := mul_nonneg (by norm_num) Real.pi_pos.le
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hS : 0 ≤ S := mul_nonneg (mul_nonneg (compactFourierDecayCost_nonneg _ _) (by positivity)) hM
  have hD (η : E) : 0 ≤ D η := by
    dsimp only [D]
    exact mul_nonneg (mul_nonneg hQ hS) (mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity))
  have DI : Integrable D volume := (integrable_radian_shift_polynomial_decay (k+1)).const_mul (Q*S)
  refine ⟨∫ η : E, D η,integral_nonneg hD,?_⟩
  intro a Rx h budget p
  let F := compactRadianParameterProfile a Rx Ry h.toCompactRadianTwoPointOrderOne
  have rapid : RadianRapidJointProfiles F := compact_radian_parameter_profile_rapid_joint a Rx Ry h
  have phasedBound (η : E) (q : RadianParameter) :
      ‖radianScaledParameterJet (radianPhasedJointProfileShift F η) k q‖ ≤ D η := by
    let W := S*(1+‖η‖)^(-(N:ℝ))
    have hW : 0 ≤ W := mul_nonneg hS (Real.rpow_nonneg (by positivity) _)
    have bound (i : ℕ) (hi : i ≤ k) (t : RadianParameter) :
        ‖radianScaledParameterJet (F η) (i+1) t‖ ≤ W*radianFrequencyWeight t.2 :=
      norm_scaled_profile_jet_of_directional_budget a Rx Ry h M hM budget (i+1) N (by omega) hN η t
    exact (norm_scaled_phased_joint_profile_shift_point F rapid k η q W hW bound).trans_eq
      (by change Q*(S*_) * _ = (Q*S)*(_*_); ring)
  let J (q : RadianParameter) (η : E) := radianPhasedJointProfileShift F η q
  have dom : DominatedIntegralJets (volume : Measure E) J :=
    dominated_phased_joint_profile_shift F rapid (exists_radian_phased_joint_profile_shift_scaled_bound F rapid)
  let T : RadianParameterJet k ℂ →L[ℝ] RadianParameterJet k ℂ :=
    ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin k => radianParameterScale (radianFrequencyWeight p.2))
  let W (η : E) := iteratedFDeriv ℝ k (fun q => J q η) p
  let V (η : E) := T (W η)
  have WI : Integrable W volume := by
    obtain ⟨ε,εp,b,bi,bd⟩ := dom.locallyDominated k p
    exact bi.mono' (dom.measurable k p) (Eventually.of_forall (bd p (mem_ball_self εp)))
  have VI : Integrable V volume := T.integrable_comp WI
  change ‖T (iteratedFDeriv ℝ k (fun q => ∫ η : E, J q η) p)‖ ≤ _
  rw [iteratedFDeriv_integral_eq_of_dominated_jets volume J dom, ← T.integral_comp_comm WI]
  exact (norm_integral_le_integral_norm V).trans (integral_mono VI.norm DI (fun η => phasedBound η p))

private theorem weighted_mixed_jet_le_scaled_jet (a : E → E → ℂ)
    (h : ContDiff ℝ ∞ (Function.uncurry a)) (n m : ℕ) (x ξ : E) :
    (1+‖ξ‖)^n * ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (a y) ξ) x‖ ≤
      ‖radianScaledParameterJet (Function.uncurry a) (n+m) (x,ξ)‖ := by
  let s := radianFrequencyWeight ξ
  let A (y ζ : E) := a (x+y) (ξ+s • ζ)
  have hA : ContDiff ℝ ∞ (Function.uncurry A) := by
    change ContDiff ℝ ∞ (Function.uncurry a ∘ (fun p : RadianParameter => (x,ξ)+radianParameterScale s p))
    exact h.comp (contDiff_const.add (radianParameterScale s).contDiff)
  have freq (y : E) : iteratedFDeriv ℝ n (A y) 0 = s^n • iteratedFDeriv ℝ n (a (x+y)) ξ := by
    let L : E →L[ℝ] E := s • ContinuousLinearMap.id ℝ E
    have LC : A y = fun ζ => a (x+y) (ξ+L ζ) := rfl
    have smooth : ContDiff ℝ ∞ (a (x+y)) := h.comp (contDiff_const.prodMk contDiff_id)
    rw [LC,iteratedFDeriv_affine_actual _ smooth L ξ 0 n,map_zero,add_zero]
    ext v
    change iteratedFDeriv ℝ n (a (x+y)) ξ (fun j => s • v j) =
      s^n • iteratedFDeriv ℝ n (a (x+y)) ξ v
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (iteratedFDeriv ℝ n (a (x+y)) ξ).map_smul_univ (fun _ => s) v
  let Q (y : E) := iteratedFDeriv ℝ n (a y) ξ
  let L : (ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℂ) →L[ℝ]
      (ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℂ) :=
    ContinuousLinearMap.lsmul ℝ ℝ (s^n)
  have e : (fun y => iteratedFDeriv ℝ n (A y) 0) = L ∘ (fun y => Q (x+y)) := funext freq
  have hQ : ContDiff ℝ ∞ Q := (smooth_right_slice_iterated_fderiv a h n).comp
    (contDiff_id.prodMk contDiff_const)
  have hQ' : ContDiff ℝ ∞ (fun y => Q (x+y)) := hQ.comp (contDiff_const.add contDiff_id)
  have j := radian_mixed_jet_norm_le_joint A hA m n 0 0
  rw [e,L.iteratedFDeriv_comp_left hQ'.contDiffAt (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)),
    iteratedFDeriv_comp_add_left,add_zero] at j
  have e0 : L.compContinuousMultilinearMap (iteratedFDeriv ℝ m Q x) = s^n • iteratedFDeriv ℝ m Q x := by
    ext v
    rfl
  rw [e0,norm_smul,Real.norm_of_nonneg (pow_nonneg (radian_frequency_weight_pos ξ).le _)] at j
  have eq : iteratedFDeriv ℝ (n+m) (Function.uncurry A) (0,0) =
      radianScaledParameterJet (Function.uncurry a) (n+m) (x,ξ) :=
    radian_parameter_jet_affine _ h (n+m) (x,ξ) s
  exact j.trans_eq (congrArg norm eq)

/-- A single finite bound for the mixed jets of the actual reduced amplitude
minus its literal diagonal, chosen before the amplitude. Qualitative smoothness
and symbol estimates justify the differentiation identities in the proof. -/
theorem exists_compact_radian_amplitude_remainder_budget (Ry M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : E → E → E → ℂ) (Rx : ℝ)
      (h : CompactRadianTwoPointOrderOne a Rx Ry),
      RadianOrdinaryDirectionalAmplitudeBounds a →
      RadianFiniteDirectionalAmplitudeBudget a radianAmplitudeRemainderBudgetOrder M →
      let r := fun x ξ => compactRadianReducedAmplitudeSymbol a Rx Ry h x ξ - a x x ξ
      ∀ n : ℕ, n ≤ 8 → ∀ m : ℕ, m ≤ 8 → ∀ x ξ,
        (1+‖ξ‖)^n * ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (r y) ξ) x‖ ≤ C := by
  classical
  choose C hC bound using fun k : Fin 17 => exists_scaled_remainder_jet_budget Ry M hM k (by omega)
  refine ⟨∑ k : Fin 17, C k, Finset.sum_nonneg (fun k _ => hC k), ?_⟩
  intro a Rx h dir budget r n hn m hm x ξ
  let k : Fin 17 := ⟨n+m, by omega⟩
  let scaled := compact_radian_scaled_order_one_of_directional a Rx Ry h dir
  let F := compactRadianParameterProfile a Rx Ry h
  have eq : r = radianShiftedProfileRemainder F :=
    funext fun x => funext fun ξ => compact_radian_two_point_shifted_profile_identity a Rx Ry h x ξ
  rw [eq]
  have rapid : RadianRapidJointProfiles F := compact_radian_parameter_profile_rapid_joint a Rx Ry scaled
  have smooth := (radian_shifted_profile_remainder_scaled_jet_bounds F rapid
    (exists_radian_phased_joint_profile_shift_scaled_bound F rapid)).1
  exact (weighted_mixed_jet_le_scaled_jet _ smooth n m x ξ).trans
    ((bound k a Rx scaled budget (x,ξ)).trans (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ k)))

end AnalysisFormalization.A03
