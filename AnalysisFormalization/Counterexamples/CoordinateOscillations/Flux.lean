module

public import AnalysisFormalization.Counterexamples.CoordinateOscillations.Product
public import AnalysisFormalization.Counterexamples.CoordinateOscillations.WeakLimit

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 600000

noncomputable section
namespace AnalysisFormalization.CoordinateOscillations
open MeasureTheory Filter
open scoped ContDiff Topology
open CubicExplicit

open Analysis.HminusStrongL2
open X02.SobolevTestJet (J)

private theorem weighted_flux (w : Space → ℝ) (hw : MemLp w 2 volume)
    (f g : ℕ → Space → ℝ) (hm : ∀ n, AEStronglyMeasurable (fun x => f n x * g n x) volume)
    (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) (ht : Tendsto A atTop (𝓝 0))
    (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ n, ∀ᵐ x ∂volume, x ∈ tsupport w → |f n x| ≤ A n ∧ |g n x| ≤ B) :
    ∃ H : ∀ n, MemLp (fun x => w x * (f n x * g n x)) 2 volume,
      Tendsto (fun n => (H n).toLp (fun x => w x * (f n x * g n x))) atTop (𝓝 0) := by
  let u := fun n x => w x * (f n x * g n x)
  have bd (n : ℕ) : ∀ᵐ x ∂volume, ‖u n x‖ ≤ ‖((A n * B) • w) x‖ := by
    filter_upwards [h n] with x hx
    by_cases he : x ∈ tsupport w
    · obtain ⟨ha,hb⟩ := hx he
      simp only [u, Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hA n),
        abs_of_nonneg hB]
      rw [mul_comm (A n * B)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb (abs_nonneg _) (hA n)) (abs_nonneg _)
    · simp [u, image_eq_zero_of_notMem_tsupport he]
  have H (n : ℕ) : MemLp (u n) 2 volume :=
    (hw.const_smul (A n * B)).mono (hw.aestronglyMeasurable.mul (hm n)) (bd n)
  refine ⟨H, ?_⟩
  have hlim := (ht.mul_const B).mul_const ‖hw.toLp w‖
  simp only [zero_mul] at hlim
  refine squeeze_zero_norm (fun n => ?_) hlim
  have hle : ‖(H n).toLp (u n)‖ ≤ ‖(hw.const_smul (A n * B)).toLp ((A n * B) • w)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(H n).coeFn_toLp, (hw.const_smul (A n * B)).coeFn_toLp, bd n] with x hx hy hb
    rw [hx,hy]
    exact hb
  rwa [MemLp.toLp_const_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg (hA n) hB)] at hle

/-- Take g to be a measurable representative of the weak b-derivative.
The distribution χ ∂ₐ(f g) acts through the two terms of ∂ₐ(χ φ).
This argument does not differentiate either input. -/
theorem weak_flux_vanishes (χ : Space → ℝ) (hc : HasCompactSupport χ)
    (hs : ContDiff ℝ ∞ χ) (a : Space)
    (f g : ℕ → Space → ℝ) (hm : ∀ n, AEStronglyMeasurable (fun x => f n x * g n x) volume)
    (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) (ht : Tendsto A atTop (𝓝 0))
    (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ n, ∀ᵐ x ∂volume, x ∈ tsupport χ → |f n x| ≤ A n ∧ |g n x| ≤ B) :
    ∃ F : ℕ → Hminus, Tendsto F atTop (𝓝 0) ∧
      ∀ n (φ : Test), F n (X02.GraphDual.testMap J φ) =
        -(∫ x, χ x * (f n x * g n x) * partialAt a (φ : Space → ℝ) x) -
          ∫ x, partialAt a χ x * (f n x * g n x) * (φ : Space → ℝ) x := by
  have hd : ContDiff ℝ ∞ (partialAt a χ) := (hs.fderiv_right (by simp)).clm_apply contDiff_const
  obtain ⟨H,u⟩ := weighted_flux χ (hs.continuous.memLp_of_hasCompactSupport hc)
    f g hm A hA ht B hB h
  obtain ⟨K,v⟩ := weighted_flux (partialAt a χ)
    (hd.continuous.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ a)) f g hm A hA ht B hB
    (fun n => (h n).mono fun _ hx hy => hx (Analysis.LocalWeakDerivative.tsupport_directional_subset χ a hy))
  refine ⟨fun n => directionalFunctional a ((H n).toLp _) - valueFunctional ((K n).toLp _), ?_, ?_⟩
  · simpa only [sub_zero] using (directionalFunctional_tendsto_zero u a).sub
      (valueFunctional_tendsto_zero v)
  · intro n φ
    rw [sub_apply, directionalFunctional_test, valueFunctional_test]
    rfl

/-- Bounded derivatives and small amplitude still allow a moving oscillatory
test to see a nonzero limit. The profile is sin(k s)/k. -/
theorem moving_test (φ : Test) :
    let k := fun n : ℕ => (n : ℝ) + 1
    let u := fun n s => Real.sin (k n*s) / k n
    (∀ n s, |u n s| ≤ (k n)⁻¹ ∧ |deriv (u n) s| ≤ 1) ∧
    (∀ n s, deriv (fun t => u n t * deriv (u n) t) s = Real.cos (2*k n*s)) ∧
    Tendsto (fun n => ∫ x : Space, (φ : Space → ℝ) x * mode (2*k n) x *
      deriv (fun t => u n t * deriv (u n) t) (x 1)) atTop
      (𝓝 ((∫ x, (φ : Space → ℝ) x) / 2)) := by
  intro k u
  have hp (n : ℕ) : 0 < k n := by unfold k; positivity
  have hd (n : ℕ) (s : ℝ) : HasDerivAt (u n) (Real.cos (k n*s)) s := by
    convert (((hasDerivAt_id' s).const_mul (k n)).sin.div_const (k n)) using 1
    have h := hp n
    field_simp
  have he (n : ℕ) (s : ℝ) : deriv (fun t => u n t * deriv (u n) t) s = Real.cos (2*k n*s) := by
    simp_rw [fun t => (hd n t).deriv]
    change deriv (u n * fun t => Real.cos (k n * t)) s = _
    rw [((hd n s).mul ((hasDerivAt_id' s).const_mul (k n)).cos).deriv,
      show 2*k n*s = 2*(k n*s) by ring, Real.cos_two_mul']
    unfold u
    have h := hp n
    field_simp
    ring
  refine ⟨?_,he,?_⟩
  · intro n s
    rw [(hd n s).deriv]
    refine ⟨?_,Real.abs_cos_le_one _⟩
    unfold u
    rw [abs_div,abs_of_pos (hp n),← one_div]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (hp n).le
  have ht : Tendsto (fun n => 4 * k n) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_atTop_mono
      (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) tendsto_natCast_atTop_atTop)
  have h := ((mode_limit φ ht).add_const (∫ x, (φ : Space → ℝ) x)).div_const 2
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with n
  have hi : Integrable (φ : Space → ℝ) := φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2
  have hj : Integrable (fun x => (φ : Space → ℝ) x * mode (4*k n) x) :=
    (φ.property.1.continuous.mul (by unfold mode; fun_prop : Continuous (mode (4*k n)))).integrable_of_hasCompactSupport
      φ.property.2.mul_right
  unfold pairing
  rw [← integral_add hj hi, ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [he]
  unfold mode
  rw [show 4*k n*x 1 = 2*(2*k n*x 1) by ring,Real.cos_two_mul]
  ring

end AnalysisFormalization.CoordinateOscillations
