module

public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonCancellation

@[expose] public section

/-! # Summation of the bad convolutions -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open MeasureTheory Metric Set Function
open scoped ENNReal

theorem measurable_kernelApply (K b : Space → ℂ) (hK : Continuous K) (hb : Measurable b) :
    Measurable (kernelApply K b) := by
  have product_measurable : Measurable (fun z : Space × Space => K (z.1-z.2)*b z.2) :=
    (hK.comp (continuous_fst.sub continuous_snd)).measurable.mul (hb.comp measurable_snd)
  exact product_measurable.stronglyMeasurable.integral_prod_right'.measurable

theorem kernel_split_apply {ι : Type*} [Countable ι] (K : Space → ℂ) (hK : Continuous K)
    (D : ℝ) (hD : ∀ z, ‖K z‖ ≤ D) (f g : Space → ℂ) (hf : Integrable f) (hg : Integrable g)
    (b : ι → Space → ℂ) (hb : ∀ i, Integrable (b i))
    (sumfin : (∑' i, ∫⁻ y, ‖b i y‖ₑ) < ⊤) (eq : ∀ x, g x + ∑' i, b i x = f x) (x : Space) :
    kernelApply K f x = kernelApply K g x + ∑' i, kernelApply K (b i) x := by
  let G (i : ι) (y : Space) := K (x-y) * b i y
  have integrable_G (i : ι) : Integrable (G i) := kernel_integrand K hK D hD (hb i) x
  have mass_bound (i : ι) : (∫⁻ y, ‖G i y‖ₑ) ≤ ENNReal.ofReal D * ∫⁻ y, ‖b i y‖ₑ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    change ‖K (x-y) * b i y‖ₑ ≤ _
    rw [eNorm_mul]
    exact mul_le_mul_left ((ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal (hD _))) _
  have summable_mass : (∑' i, ∫⁻ y, ‖G i y‖ₑ) < ⊤ := by
    apply (tsum_le_tsum mass_bound).trans_lt
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top sumfin
  have split (y : Space) : K (x-y)*f y = K (x-y)*g y + ∑' i, G i y := by
    rw [← eq y, mul_add, tsum_mul_left]
  have integrable_sum : Integrable (fun y => ∑' i, G i y) := by
    apply ((kernel_integrand K hK D hD hf x).sub (kernel_integrand K hK D hD hg x)).congr
    filter_upwards with y
    change K (x-y)*f y - K (x-y)*g y = _
    rw [split, add_sub_cancel_left]
  unfold kernelApply
  simp_rw [split]
  rw [integral_add (kernel_integrand K hK D hD hg x) integrable_sum,
    integral_tsum (fun i => (integrable_G i).aestronglyMeasurable) summable_mass.ne]

theorem bad_sum_exterior {ι : Type*} [Countable ι] (K : Space → ℂ) (hK : Continuous K) (D : ℝ)
    (hD : ∀ z, ‖K z‖ ≤ D) (A : ℝ≥0∞)
    (hA : ∀ h : Space, (∫⁻ z in {z : Space | 2*‖h‖ ≤ ‖z‖}, ‖K (z-h)-K z‖ₑ) ≤ A)
    (b : ι → Space → ℂ) (hm : ∀ i, Measurable (b i)) (hb : ∀ i, Integrable (b i))
    (hz : ∀ i, (∫ y, b i y) = 0) (p : ι → Space) (r : ι → ℝ)
    (hs : ∀ i y, y ∉ closedBall (p i) (4*r i) → b i y = 0) :
    (∫⁻ x in (⋃ i, closedBall (p i) (8*r i))ᶜ, ‖∑' i, kernelApply K (b i) x‖ₑ) ≤
      A * ∑' i, ∫⁻ y, ‖b i y‖ₑ := by
  let omitted := (⋃ i, closedBall (p i) (8*r i))ᶜ
  have each (i : ι) : (∫⁻ x in omitted, ‖kernelApply K (b i) x‖ₑ) ≤ A * ∫⁻ y, ‖b i y‖ₑ :=
    (lintegral_mono_set (compl_subset_compl.mpr (subset_iUnion _ i))).trans
      (kernel_bad_block_exterior K hK D hD A hA _ (hm i) (hb i) (hz i) (p i) (r i) (hs i))
  apply (lintegral_mono fun x => eNorm_tsum_le_tsum_eNorm (f := fun i => kernelApply K (b i) x)).trans
  rw [lintegral_tsum (fun i => (measurable_kernelApply _ _ hK (hm i)).eNorm.aemeasurable), ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum each

end AnalysisFormalization.Analysis.SignedFourierWindow
