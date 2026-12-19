module

public import AnalysisFormalization.Analysis.CubicEnergy.FrequencySplit

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace AnalysisFormalization.A02.FrequencySplit

open Filter Set AnalysisFormalization.RicciSymbol
open scoped Topology ContDiff

private theorem lowWeight_contDiffAt {p : E × E} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : E × E => lowWeight q.1 q.2) p :=
  (lowWeight_contDiffOn p hp).contDiffAt ((isClosed_singleton.isOpen_compl : IsOpen ({0}ᶜ : Set (E × E))).mem_nhds hp)

/-- A neighborhood of the entire nonzero second-frequency axis has zero high cutoff. -/
theorem eventually_lowWeight_one {p : E × E} (hη : p.1 = 0) (hp : p ≠ 0) :
    ∀ᶠ q : E × E in 𝓝 p, lowWeight q.1 q.2 = 1 := by
  have hξ : p.2 ≠ 0 := fun h => hp (Prod.ext hη h)
  have hlt : 8 * ‖p.1‖ < ‖p.2‖ := by simpa [hη] using norm_pos_iff.mpr hξ
  have openRegion : IsOpen {q : E × E | 8 * ‖q.1‖ < ‖q.2‖} :=
    isOpen_lt (continuous_const.mul continuous_fst.norm) continuous_snd.norm
  have hnb := openRegion.mem_nhds hlt
  filter_upwards [hnb] with q hq
  have hqξ : q.2 ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (by positivity) hq)
  exact lowWeight_eq_one hqξ hq.le

theorem high_frequency_separation {η ξ : E} (h : 1-lowWeight η ξ ≠ 0) :
    (‖η‖+‖ξ‖)/9 ≤ ‖η‖ := by
  suffices ‖ξ‖ ≤ 8 * ‖η‖ by linarith
  by_contra! reverse
  have nonzero : ξ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (by positivity) reverse)
  apply h
  rw [lowWeight_eq_one nonzero reverse.le, sub_self]

private theorem high_contDiffAt (f : E × E → ℝ) (hf : ContDiff ℝ ∞ f) {p : E × E} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : E × E => (1-lowWeight q.1 q.2)*f q / ‖q.1‖) p := by
  by_cases hη : p.1 = 0
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    exact (eventually_lowWeight_one hη hp).mono fun q hq => by simp [hq]
  · exact ((contDiffAt_const.sub (lowWeight_contDiffAt hp)).mul hf.contDiffAt).div
      (contDiffAt_fst.norm ℝ hη) (norm_ne_zero_iff.mpr hη)

theorem productSymbol_contDiffOn (j : Index) :
    ContDiffOn ℝ ∞ (fun p : E × E => productSymbol j p.1 p.2) {p | p ≠ 0} := by
  intro p hp
  exact (high_contDiffAt (fun q => (q.1+q.2) j)
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (contDiff_fst.add contDiff_snd)) hp).contDiffWithinAt

theorem inputSymbol_contDiffOn (j : Index) :
    ContDiffOn ℝ ∞ (fun p : E × E => inputSymbol j p.1 p.2) {p | p ≠ 0} := by
  intro p hp
  exact (high_contDiffAt (fun q => q.2 j)
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd) hp).contDiffWithinAt

theorem highSymbols_scale (j : Index) (t : ℝ) (ht : 0 < t) (η ξ : E) :
    productSymbol j (t • η) (t • ξ) = productSymbol j η ξ ∧
    inputSymbol j (t • η) (t • ξ) = inputSymbol j η ξ := by
  have scale_ratio (z : E) :
      (1 - lowWeight (t • η) (t • ξ)) * (t • z) j / ‖t • η‖ =
        (1 - lowWeight η ξ) * z j / ‖η‖ := by
    have component : (t • z) j = t * z j := rfl
    rw [lowWeight_scale t ht, norm_smul, Real.norm_eq_abs, abs_of_pos ht, component,
      mul_left_comm _ t, mul_div_mul_left _ _ ht.ne']
  refine ⟨?_, scale_ratio ξ⟩
  simpa only [productSymbol, smul_add] using scale_ratio (η + ξ)

theorem homogeneous_value_zero {b : E → ℝ}
    (hb : ∀ (t : ℝ), 0 < t → ∀ z, b (t • z) = t * b z) : b 0 = 0 := by
  have h := hb 2 (by norm_num) 0
  rw [smul_zero] at h
  linarith

theorem angularComponent_contDiffOn (b : E → ℝ) (hb : ContDiffOn ℝ ∞ b {x | x ≠ 0}) (j : Index) :
    ContDiffOn ℝ ∞ (angularComponent b j) {x | x ≠ 0} := by
  exact (hb.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn).div
    (contDiff_norm_sq ℝ).contDiffOn (fun x hx => pow_ne_zero _ (norm_ne_zero_iff.mpr hx))

theorem angularComponent_scale {b : E → ℝ}
    (hb : ∀ (t : ℝ), 0 < t → ∀ z, b (t • z) = t * b z)
    (j : Index) (t : ℝ) (ht : 0 < t) (z : E) :
    angularComponent b j (t • z) = angularComponent b j z := by
  have component : (t • z) j = t * z j := rfl
  simp only [angularComponent, hb t ht, component, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow]
  rw [show (t * b z) * (t * z j) = t ^ 2 * (b z * z j) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne')]

end AnalysisFormalization.A02.FrequencySplit
