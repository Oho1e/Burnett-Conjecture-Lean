module

public import AnalysisFormalization.Analysis.CubicEnergy.CompleteEnergy.QuantitativeWindowLp
public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.MikhlinIntersection

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open AnalysisFormalization.Analysis.SignedFourierWindow
open Finset MeasureTheory Filter Metric AnalysisFormalization.Fourier
open scoped Topology ContDiff ENNReal

private theorem normalized_multiplier_bound (p : ℝ) (hp : 1<p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (m : E → ℝ), ContDiffOn ℝ ∞ m {ξ | ξ ≠ 0} →
      (∀ t : ℝ, 0<t → ∀ ξ, m (t • ξ) = m ξ) →
      (∀ n : ℕ, n ≤ 6 → ∀ ξ ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ n m ξ‖ ≤ 1) →
      ∀ (M : BoundedSymbol E), (∀ ξ, M ξ = (m ξ : ℂ)) →
      ∀ (f : E → ℂ) (hf : MemLp f 2 volume), MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (fourierMultiplier M (hf.toLp f) : E → ℂ) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨B, B_nonneg, kernelBudget⟩ := mikhlin_profile_kernel_bounds
  obtain ⟨C, C_finite, uniform⟩ := unmodulated_window_all_Lp B B_nonneg p hp
  refine ⟨C, C_finite, ?_⟩
  intro m hm hom budget M hM f hf hf_p
  obtain ⟨a, formula, compact, support⟩ := mikhlin_profile_exists m hm
  obtain ⟨amplitude, moment, gradient⟩ := kernelBudget m hm hom 1 zero_le_one budget a formula support
  let t (N : ℕ) := ((2 : ℝ)^N)⁻¹
  have t_pos (N : ℕ) : 0 < t N := inv_pos.mpr (pow_pos (by norm_num) _)
  let I (N : ℕ) := range (N + N)
  let A (n : ℕ) := mikhlinBands a support (t n) (t_pos n) (I n)
  let F := hf.toLp f
  have eventually_exact : ∀ᵐ ξ ∂(volume : Measure E), ∀ᶠ N : ℕ in atTop, A N ξ = M ξ := by
    filter_upwards [(Set.countable_singleton (0 : E)).ae_notMem volume] with ξ hξ
    filter_upwards [mikhlin_scale_partition m hom a formula ξ hξ] with n hn
    simpa only [A, t, I, mikhlinBands_eval, hM, bandFactor] using hn
  have L2limit := mikhlin_strong_L2 M A (2 * SchwartzMap.seminorm ℝ 0 0 a)
    (fun n ξ => (A n).norm_le ξ) eventually_exact F
  obtain ⟨ns, _, pointwise⟩ := (tendstoInMeasure_of_tendsto_Lp L2limit).exists_seq_tendsto_ae
  have finite_window_bound (n : ℕ) :
      eLpNorm (fourierMultiplier (A n) F : E → ℂ) (ENNReal.ofReal p) volume ≤
        C * eLpNorm f (ENNReal.ofReal p) volume := by
    rw [eLpNorm_congr_ae (mikhlinBands_all_L2 a compact support (t n) (t_pos n) (I n) f hf)]
    simp only [mul_one] at amplitude moment gradient
    exact uniform a compact support amplitude moment gradient (t n) (t_pos n) (I n) f hf_p
  have lower := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p)
    (fun n => Lp.aestronglyMeasurable (fourierMultiplier (A (ns n)) F))
    (fourierMultiplier M F : E → ℂ) (Lp.aestronglyMeasurable (fourierMultiplier M F)) pointwise
  exact lower.trans ((liminf_le_liminf (Eventually.of_forall fun n => finite_window_bound (ns n))).trans_eq
    (liminf_const _))

private theorem zero_on_puncture (m : E → ℝ)
    (hh : ∀ t : ℝ, 0<t → ∀ ξ, m (t • ξ) = m ξ)
    (jet : ∀ ξ ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ 0 m ξ‖ ≤ 0)
    (ξ : E) (hx : ξ ≠ 0) : m ξ = 0 := by
  have norm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hx
  let u := ‖ξ‖⁻¹ • ξ
  have unit : u ∈ sphere (0 : E) 1 := by
    rw [mem_sphere, dist_zero_right]
    change ‖‖ξ‖⁻¹ • ξ‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr norm_pos.le), inv_mul_cancel₀ norm_pos.ne']
  have zero := jet u unit
  rw [norm_iteratedFDeriv_zero, norm_le_zero_iff] at zero
  calc
    m ξ = m u := (hh _ (inv_pos.mpr norm_pos) ξ).symm
    _ = 0 := zero

private theorem fourierMultiplier_zero_of_ae (M : BoundedSymbol E)
    (h : ∀ᵐ ξ ∂(volume : Measure E), M ξ = 0) (F : ComplexL2 E) :
    fourierMultiplier M F = 0 := by
  apply fourierL2Equiv.injective
  rw [fourier_fourierMultiplier, map_zero]
  apply Lp.ext
  filter_upwards [h, symbolL2_ae M (fourierL2Equiv F), Lp.coeFn_zero ℂ 2 (volume : Measure E)]
    with ξ hM out zero
  simp only [out, hM, zero_mul, zero, Pi.zero_apply]

private theorem fourierMultiplier_smul_of_eq (M N : BoundedSymbol E) (c : ℂ)
    (h : ∀ ξ, M ξ = c * N ξ) (F : ComplexL2 E) :
    fourierMultiplier M F = c • fourierMultiplier N F := by
  apply fourierL2Equiv.injective
  rw [map_smul, fourier_fourierMultiplier, fourier_fourierMultiplier]
  apply Lp.ext
  let v := fourierL2Equiv F
  filter_upwards [symbolL2_ae M v, symbolL2_ae N v, Lp.coeFn_smul c (symbolL2 N v)] with ξ hM hN hs
  change symbolL2 M v ξ = (c • symbolL2 N v) ξ
  rw [hM, hs, Pi.smul_apply, hN, h ξ, smul_eq_mul, mul_assoc]

/-- The degree-zero multiplier on the intersection of L² and Lᵖ is
bounded by its sphere seminorms through order six. -/
theorem homogeneous_multiplier_intersection_sphere_bound (p : ℝ) (hp : 1<p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (m : E → ℝ), ContDiffOn ℝ ∞ m {ξ | ξ ≠ 0} →
      (∀ t : ℝ, 0<t → ∀ ξ, m (t • ξ) = m ξ) → ∀ D : ℝ, 0 ≤ D →
      (∀ n : ℕ, n ≤ 6 → ∀ ξ ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ n m ξ‖ ≤ D) →
      ∀ (M : BoundedSymbol E), (∀ ξ, M ξ = (m ξ : ℂ)) →
      ∀ (f : E → ℂ) (hf : MemLp f 2 volume), MemLp f (ENNReal.ofReal p) volume →
        MemLp (fourierMultiplier M (hf.toLp f) : E → ℂ) (ENNReal.ofReal p) volume ∧
        eLpNorm (fourierMultiplier M (hf.toLp f) : E → ℂ) (ENNReal.ofReal p) volume ≤
          C * ENNReal.ofReal D * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, C_finite, normalized⟩ := normalized_multiplier_bound p hp
  refine ⟨C, C_finite, ?_⟩
  intro m hm hom D hD jet M hM f hf hf_p
  let F := hf.toLp f
  have estimate : eLpNorm (fourierMultiplier M F : E → ℂ) (ENNReal.ofReal p) volume ≤
      C * ENNReal.ofReal D * eLpNorm f (ENNReal.ofReal p) volume := by
    by_cases D_zero : D = 0
    · have ae_zero : ∀ᵐ ξ ∂(volume : Measure E), M ξ = 0 := by
        filter_upwards [(Set.countable_singleton (0 : E)).ae_notMem volume] with ξ hξ
        rw [hM, zero_on_puncture m hom (fun u hu => by simpa only [D_zero] using jet 0 (by decide) u hu)
          ξ hξ, Complex.ofReal_zero]
      rw [fourierMultiplier_zero_of_ae M ae_zero F, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 (volume : Measure E))]
      simp only [eLpNorm_zero]
      exact zero_le
    have D_pos : 0 < D := lt_of_le_of_ne hD (Ne.symm D_zero)
    let m' (ξ : E) := D⁻¹ • m ξ
    have smooth : ContDiffOn ℝ ∞ m' {ξ | ξ ≠ 0} := hm.const_smul D⁻¹
    have homogeneous (t : ℝ) (ht : 0 < t) (ξ : E) : m' (t • ξ) = m' ξ := by
      simp only [m', hom t ht ξ]
    have unit_bound (n : ℕ) (hn : n ≤ 6) (ξ : E) (hξ : ξ ∈ sphere (0 : E) 1) :
        ‖iteratedFDeriv ℝ n m' ξ‖ ≤ 1 := by
      have ξ_ne : ξ ≠ 0 := ne_of_mem_sphere hξ (by norm_num)
      have smoothAt : ContDiffAt ℝ ∞ m ξ :=
        hm.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds ξ_ne)
      have smooth_n : ContDiffAt ℝ n m ξ := smoothAt.of_le (by exact_mod_cast le_top)
      change ‖iteratedFDeriv ℝ n (fun u => D⁻¹ • m u) ξ‖ ≤ 1
      rw [iteratedFDeriv_const_smul_apply' smooth_n, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD)]
      exact (mul_le_mul_of_nonneg_left (jet n hn ξ hξ) (inv_nonneg.mpr hD)).trans_eq
        (inv_mul_cancel₀ D_zero)
    let N : BoundedSymbol E := {
      toFun := fun ξ => ((D⁻¹ : ℝ) : ℂ) * M ξ
      measurable := aestronglyMeasurable_const.mul M.measurable
      bound := D⁻¹ * M.bound
      bound_nonneg := mul_nonneg (inv_nonneg.mpr hD) M.bound_nonneg
      norm_le := fun ξ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hD)]
        exact mul_le_mul_of_nonneg_left (M.norm_le ξ) (inv_nonneg.mpr hD) }
    have formula (ξ : E) : N ξ = (m' ξ : ℂ) := by
      change ((D⁻¹ : ℝ) : ℂ) * M ξ = ((D⁻¹ * m ξ : ℝ) : ℂ)
      rw [hM, Complex.ofReal_mul]
    have scale (ξ : E) : M ξ = (D : ℂ) * N ξ := by
      change _ = (D : ℂ) * (((D⁻¹ : ℝ) : ℂ) * M ξ)
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ D_pos.ne', Complex.ofReal_one, one_mul]
    have norm_eq : ‖(D : ℂ)‖ₑ = ENNReal.ofReal D := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hD]
    have small := normalized m' smooth homogeneous unit_bound N formula f hf hf_p
    rw [fourierMultiplier_smul_of_eq M N D scale F, eLpNorm_congr_ae (Lp.coeFn_smul (D : ℂ) _)]
    calc
      _ ≤ ‖(D : ℂ)‖ₑ * eLpNorm (fourierMultiplier N F : E → ℂ) (ENNReal.ofReal p) volume :=
        eLpNorm_const_smul_le
      _ ≤ ‖(D : ℂ)‖ₑ * (C * eLpNorm f (ENNReal.ofReal p) volume) := mul_le_mul_right small _
      _ = _ := by rw [norm_eq]; ring
  refine ⟨memLp_iff.mpr (estimate.trans_lt ?_), estimate⟩
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top C_finite ENNReal.ofReal_lt_top) hf_p.eLpNorm_lt_top

end AnalysisFormalization.A02.FrequencySplit
