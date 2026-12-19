module

public import AnalysisFormalization.Analysis.CubicEnergy.FrequencySplit
public import AnalysisFormalization.Analysis.CubicEnergy.BilinearMultiplier.CMBilinearDualDensity
public import AnalysisFormalization.Analysis.SignedFourierWindow.KernelDualPower

@[expose] public section

/-! # Duality with Schwartz tests at finite conjugate exponents -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit.CMBilinearDual

open AnalysisFormalization.Analysis.SignedFourierWindow
open MeasureTheory Metric Set Filter
open scoped ComplexConjugate ENNReal Topology

private theorem norming_power {p q : ℝ} (hpq : p.HolderConjugate q) {u : E → ℂ}
    (hu : MemLp u (ENNReal.ofReal p) volume) :
    let h := kernelDualPower p u
    MemLp h (ENNReal.ofReal q) volume ∧
      eLpNorm h (ENNReal.ofReal q) volume = (eLpNorm u (ENNReal.ofReal p) volume) ^ (p - 1) ∧
      ‖∫ x, u x * h x‖ₑ = (eLpNorm u (ENNReal.ofReal p) volume) ^ p := by
  intro h
  have positive := hpq.sub_one_pos
  have measurable_u := hu.aestronglyMeasurable
  have power_measurable (r : ℝ) : AEStronglyMeasurable (fun x => ‖u x‖ ^ r) volume :=
    (measurable_u.norm.aemeasurable.pow_const r).aestronglyMeasurable
  have measurable_h : AEStronglyMeasurable h volume :=
    (Complex.continuous_conj.comp_aestronglyMeasurable measurable_u).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (power_measurable (p - 2)))
  have h_norm (x : E) : ‖h x‖ = ‖u x‖ ^ (p - 1) := by
    change ‖conj (u x) * ((‖u x‖ ^ (p - 2) : ℝ) : ℂ)‖ = _
    rw [norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_comm,
      ← Real.rpow_add_one' (norm_nonneg _) (show p - 2 + 1 ≠ 0 by linarith)]
    congr 1
    ring
  have h_size : eLpNorm h (ENNReal.ofReal q) volume =
      (eLpNorm u (ENNReal.ofReal p) volume) ^ (p - 1) := by
    calc
      _ = eLpNorm (fun x => ‖u x‖ ^ (p - 1)) (ENNReal.ofReal q) volume := by
        apply eLpNorm_congr_norm_ae measurable_h (power_measurable (p - 1))
        exact Eventually.of_forall fun x => (h_norm x).trans
          (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm
      _ = _ := by
        rw [eLpNorm_norm_rpow u measurable_u positive, ← ENNReal.ofReal_mul hpq.symm.pos.le,
          mul_comm q, hpq.sub_one_mul_conj]
  have h_mem : MemLp h (ENNReal.ofReal q) volume := memLp_iff.mpr
    (h_size.trans_lt (ENNReal.rpow_lt_top_of_nonneg positive.le hu.eLpNorm_lt_top.ne))
  refine ⟨h_mem, h_size, ?_⟩
  have product (x : E) : u x * h x = ((‖u x‖ ^ p : ℝ) : ℂ) := by
    change u x * (conj (u x) * ((‖u x‖ ^ (p - 2) : ℝ) : ℂ)) = _
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
    congr 1
    have power := Real.rpow_add' (x := ‖u x‖) (y := 2) (z := p - 2) (norm_nonneg _)
      (show 2 + (p - 2) ≠ 0 by linarith [hpq.pos])
    rw [Real.rpow_two, show 2 + (p - 2) = p by ring] at power
    exact power.symm
  have p_ne_zero := (ENNReal.ofReal_pos.mpr hpq.pos).ne'
  have integrable_power : Integrable (fun x => ‖u x‖ ^ p) := by
    simpa only [ENNReal.toReal_ofReal hpq.pos.le] using
      hu.integrable_norm_rpow p_ne_zero ENNReal.ofReal_ne_top
  have nonnegative (x : E) : 0 ≤ ‖u x‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  have integral_eq : (∫ x, u x * h x) = ((∫ x, ‖u x‖ ^ p : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall product)
  rw [integral_eq, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg nonnegative),
    ofReal_integral_eq_lintegral_ofReal integrable_power (Eventually.of_forall nonnegative)]
  have density (x : E) : ENNReal.ofReal (‖u x‖ ^ p) = ‖u x‖ₑ ^ p := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (u x)) hpq.pos.le, ofReal_norm]
  simp_rw [density]
  rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hpq.pos, eLpNorm_eq_eLpNorm' p_ne_zero
    ENNReal.ofReal_ne_top measurable_u, ENNReal.toReal_ofReal hpq.pos.le]

private def lpBilinearTest (P Q : ℝ≥0∞) [Fact (1 ≤ Q)] [ENNReal.HolderConjugate P Q]
    {u : E → ℂ} (hu : MemLp u P volume) : Lp ℂ Q (volume : Measure E) →L[ℂ] ℂ := by
  let pair : Lp ℂ Q (volume : Measure E) →ₗ[ℂ] ℂ :=
    { toFun := fun h => ∫ x, u x * h x
      map_add' := by
        intro a b
        change (∫ x, u x * (a + b) x) = (∫ x, u x * a x) + ∫ x, u x * b x
        have ia : Integrable (fun x => u x * a x) := hu.integrable_mul (Lp.memLp a)
        have ib : Integrable (fun x => u x * b x) := hu.integrable_mul (Lp.memLp b)
        rw [← integral_add ia ib]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add a b] with x hx
        simp only [hx, Pi.add_apply, mul_add]
      map_smul' := by
        intro c a
        change (∫ x, u x * (c • a) x) = c * ∫ x, u x * a x
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c a] with x hx
        simp only [hx, Pi.smul_apply, smul_eq_mul]
        ring }
  refine pair.mkContinuous (eLpNorm u P volume).toReal fun h => ?_
  change ‖∫ x, u x * h x‖ ≤ (eLpNorm u P volume).toReal * ‖h‖
  have measurable_u := hu.aestronglyMeasurable
  have measurable_product : AEStronglyMeasurable (u • (h : E → ℂ)) volume :=
    measurable_u.smul (Lp.aestronglyMeasurable h)
  have bound : ‖∫ x, u x * h x‖ₑ ≤ eLpNorm u P volume * eLpNorm (h : E → ℂ) Q volume := by
    calc
      _ ≤ ∫⁻ x, ‖u x * h x‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ = eLpNorm (u • (h : E → ℂ)) 1 volume :=
        (eLpNorm_one_eq_lintegral_eNorm measurable_product).symm
      _ ≤ _ := eLpNorm_smul_le_mul_eLpNorm measurable_u (Lp.aestronglyMeasurable h)
  rw [← Lp.eNorm_def] at bound
  simpa only [toReal_eNorm, ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hu.eLpNorm_lt_top.ne eNorm_ne_top) bound

theorem eLpNorm_le_of_schwartz_pairing {p q : ℝ} (hpq : p.HolderConjugate q)
    {u : E → ℂ} (hu : MemLp u (ENNReal.ofReal p) volume) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (tests : ∀ h : SchwartzMap E ℂ, ‖∫ x, u x * h x‖ₑ ≤
      C * eLpNorm (h : E → ℂ) (ENNReal.ofReal q) volume) :
    eLpNorm u (ENNReal.ofReal p) volume ≤ C := by
  let P := ENNReal.ofReal p
  let Q := ENNReal.ofReal q
  let _ : Fact (1 ≤ Q) := ⟨by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hpq.symm.lt.le⟩
  let _ : ENNReal.HolderConjugate P Q := hpq.ennrealOfReal
  let pair := lpBilinearTest P Q hu
  have agree (h : E → ℂ) (hh : MemLp h Q volume) :
      pair (hh.toLp h) = ∫ x, u x * h x := by
    change (∫ x, u x * hh.toLp h x) = ∫ x, u x * h x
    apply integral_congr_ae
    filter_upwards [hh.coeFn_toLp] with x hx
    rw [hx]
  have bound (h : Lp ℂ Q (volume : Measure E)) : ‖pair h‖ ≤ C.toReal * ‖h‖ := by
    have dense := schwartz_toLp_denseRange (V := E) Q ENNReal.ofReal_ne_top
    apply dense.induction_on (p := fun a => ‖pair a‖ ≤ C.toReal * ‖a‖) h
    · exact isClosed_le pair.continuous.norm (continuous_const.mul continuous_norm)
    · intro g
      rw [show pair (g.toLp Q volume) = _ from agree (g : E → ℂ) (g.memLp Q volume), SchwartzMap.norm_toLp]
      simpa only [toReal_eNorm, ENNReal.toReal_mul] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top hC (g.memLp Q volume).eLpNorm_lt_top.ne) (tests g)
  let h := kernelDualPower p u
  let N := eLpNorm u P volume
  obtain ⟨hh, h_norm, h_pair⟩ := norming_power hpq hu
  have tested := bound (hh.toLp h)
  rw [agree h hh, Lp.norm_toLp] at tested
  have bound_e : ‖∫ x, u x * h x‖ₑ ≤ C * eLpNorm h Q volume := by
    apply (ENNReal.toReal_le_toReal eNorm_ne_top (ENNReal.mul_ne_top hC hh.eLpNorm_lt_top.ne)).mp
    simpa only [toReal_eNorm, ENNReal.toReal_mul] using tested
  have moment : N ^ p ≤ C * N ^ (p - 1) :=
    h_pair.symm.le.trans (bound_e.trans_eq (congrArg (C * ·) h_norm))
  change N ≤ C
  by_cases hz : N = 0
  · rw [hz]
    exact zero_le
  have positive := ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hz) hpq.sub_one_pos.le
  have finite := ENNReal.rpow_lt_top_of_nonneg hpq.sub_one_pos.le hu.eLpNorm_lt_top.ne
  have split : N * N ^ (p - 1) = N ^ p := by
    have add := ENNReal.rpow_add_of_nonneg (x := N) 1 (p - 1) (by norm_num) hpq.sub_one_pos.le
    rw [ENNReal.rpow_one, show 1 + (p - 1) = p by ring] at add
    exact add.symm
  exact (ENNReal.mul_le_mul_iff_left positive.ne' finite.ne).mp (split.le.trans moment)

theorem memLp_of_compact_schwartz_pairing {p q : ℝ} (hpq : p.HolderConjugate q)
    {u : E → ℂ} (hu : ∀ n : ℕ, MemLp u (ENNReal.ofReal p) ((volume : Measure E).restrict (closedBall 0 n)))
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (tests : ∀ h : SchwartzMap E ℂ, HasCompactSupport (h : E → ℂ) →
      ‖∫ x, u x * h x‖ₑ ≤ C * eLpNorm (h : E → ℂ) (ENNReal.ofReal q) volume) :
    MemLp u (ENNReal.ofReal p) volume ∧ eLpNorm u (ENNReal.ofReal p) volume ≤ C := by
  let P := ENNReal.ofReal p
  let b (n : ℕ) : ContDiffBump (0 : E) :=
    ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩
  let ψ (n : ℕ) := schwartzBump (b n)
  let w (n : ℕ) : E → ℂ := fun x => u x * ψ n x
  have bound_one (n : ℕ) (x : E) : ‖ψ n x‖ ≤ 1 := by
    rw [schwartzBump_apply, Complex.norm_real, Real.norm_of_nonneg (b n).nonneg]
    exact (b n).le_one
  have local_mem (n : ℕ) : MemLp (w n) P volume := by
    let S := closedBall (0 : E) (↑(n + 2 : ℕ) : ℝ)
    have hi : MemLp (S.indicator u) P volume :=
      (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr (hu (n + 2))
    have cutoff_mem : MemLp (fun x => S.indicator u x * ψ n x) P volume :=
      hi.fun_mul ((ψ n).memLp_top volume)
    apply cutoff_mem.ae_eq
    filter_upwards with x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
    · have outside : (b n).rOut ≤ dist x 0 := by
        change (n : ℝ) + 2 ≤ dist x 0
        exact (lt_of_not_ge (by
          simpa only [S, mem_closedBall, Nat.cast_add, Nat.cast_ofNat] using hx)).le
      have hz : ψ n x = 0 := by
        rw [schwartzBump_apply, (b n).zero_of_le_dist outside, Complex.ofReal_zero]
      simp only [w, hz, mul_zero]
  have uniform (n : ℕ) : eLpNorm (w n) P volume ≤ C := by
    apply eLpNorm_le_of_schwartz_pairing hpq (local_mem n) hC
    intro h
    let g := SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (ψ n).hasTemperateGrowth h
    have compact_ψ : HasCompactSupport (ψ n : E → ℂ) := by
      change HasCompactSupport (fun x : E => (b n x : ℂ))
      exact (b n).hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    have compact_g : HasCompactSupport (g : E → ℂ) := by
      change HasCompactSupport ((h : E → ℂ) * (ψ n : E → ℂ))
      exact compact_ψ.mul_left
    have smaller : eLpNorm (g : E → ℂ) (ENNReal.ofReal q) volume ≤
        eLpNorm (h : E → ℂ) (ENNReal.ofReal q) volume := by
      apply eLpNorm_mono g.continuous.aestronglyMeasurable
      intro x
      change ‖h x * ψ n x‖ ≤ ‖h x‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (bound_one n x)
    have pairing : (∫ x, w n x * h x) = ∫ x, u x * g x := by
      apply integral_congr_ae
      filter_upwards with x
      change u x * ψ n x * h x = u x * (h x * ψ n x)
      ring
    rw [pairing]
    exact (tests g compact_g).trans (mul_le_mul_right smaller C)
  have convergence : ∀ᵐ x ∂(volume : Measure E), Tendsto (fun n => w n x) atTop (𝓝 (u x)) := by
    filter_upwards with x
    obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    have hcast : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have inside : x ∈ closedBall 0 (b n).rIn := mem_closedBall_iff_norm.mpr (by
      simp only [sub_zero]
      change ‖x‖ ≤ (n : ℝ) + 1
      linarith)
    simp only [w, ψ, schwartzBump_apply, (b n).one_of_mem_closedBall inside, Complex.ofReal_one, mul_one]
  have measurable_w (n : ℕ) : AEStronglyMeasurable (w n) volume := (local_mem n).aestronglyMeasurable
  have measurable_u := aestronglyMeasurable_of_tendsto_ae atTop measurable_w convergence
  have bound : eLpNorm u P volume ≤ C :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm measurable_w u measurable_u convergence).trans
      ((liminf_le_liminf (Eventually.of_forall uniform)).trans_eq (liminf_const _))
  exact ⟨memLp_iff.mpr (bound.trans_lt hC.lt_top), bound⟩

theorem memLp_of_schwartz_pairing {p q : ℝ} (hpq : p.HolderConjugate q)
    {u : E → ℂ} (hu : Continuous u) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (tests : ∀ h : SchwartzMap E ℂ, ‖∫ x, u x * h x‖ₑ ≤
      C * eLpNorm (h : E → ℂ) (ENNReal.ofReal q) volume) :
    MemLp u (ENNReal.ofReal p) volume ∧ eLpNorm u (ENNReal.ofReal p) volume ≤ C := by
  apply memLp_of_compact_schwartz_pairing hpq (fun n => ?_) hC (fun h _ => tests h)
  let S := closedBall (0 : E) (n : ℝ)
  obtain ⟨M, bound_M⟩ : BddAbove ((fun x => ‖u x‖) '' S) :=
    (isCompact_closedBall (0 : E) (n : ℝ)).bddAbove_image hu.norm.continuousOn
  let _ : IsFiniteMeasure ((volume : Measure E).restrict S) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have bounded : MemLp u ⊤ ((volume : Measure E).restrict S) :=
    memLp_top_of_bound hu.aestronglyMeasurable M
      ((ae_restrict_mem measurableSet_closedBall).mono fun x hx => bound_M (mem_image_of_mem _ hx))
  exact bounded.mono_exponent le_top

end AnalysisFormalization.A02.FrequencySplit.CMBilinearDual
