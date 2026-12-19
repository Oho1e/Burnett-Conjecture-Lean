module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! # Distribution estimates for weighted level sets -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Analysis.CapFourier

open Filter MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem lp_moment_eq_norm_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hzero : p ≠ 0) (htop : p ≠ ⊤)
    (u : Lp ℂ p μ) :
    (∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂μ) = ENNReal.ofReal (‖u‖ ^ p.toReal) := by
  have exponent := (ENNReal.toReal_pos hzero htop).ne'
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg u) ENNReal.toReal_nonneg, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.memLp u).ne,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hzero htop (Lp.aestronglyMeasurable u),
    ← ENNReal.rpow_mul, one_div_mul_cancel exponent, ENNReal.rpow_one]

theorem lp_indicator_moment {p : ℝ≥0∞} [Fact (1 ≤ p)] (hzero : p ≠ 0) (htop : p ≠ ⊤)
    {u : X → ℂ} (hu : MemLp u p μ) {s : Set X} (hs : MeasurableSet s) :
    ENNReal.ofReal (‖(hu.indicator hs.nullMeasurableSet).toLp (s.indicator u)‖ ^ p.toReal) =
      ∫⁻ x in s, ‖u x‖ₑ ^ p.toReal ∂μ := by
  rw [← lp_moment_eq_norm_rpow hzero htop, ← lintegral_indicator hs]
  apply lintegral_congr_ae
  filter_upwards [(hu.indicator hs.nullMeasurableSet).coeFn_toLp] with x represented
  rw [represented]
  by_cases member : x ∈ s
  · simp [member]
  · simp [member, ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hzero htop)]

theorem lp_tail_weighted_square {p : ℝ≥0∞} [Fact (1 ≤ p)] (hzero : p ≠ 0) (htop : p ≠ ⊤)
    (u : Lp ℂ p μ) {t : ℝ} (ht : 0 < t) :
    (ENNReal.ofReal t) ^ (2 : ℕ) * μ {x | t < ‖u x‖} ≤
      ENNReal.ofReal (t ^ (2 - p.toReal)) * ENNReal.ofReal (‖u‖ ^ p.toReal) := by
  let q := p.toReal
  have subset : {x | t < ‖u x‖} ⊆ {x | ENNReal.ofReal t ≤ ‖u x‖ₑ} := by
    intro x hx
    change ENNReal.ofReal t ≤ ‖u x‖ₑ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (show t ≤ ‖u x‖ from hx.le)
  have tail := mul_meas_ge_le_pow_eLpNorm' μ hzero htop (f := (u : X → ℂ)) (ENNReal.ofReal t)
  rw [← ENNReal.ofReal_toReal (Lp.memLp u).ne, ← Lp.norm_def u,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg u) ENNReal.toReal_nonneg,
    ENNReal.ofReal_rpow_of_nonneg ht.le ENNReal.toReal_nonneg] at tail
  have weighted : ENNReal.ofReal (t ^ q) * μ {x | t < ‖u x‖} ≤ ENNReal.ofReal (‖u‖ ^ q) := calc
    _ ≤ ENNReal.ofReal (t ^ q) * μ {x | ENNReal.ofReal t ≤ ‖u x‖ₑ} := by gcongr
    _ ≤ _ := tail
  have factor : (ENNReal.ofReal t) ^ (2 : ℕ) = ENNReal.ofReal (t ^ (2 - q)) * ENNReal.ofReal (t ^ q) := by
    rw [← ENNReal.ofReal_pow ht.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
      ← Real.rpow_add ht, sub_add_cancel, Real.rpow_two]
  rw [factor, mul_assoc]
  gcongr

theorem cube_moment_eq_halfNorm_layer (u : X → ℂ) (hu : AEStronglyMeasurable u μ) :
    (∫⁻ x, ‖u x‖ₑ ^ (3 : ℕ) ∂μ) =
      24 * ∫⁻ t in Ioi (0 : ℝ), μ {x | 2 * t < ‖u x‖} * (ENNReal.ofReal t) ^ (2 : ℕ) := by
  let half (x : X) := ‖u x‖ / 2
  have measurable : AEMeasurable half μ := hu.norm.aemeasurable.div_const _
  have nonnegative (x : X) : 0 ≤ half x := div_nonneg (norm_nonneg _) (by norm_num)
  have layer := lintegral_comp_eq_lintegral_meas_lt_mul μ (Eventually.of_forall nonnegative) measurable
    (g := fun t : ℝ => t ^ 2) (fun t _ => (continuous_pow 2).intervalIntegrable _ _)
    (Eventually.of_forall (fun t => sq_nonneg t))
  have primitive (x : X) : ‖u x‖ₑ ^ (3 : ℕ) = 24 * ENNReal.ofReal (∫ t in 0..half x, t ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg (u x)), integral_pow,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (24 : ℝ))]
    congr 1
    dsimp only [half]
    ring
  have threshold (t : ℝ) : {x | t < half x} = {x | 2 * t < ‖u x‖} := by
    ext x
    change t < ‖u x‖ / 2 ↔ 2 * t < ‖u x‖
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm t 2]
  simp_rw [primitive]
  rw [lintegral_const_mul' _ _ (by norm_num), layer]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t positive
  rw [threshold t, ENNReal.ofReal_pow positive.le]

end AnalysisFormalization.Analysis.CapFourier
