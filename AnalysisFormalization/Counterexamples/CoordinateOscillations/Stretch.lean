module

public import AnalysisFormalization.Analysis.Cubic.Distribution
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace AnalysisFormalization.CoordinateOscillations
open MeasureTheory Filter
open scoped ContDiff Topology
open CubicExplicit

open Real

def wave (k x : ℝ) := k⁻¹ ^ 2 * sin (k*x)
def stretch (n : ℕ) (x : ℝ) := x + wave n x + wave (exp n) x
def speed (n : ℕ) (x : ℝ) := 1 + (n : ℝ)⁻¹ * cos (n*x) + (exp n)⁻¹ * cos (exp n*x)
def accel (n : ℕ) (x : ℝ) := -sin (n*x) - sin (exp n*x)
def jerk (n : ℕ) (x : ℝ) := -(n : ℝ)*cos (n*x) - exp n*cos (exp n*x)
def component (n : ℕ) (x : ℝ) := speed n x ^ 2 - 1
def gradient (n : ℕ) (x : ℝ) := 2 * speed n x * accel n x
def second (n : ℕ) (x : ℝ) := 2 * accel n x ^ 2 + 2 * speed n x * jerk n x

theorem wave_deriv {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    HasDerivAt (wave k) (k⁻¹ * cos (k*x)) x := by
  convert (((hasDerivAt_id' x).const_mul k).sin.const_mul (k⁻¹ ^ 2)) using 1
  · rfl
  · field_simp

theorem stretch_deriv {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    HasDerivAt (stretch n) (speed n x) x := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  exact ((hasDerivAt_id' x).add (wave_deriv h x)).add (wave_deriv (exp_pos n).ne' x)

theorem speed_deriv {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    HasDerivAt (speed n) (accel n x) x := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have e := (exp_pos n).ne'
  convert ((hasDerivAt_const x (1 : ℝ)).add
    (((hasDerivAt_id' x).const_mul (n : ℝ)).cos.const_mul (n : ℝ)⁻¹)).add
    (((hasDerivAt_id' x).const_mul (exp n)).cos.const_mul (exp n)⁻¹) using 1
  · rfl
  · unfold accel; field_simp; ring

theorem accel_deriv (n : ℕ) (x : ℝ) : HasDerivAt (accel n) (jerk n x) x := by
  convert (((hasDerivAt_id' x).const_mul (n : ℝ)).sin.neg.sub
    ((hasDerivAt_id' x).const_mul (exp n)).sin) using 1
  · rfl
  · unfold jerk; ring

theorem component_deriv {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    HasDerivAt (component n) (gradient n x) x := by
  convert ((speed_deriv hn x).pow 2).sub_const 1 using 1
  · rfl
  · simp [gradient]

theorem gradient_deriv {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    HasDerivAt (gradient n) (second n x) x := by
  convert ((speed_deriv hn x).const_mul 2).mul (accel_deriv n x) using 1
  · rfl
  · unfold second; ring

theorem small {n : ℕ} (hn : 3 ≤ n) :
    0 < (n : ℝ)⁻¹ ∧ (n : ℝ)⁻¹ ≤ 1/3 ∧ (exp n)⁻¹ ≤ (n : ℝ)⁻¹ := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  exact ⟨by positivity, by rw [one_div]; exact inv_anti₀ (by norm_num) h,
    inv_anti₀ hp (by linarith [add_one_le_exp n])⟩

theorem speed_close {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    |speed n x - 1| ≤ 2 * (n : ℝ)⁻¹ := by
  obtain ⟨hp,_,hle⟩ := small hn
  unfold speed
  rw [abs_le]
  obtain ⟨ha,hb⟩ := abs_le.mp (abs_cos_le_one (n*x))
  obtain ⟨hc,hd⟩ := abs_le.mp (abs_cos_le_one (exp n*x))
  have he := inv_pos.mpr (exp_pos (n : ℝ))
  constructor <;> nlinarith

theorem speed_bounds {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    0 < speed n x ∧ speed n x ≤ 2 := by
  obtain ⟨l,u⟩ := abs_le.mp (speed_close hn x)
  constructor <;> linarith [(small hn).2.1]

theorem accel_bound (n : ℕ) (x : ℝ) : |accel n x| ≤ 2 := by
  unfold accel
  exact (abs_sub _ _).trans (by rw [abs_neg]; linarith [abs_sin_le_one (n*x),abs_sin_le_one (exp n*x)])

theorem bounds {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    |component n x| ≤ 6 * (n : ℝ)⁻¹ ∧ |gradient n x| ≤ 8 ∧
      |gradient n x - 2 * accel n x| ≤ 8 * (n : ℝ)⁻¹ := by
  obtain ⟨hp,h⟩ := speed_bounds hn x
  have ha := accel_bound n x
  have hc := speed_close hn x
  have hn' := (small hn).1
  unfold component gradient
  refine ⟨?_,?_,?_⟩
  · rw [show speed n x ^ 2 - 1 = (speed n x - 1)*(speed n x + 1) by ring,
      abs_mul, abs_of_pos (show 0 < speed n x + 1 by linarith)]
    nlinarith
  · rw [abs_mul, abs_of_pos (show 0 < 2 * speed n x by positivity)]
    nlinarith
  · rw [show 2 * speed n x * accel n x - 2 * accel n x = 2 * (speed n x - 1)*accel n x by ring,
      abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [abs_nonneg (speed n x - 1)]

theorem global_stretch {n : ℕ} (hn : 3 ≤ n) :
    ∃ e : ℝ ≃ₜ ℝ, (⇑e) = stretch n ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  have hs : ContDiff ℝ ∞ (stretch n) := by unfold stretch wave; fun_prop
  have hmono : StrictMono (stretch n) := strictMono_of_deriv_pos fun x => by
    rw [(stretch_deriv hn x).deriv]
    exact (speed_bounds hn x).1
  have onto : Function.Surjective (stretch n) := by
    intro y
    let R := (n : ℝ)⁻¹ ^ 2 + (exp n)⁻¹ ^ 2
    have h (x : ℝ) : |stretch n x - x| ≤ R := by
      unfold stretch wave R
      rw [abs_le]
      obtain ⟨h₁,h₂⟩ := abs_le.mp (abs_sin_le_one (n*x))
      obtain ⟨h₃,h₄⟩ := abs_le.mp (abs_sin_le_one (exp n*x))
      constructor <;> nlinarith [sq_nonneg (n : ℝ)⁻¹, sq_nonneg (exp n)⁻¹]
    apply intermediate_value_univ (y-R) (y+R) hs.continuous
    constructor
    · linarith [(abs_le.mp (h (y-R))).2]
    · linarith [(abs_le.mp (h (y+R))).1]
  let e := (StrictMono.orderIsoOfSurjective _ hmono onto).toHomeomorph
  exact ⟨e,rfl,hs,e.contDiff_symm_deriv (fun x => (speed_bounds hn x).1.ne')
    (stretch_deriv hn) hs⟩

theorem at_zero {n : ℕ} (hn : 3 ≤ n) :
    2 * (n : ℝ)⁻¹ ≤ component n 0 ∧
    second n 0 = -2 * (1 + (n : ℝ)⁻¹ + (exp n)⁻¹) * (n + exp n) := by
  have hp := (small hn).1
  have he := inv_pos.mpr (exp_pos (n : ℝ))
  constructor
  · simp only [component, speed, mul_zero, cos_zero, mul_one]
    nlinarith [sq_nonneg ((n : ℝ)⁻¹ + (exp n)⁻¹)]
  · simp [second, accel, jerk, speed]
    ring

theorem no_common_scale (s : ℕ → ℝ) (hs : ∀ᶠ n in atTop, 0 < s n) (A B : ℝ)
    (ha : ∀ᶠ n in atTop, |component n 0| ≤ A * s n) :
    ∀ᶠ n in atTop, B / s n < |second n 0| := by
  have ht : Tendsto (fun n : ℕ => 4 * (exp n / n)) atTop atTop := by
    apply Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 4)
    simpa only [Function.comp_def,pow_one] using
      (Real.tendsto_exp_div_pow_atTop 1).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hs,ha,eventually_ge_atTop 3,ht.eventually (Ioi_mem_atTop (A*B))]
    with n hp h hn hlarge
  have hi := (small hn).1
  obtain ⟨hl,he⟩ := at_zero hn
  have hb : 2 * exp n ≤ |second n 0| := by
    have h' := inv_pos.mpr (exp_pos (n : ℝ))
    rw [he]
    apply le_trans _ (neg_le_abs _)
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ)⁻¹ + (exp n)⁻¹ by positivity)
      (show 0 ≤ (n : ℝ) + exp n by positivity), Nat.cast_nonneg (α := ℝ) n]
  have h₀ := hl.trans ((le_abs_self _).trans h)
  by_contra! hbad
  have hn' : 0 < A * s n := lt_of_lt_of_le (by positivity) h₀
  have h₁ := mul_le_mul h₀ (hb.trans hbad) (by positivity) hn'.le
  have h₂ : A * s n * (B / s n) = A * B := by field_simp
  rw [h₂] at h₁
  change A * B < 4 * (exp n / n) at hlarge
  rw [div_eq_mul_inv] at hlarge
  nlinarith

end AnalysisFormalization.CoordinateOscillations
