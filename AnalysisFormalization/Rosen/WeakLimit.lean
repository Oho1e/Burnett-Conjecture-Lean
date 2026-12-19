module

public import AnalysisFormalization.Rosen.Screen
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-! # Lower semicontinuity of the screen energy and the vacuum trace equation -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.RosenGeneralLSC

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff

section Matrices

variable {ι : Type*} [Fintype ι]

def frameEnergy (A : Matrix ι ι ℝ) : ℝ := ∑ k : ι × ι, (A k.1 k.2)^2

def framePair (A B : Matrix ι ι ℝ) : ℝ := ∑ k : ι × ι, A k.1 k.2 * B k.1 k.2

theorem frameEnergy_eq_nested (A : Matrix ι ι ℝ) :
    frameEnergy A = ∑ i, ∑ j, A i j ^ 2 := by
  simp [frameEnergy, Fintype.sum_prod_type]

theorem frameEnergy_nonneg (A : Matrix ι ι ℝ) : 0 ≤ frameEnergy A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frameEnergy_sub (A B : Matrix ι ι ℝ) :
    frameEnergy (A - B) = frameEnergy A - 2 * framePair A B + frameEnergy B := by
  unfold frameEnergy framePair
  simp only [Matrix.sub_apply, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by ring

def LocalMatrixWeakStar (U : Set ℝ) (A : ℕ → ℝ → Matrix ι ι ℝ)
    (B : ℝ → Matrix ι ι ℝ) : Prop :=
  ∀ K : Set ℝ, IsCompact K → K ⊆ U → ∀ w : ℝ → ℝ,
    IntegrableOn w K → ∀ i j : ι,
      Tendsto (fun n => ∫ u in K, w u * A n u i j) atTop
        (𝓝 (∫ u in K, w u * B u i j))

theorem continuousOn_frameEnergy {U : Set ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hA : ∀ i j, ContinuousOn (fun u => A u i j) U) :
    ContinuousOn (fun u => frameEnergy (A u)) U :=
  continuousOn_finsetSum Finset.univ fun k _ => (hA k.1 k.2).pow 2

theorem continuousOn_framePair {U : Set ℝ} (A B : ℝ → Matrix ι ι ℝ)
    (hA : ∀ i j, ContinuousOn (fun u => A u i j) U)
    (hB : ∀ i j, ContinuousOn (fun u => B u i j) U) :
    ContinuousOn (fun u => framePair (A u) (B u)) U :=
  continuousOn_finsetSum Finset.univ fun k _ => (hA k.1 k.2).mul (hB k.1 k.2)

theorem weighted_frame_lsc_of_cross_pairings {U K : Set ℝ} (hK : IsCompact K) (hKU : K ⊆ U)
    (A : ℕ → ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι ι ℝ)
    (hA : ∀ n i j, ContinuousOn (fun u => A n u i j) U)
    (hB : ∀ i j, ContinuousOn (fun u => B u i j) U)
    (θ : ℝ → ℝ) (hθ : ContinuousOn θ K) (hθ0 : ∀ u ∈ K, 0 ≤ θ u)
    (hLimitCross : ∀ k : ι × ι,
      Tendsto (fun n => ∫ u in K, θ u * B u k.1 k.2 * A n u k.1 k.2) atTop
        (𝓝 (∫ u in K, θ u * B u k.1 k.2 * B u k.1 k.2)))
    (q : ℝ) (hq : Tendsto (fun n => ∫ u in K, θ u * frameEnergy (A n u)) atTop (𝓝 q)) :
    (∫ u in K, θ u * frameEnergy (B u)) ≤ q := by
  let μ : Measure ℝ := volume.restrict K
  let energyₙ (n : ℕ) (u : ℝ) := θ u * frameEnergy (A n u)
  let energy (u : ℝ) := θ u * frameEnergy (B u)
  let cross (n : ℕ) (u : ℝ) := θ u * framePair (A n u) (B u)
  have entryₙ (n : ℕ) (i j : ι) := (hA n i j).mono hKU
  have entry (i j : ι) := (hB i j).mono hKU
  have energyₙ_int (n : ℕ) : Integrable (energyₙ n) μ :=
    (hθ.mul (continuousOn_frameEnergy (A n) (entryₙ n))).integrableOn_compact hK
  have energy_int : Integrable energy μ :=
    (hθ.mul (continuousOn_frameEnergy B entry)).integrableOn_compact hK
  have cross_int (n : ℕ) : Integrable (cross n) μ :=
    (hθ.mul (continuousOn_framePair (A n) B (entryₙ n) entry)).integrableOn_compact hK
  have cross_sum (n : ℕ) : (∫ u, cross n u ∂μ) =
      ∑ k : ι × ι, ∫ u, θ u * B u k.1 k.2 * A n u k.1 k.2 ∂μ := by
    have expand (u : ℝ) : cross n u = ∑ k : ι × ι, θ u * B u k.1 k.2 * A n u k.1 k.2 := by
      simp only [cross, framePair, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [expand]
    apply integral_finsetSum
    intro k _
    exact ((hθ.mul (entry k.1 k.2)).mul (entryₙ n k.1 k.2)).integrableOn_compact hK
  have energy_sum : (∫ u, energy u ∂μ) =
      ∑ k : ι × ι, ∫ u, θ u * B u k.1 k.2 * B u k.1 k.2 ∂μ := by
    have expand (u : ℝ) : energy u = ∑ k : ι × ι, θ u * B u k.1 k.2 * B u k.1 k.2 := by
      simp only [energy, frameEnergy, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [expand]
    apply integral_finsetSum
    intro k _
    exact ((hθ.mul (entry k.1 k.2)).mul (entry k.1 k.2)).integrableOn_compact hK
  have cross_limit : Tendsto (fun n => ∫ u, cross n u ∂μ) atTop (𝓝 (∫ u, energy u ∂μ)) := by
    simp_rw [cross_sum, energy_sum]
    exact tendsto_finsetSum _ fun k _ => hLimitCross k
  have nonnegative (n : ℕ) : 0 ≤
      (∫ u, energyₙ n u ∂μ) - 2 * (∫ u, cross n u ∂μ) + ∫ u, energy u ∂μ := by
    have pointwise : ∀ᵐ u ∂μ, 0 ≤ θ u * frameEnergy (A n u - B u) := by
      filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with u hu
      exact mul_nonneg (hθ0 u hu) (frameEnergy_nonneg _)
    have expansion (u : ℝ) :
        θ u * frameEnergy (A n u - B u) = (energyₙ n u - 2 * cross n u) + energy u := by
      simp only [frameEnergy_sub, energyₙ, cross, energy]
      ring
    have weighted_square := integral_nonneg_of_ae pointwise
    simp_rw [expansion] at weighted_square
    have add_integral := integral_add ((energyₙ_int n).sub ((cross_int n).const_mul 2)) energy_int
    have sub_integral := integral_sub (energyₙ_int n) ((cross_int n).const_mul 2)
    simp only [Pi.sub_apply] at add_integral sub_integral
    rw [add_integral, sub_integral, integral_const_mul] at weighted_square
    exact weighted_square
  have limit : Tendsto (fun n =>
      (∫ u, energyₙ n u ∂μ) - 2 * (∫ u, cross n u ∂μ) + ∫ u, energy u ∂μ) atTop
      (𝓝 (q - 2 * (∫ u, energy u ∂μ) + ∫ u, energy u ∂μ)) :=
    (hq.sub (cross_limit.const_mul 2)).add tendsto_const_nhds
  have limit_nonnegative := ge_of_tendsto limit (Eventually.of_forall nonnegative)
  change (∫ u, energy u ∂μ) ≤ q
  linarith

theorem weighted_frame_lsc_on_compact {U K : Set ℝ} (hK : IsCompact K) (hKU : K ⊆ U)
    (A : ℕ → ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι ι ℝ)
    (hA : ∀ n i j, ContinuousOn (fun u => A n u i j) U)
    (hB : ∀ i j, ContinuousOn (fun u => B u i j) U)
    (hw : LocalMatrixWeakStar U A B) (θ : ℝ → ℝ)
    (hθ : ContinuousOn θ K) (hθ0 : ∀ u ∈ K, 0 ≤ θ u)
    (q : ℝ) (hq : Tendsto (fun n => ∫ u in K, θ u * frameEnergy (A n u)) atTop (𝓝 q)) :
    (∫ u in K, θ u * frameEnergy (B u)) ≤ q := by
  refine weighted_frame_lsc_of_cross_pairings hK hKU A B hA hB θ hθ hθ0 (fun k => ?_) q hq
  exact hw K hK hKU _ ((hθ.mul ((hB k.1 k.2).mono hKU)).integrableOn_compact hK) k.1 k.2

def LocalC1MatrixPairings (U : Set ℝ) (A : ℕ → ℝ → Matrix ι ι ℝ)
    (B : ℝ → Matrix ι ι ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U → ∀ w : ℝ → ℝ,
    ContDiffOn ℝ 1 w U → ∀ i j : ι,
      Tendsto (fun n => ∫ u in Icc a b, w u * A n u i j) atTop
        (𝓝 (∫ u in Icc a b, w u * B u i j))

theorem weighted_frame_lsc_on_interval {U : Set ℝ} (a b : ℝ) (hab : a ≤ b)
    (hKU : Icc a b ⊆ U) (A : ℕ → ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι ι ℝ)
    (hA : ∀ n i j, ContinuousOn (fun u => A n u i j) U)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun u => B u i j) U)
    (hw : LocalC1MatrixPairings U A B) (θ : ℝ → ℝ)
    (hθ : ContDiffOn ℝ 1 θ U) (hθ0 : ∀ u ∈ Icc a b, 0 ≤ θ u)
    (q : ℝ) (hq : Tendsto (fun n => ∫ u in Icc a b, θ u * frameEnergy (A n u)) atTop (𝓝 q)) :
    (∫ u in Icc a b, θ u * frameEnergy (B u)) ≤ q := by
  refine weighted_frame_lsc_of_cross_pairings isCompact_Icc hKU A B hA (fun i j => (hB i j).continuousOn)
    θ (hθ.continuousOn.mono hKU) hθ0 (fun k => ?_) q hq
  exact hw a b hab hKU _ (hθ.mul ((hB k.1 k.2).of_le (by simp))) k.1 k.2

end Matrices

theorem continuous_test_mul_local {U : Set ℝ} (hU : IsOpen U) (f θ : ℝ → ℝ)
    (hf : ContinuousOn f U) (hθ : Continuous θ) (hs : tsupport θ ⊆ U) :
    Continuous (fun u => θ u * f u) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact hθ.continuousAt.mul (hf.continuousAt (hU.mem_nhds hx))
  · have zero_near : θ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h))
    have zero_product : (fun u => θ u * f u) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      zero_near.mono fun u hu => by simp only [hu, zero_mul]
    exact continuousAt_const.congr_of_eventuallyEq zero_product

theorem contDiff_test_mul_local {U : Set ℝ} (hU : IsOpen U) (f θ : ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (hθ : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ U) :
    ContDiff ℝ ∞ (fun u => θ u * f u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact hθ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
  · have zero_near : θ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h))
    have zero_product : (fun u => θ u * f u) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      zero_near.mono fun u hu => by simp only [hu, zero_mul]
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => (0 : ℝ)) x)
      |>.congr_of_eventuallyEq zero_product

theorem tsupport_deriv_subset (f : ℝ → ℝ) : tsupport (deriv f) ⊆ tsupport f :=
  closure_minimal support_deriv_subset isClosed_closure

theorem integral_deriv_compact_zero (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : (∫ u, deriv f u) = 0 := by
  have deriv_continuous : Continuous (fun u => fderiv ℝ f u (1 : ℝ)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have deriv_integrable : Integrable (fun u => fderiv ℝ f u (1 : ℝ)) :=
    deriv_continuous.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ 1)
  have integrable : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  have parts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure ℝ)) (f := fun _ : ℝ => (1 : ℝ)) (g := f) (v := 1)
    (by simp) (by simpa using deriv_integrable) (by simpa using integrable)
    (fun _ _ => (differentiable_const (1 : ℝ)).differentiableAt)
    (fun _ _ => (hf.differentiable (by simp)).differentiableAt)
  simpa only [one_mul, fderiv_const_apply, zero_apply, zero_mul, integral_zero, neg_zero,
    fderiv_apply_one_eq_deriv]
    using parts

theorem local_test_integration_by_parts {U : Set ℝ} (hU : IsOpen U)
    (f θ : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f U) (hθ : ContDiff ℝ ∞ θ)
    (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ U) :
    Integrable (fun u => θ u * deriv f u) ∧ Integrable (fun u => deriv θ u * f u) ∧
      (∫ u, θ u * deriv f u) = -(∫ u, deriv θ u * f u) := by
  let product (u : ℝ) := θ u * f u
  have smooth : ContDiff ℝ ∞ product := contDiff_test_mul_local hU f θ hf hθ hs
  have compact : HasCompactSupport product := hc.mul_right
  have smooth_left : ContDiff ℝ ∞ (fun u => deriv θ u * f u) :=
    contDiff_test_mul_local hU f (deriv θ) hf hθ.deriv' ((tsupport_deriv_subset θ).trans hs)
  have integrable_left : Integrable (fun u => deriv θ u * f u) :=
    smooth_left.continuous.integrable_of_hasCompactSupport hc.deriv.mul_right
  have integrable_deriv : Integrable (deriv product) :=
    (smooth.continuous_deriv (by simp)).integrable_of_hasCompactSupport compact.deriv
  have product_rule (u : ℝ) : deriv product u = deriv θ u * f u + θ u * deriv f u := by
    by_cases hu : u ∈ U
    · exact deriv_mul (hθ.differentiable (by simp) u)
        ((hf.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp))
    · have zero_test : θ =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hu (hs h))
      have zero_product : product =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) :=
        zero_test.mono fun x hx => by simp only [product, hx, zero_mul]
      rw [zero_product.deriv_eq, zero_test.eq_of_nhds, zero_test.deriv_eq, deriv_const, zero_mul,
        zero_mul, zero_add]
  have integrable_right : Integrable (fun u => θ u * deriv f u) := by
    apply (integrable_deriv.sub integrable_left).congr
    filter_upwards with u
    change deriv product u - deriv θ u * f u = θ u * deriv f u
    rw [product_rule]
    ring
  have total := integral_deriv_compact_zero product smooth compact
  simp_rw [product_rule] at total
  rw [integral_add integrable_left integrable_right] at total
  exact ⟨integrable_right, integrable_left, by linarith⟩

theorem nonneg_of_smooth_test_integrals {U : Set ℝ} (hU : IsOpen U) (ρ : ℝ → ℝ)
    (hρ : ContinuousOn ρ U)
    (h : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ U →
      (∀ u, 0 ≤ θ u) → 0 ≤ ∫ u, θ u * ρ u) : ∀ u ∈ U, 0 ≤ ρ u := by
  intro x hx
  by_contra contrary
  have negative : ρ x < 0 := lt_of_not_ge contrary
  have negative_near : {u : ℝ | u ∈ U ∧ ρ u < 0} ∈ 𝓝 x := by
    filter_upwards [hU.mem_nhds hx,
      (hρ.continuousAt (hU.mem_nhds hx)).eventually (Iio_mem_nhds negative)] with u hu hneg
    exact ⟨hu, hneg⟩
  obtain ⟨θ, support, compact, smooth, range, at_x⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) negative_near
  have inside : tsupport θ ⊆ U := fun u hu => (support hu).1
  have nonnegative (u : ℝ) : 0 ≤ θ u := (range (mem_range_self u)).1
  have continuous : Continuous (fun u => -(θ u * ρ u)) :=
    (continuous_test_mul_local hU ρ θ hρ smooth.continuous inside).neg
  have compact_product : HasCompactSupport (fun u => -(θ u * ρ u)) :=
    (compact.mul_right : HasCompactSupport (fun u => θ u * ρ u)).neg
  have positive_test (u : ℝ) : 0 ≤ -(θ u * ρ u) := by
    by_cases zero : θ u = 0
    · simp [zero]
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (nonnegative u)
        (support (subset_tsupport θ zero)).2.le)
  have nonzero : -(θ x * ρ x) ≠ 0 := by
    rw [at_x, one_mul]
    exact neg_ne_zero.mpr negative.ne
  have integral_positive : 0 < ∫ u, -(θ u * ρ u) :=
    continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := volume)
      compact_product positive_test nonzero
  rw [integral_neg] at integral_positive
  linarith [h θ smooth compact inside nonnegative]

section TraceEquation

variable {ι : Type*} [Fintype ι]

def traceField (A : ℝ → Matrix ι ι ℝ) (u : ℝ) : ℝ := Matrix.trace (A u)

def limitDensity (A : ℝ → Matrix ι ι ℝ) (u : ℝ) : ℝ :=
  -deriv (traceField A) u - frameEnergy (A u)

theorem contDiffOn_traceField {U : Set ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun u => A u i j) U) :
    ContDiffOn ℝ ∞ (traceField A) U :=
  ContDiffOn.sum (s := Finset.univ) (fun i _ => hA i i)

theorem continuousOn_limitDensity {U : Set ℝ} (hU : IsOpen U) (A : ℝ → Matrix ι ι ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun u => A u i j) U) :
    ContinuousOn (limitDensity A) U :=
  ((contDiffOn_traceField A hA).continuousOn_deriv_of_isOpen hU (by simp)).neg.sub
    (continuousOn_frameEnergy A (fun i j => (hA i j).continuousOn))

theorem integral_mul_traceField {K : Set ℝ} (hK : IsCompact K)
    (A : ℝ → Matrix ι ι ℝ) (w : ℝ → ℝ)
    (hA : ∀ i j, ContinuousOn (fun u => A u i j) K) (hw : ContinuousOn w K) :
    (∫ u in K, w u * traceField A u) = ∑ i : ι, ∫ u in K, w u * A u i i := by
  simp only [traceField, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => (hw.mul (hA i i)).integrableOn_compact hK

theorem trace_pairings_on_interval {U : Set ℝ} (a b : ℝ) (hab : a ≤ b)
    (hJU : Icc a b ⊆ U) (A : ℕ → ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι ι ℝ)
    (hA : ∀ n i j, ContinuousOn (fun u => A n u i j) U)
    (hB : ∀ i j, ContinuousOn (fun u => B u i j) U)
    (hw : LocalC1MatrixPairings U A B) (w : ℝ → ℝ) (hw1 : ContDiffOn ℝ 1 w U) :
    Tendsto (fun n => ∫ u in Icc a b, w u * traceField (A n) u) atTop
      (𝓝 (∫ u in Icc a b, w u * traceField B u)) := by
  have test := hw1.continuousOn.mono hJU
  have traceₙ (n : ℕ) := integral_mul_traceField isCompact_Icc (A n) w
    (fun i j => (hA n i j).mono hJU) test
  have trace := integral_mul_traceField isCompact_Icc B w (fun i j => (hB i j).mono hJU) test
  simp_rw [traceₙ, trace]
  exact tendsto_finsetSum _ fun i _ => hw a b hab hJU w hw1 i i

theorem setIntegral_test_mul_eq_global {K : Set ℝ} (f θ : ℝ → ℝ)
    (hs : tsupport θ ⊆ K) : (∫ u in K, θ u * f u) = ∫ u, θ u * f u := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  have zero : θ u = 0 := image_eq_zero_of_notMem_tsupport fun h => hu (hs h)
  rw [zero, zero_mul]

theorem vacuum_test_identity {U : Set ℝ} (hU : IsOpen U) (A : ℝ → Matrix ι ι ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun u => A u i j) U)
    (hvac : ∀ u ∈ U, -deriv (traceField A) u = frameEnergy (A u))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ U) :
    (∫ u, θ u * frameEnergy (A u)) = ∫ u, deriv θ u * traceField A u := by
  have parts := local_test_integration_by_parts hU (traceField A) θ (contDiffOn_traceField A hA) hθ hc hs
  have energy_eq : (fun u => θ u * frameEnergy (A u)) =
      fun u => -(θ u * deriv (traceField A) u) := by
    funext u
    by_cases hu : u ∈ U
    · rw [← hvac u hu, mul_neg]
    · have zero : θ u = 0 := image_eq_zero_of_notMem_tsupport fun h => hu (hs h)
      simp [zero]
  rw [energy_eq, integral_neg, parts.2.2, neg_neg]

private theorem vacuum_energy_tendsto_Icc_smooth {U : Set ℝ} (hU : IsOpen U)
    {a b : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ U) {A : ℕ → ℝ → Matrix ι ι ℝ}
    {B : ℝ → Matrix ι ι ℝ}
    (hA : ∀ n i j, ContDiffOn ℝ ∞ (fun u => A n u i j) U)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun u => B u i j) U) (hWeak : LocalC1MatrixPairings U A B)
    (hVac : ∀ n u, u ∈ U → -deriv (traceField (A n)) u = frameEnergy (A n u))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ Icc a b) :
    Tendsto (fun n => ∫ u in Icc a b, θ u * frameEnergy (A n u)) atTop
      (𝓝 (∫ u in Icc a b, θ u * (-deriv (traceField B) u))) := by
  have smooth_derivative : ContDiff ℝ ∞ (deriv θ) := hθ.deriv'
  have derivative_support := (tsupport_deriv_subset θ).trans hs
  have trace_limit := trace_pairings_on_interval a b hab hJ A B (fun n i j => (hA n i j).continuousOn)
    (fun i j => (hB i j).continuousOn) hWeak (deriv θ) (smooth_derivative.contDiffOn.of_le (by simp))
  have energy_eq (n : ℕ) : (∫ u in Icc a b, θ u * frameEnergy (A n u)) =
      ∫ u in Icc a b, deriv θ u * traceField (A n) u := by
    rw [setIntegral_test_mul_eq_global _ θ hs, setIntegral_test_mul_eq_global _ (deriv θ) derivative_support]
    exact vacuum_test_identity hU (A n) (hA n) (hVac n) θ hθ hc (hs.trans hJ)
  have limit_eq : (∫ u in Icc a b, θ u * (-deriv (traceField B) u)) =
      ∫ u in Icc a b, deriv θ u * traceField B u := by
    rw [setIntegral_test_mul_eq_global _ θ hs, setIntegral_test_mul_eq_global _ (deriv θ) derivative_support]
    simp_rw [mul_neg, integral_neg]
    rw [(local_test_integration_by_parts hU (traceField B) θ (contDiffOn_traceField B hB)
      hθ hc (hs.trans hJ)).2.2, neg_neg]
  simpa only [energy_eq, limit_eq] using trace_limit

theorem weighted_vacuum_density_nonneg_on_interval {U : Set ℝ} (hU : IsOpen U)
    (a b : ℝ) (hab : a ≤ b) (hJU : Icc a b ⊆ U)
    (A : ℕ → ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι ι ℝ)
    (hA : ∀ n i j, ContDiffOn ℝ ∞ (fun u => A n u i j) U)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun u => B u i j) U)
    (hw : LocalC1MatrixPairings U A B)
    (hvac : ∀ n u, u ∈ U → -deriv (traceField (A n)) u = frameEnergy (A n u))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ Icc a b) (hθ0 : ∀ u, 0 ≤ θ u) :
    0 ≤ ∫ u, θ u * limitDensity B u := by
  have energy_limit := vacuum_energy_tendsto_Icc_smooth hU hab hJU hA hB hw hvac θ hθ hc hs
  have energy_le := weighted_frame_lsc_on_interval a b hab hJU A B
    (fun n i j => (hA n i j).continuousOn) hB hw θ (hθ.contDiffOn.of_le (by simp))
    (fun u _ => hθ0 u) _ energy_limit
  have regular_trace : ContinuousOn (fun u => -deriv (traceField B) u) U :=
    ((contDiffOn_traceField B hB).continuousOn_deriv_of_isOpen hU (by simp)).neg
  have trace_integrable : IntegrableOn (fun u => θ u * (-deriv (traceField B) u)) (Icc a b) :=
    (hθ.continuous.continuousOn.mul (regular_trace.mono hJU)).integrableOn_compact isCompact_Icc
  have energy_integrable : IntegrableOn (fun u => θ u * frameEnergy (B u)) (Icc a b) :=
    (hθ.continuous.continuousOn.mul
      ((continuousOn_frameEnergy B (fun i j => (hB i j).continuousOn)).mono hJU)).integrableOn_compact
        isCompact_Icc
  rw [← setIntegral_test_mul_eq_global (limitDensity B) θ hs]
  simp only [limitDensity, mul_sub]
  rw [integral_sub trace_integrable energy_integrable]
  exact sub_nonneg.mpr energy_le

theorem nonneg_of_local_interval_test_integrals {U : Set ℝ} (hU : IsOpen U) (ρ : ℝ → ℝ)
    (hρ : ContinuousOn ρ U)
    (h : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U → ∀ θ : ℝ → ℝ,
      ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Icc a b →
        (∀ u, 0 ≤ θ u) → 0 ≤ ∫ u, θ u * ρ u) : ∀ x ∈ U, 0 ≤ ρ x := by
  intro x hx
  obtain ⟨ε, positive, closed_ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have closed_inside : Icc (x - ε) (x + ε) ⊆ U := by
    intro y hy
    apply closed_ball
    change dist y x ≤ ε
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hy.1, hy.2]
  have open_inside : Ioo (x - ε) (x + ε) ⊆ U := Ioo_subset_Icc_self.trans closed_inside
  apply nonneg_of_smooth_test_integrals isOpen_Ioo ρ (hρ.mono open_inside) _ x
    ⟨by linarith, by linarith⟩
  intro θ smooth compact support nonnegative
  exact h _ _ (by linarith) closed_inside θ smooth compact (support.trans Ioo_subset_Icc_self) nonnegative

theorem limitDensity_nonneg_of_vacuum {U : Set ℝ} (hU : IsOpen U)
    (A : ℕ → ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι ι ℝ)
    (hA : ∀ n i j, ContDiffOn ℝ ∞ (fun u => A n u i j) U)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun u => B u i j) U)
    (hw : LocalC1MatrixPairings U A B)
    (hvac : ∀ n u, u ∈ U → -deriv (traceField (A n)) u = frameEnergy (A n u)) :
    ∀ u ∈ U, 0 ≤ limitDensity B u := by
  apply nonneg_of_local_interval_test_integrals hU (limitDensity B) (continuousOn_limitDensity hU B hB)
  intro a b hab inside θ smooth compact support nonnegative
  exact weighted_vacuum_density_nonneg_on_interval hU a b hab inside A B hA hB hw hvac θ
    smooth compact support nonnegative

theorem rho_nonneg_of_vacuum_trace_data {U : Set ℝ} (hU : IsOpen U)
    (A : ℕ → ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι ι ℝ)
    (hA : ∀ n i j, ContDiffOn ℝ ∞ (fun u => A n u i j) U)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun u => B u i j) U)
    (hw : LocalC1MatrixPairings U A B) (τn : ℕ → ℝ → ℝ) (τ : ℝ → ℝ)
    (hnTrace : ∀ n u, u ∈ U → τn n u = traceField (A n) u)
    (hTrace : ∀ u ∈ U, τ u = traceField B u)
    (hvac : ∀ n u, u ∈ U → -deriv (τn n) u = frameEnergy (A n u)) :
    ∀ u ∈ U, 0 ≤ -deriv τ u - frameEnergy (B u) := by
  have vacuum_equation (n : ℕ) (u : ℝ) (hu : u ∈ U) :
      -deriv (traceField (A n)) u = frameEnergy (A n u) := by
    have germ : τn n =ᶠ[𝓝 u] traceField (A n) := by
      filter_upwards [hU.mem_nhds hu] with x hx
      exact hnTrace n x hx
    rw [← germ.deriv_eq]
    exact hvac n u hu
  intro u hu
  have germ : τ =ᶠ[𝓝 u] traceField B := by
    filter_upwards [hU.mem_nhds hu] with x hx
    exact hTrace x hx
  rw [germ.deriv_eq]
  exact limitDensity_nonneg_of_vacuum hU A B hA hB hw vacuum_equation u hu

end TraceEquation

end AnalysisFormalization.RosenGeneralLSC

namespace AnalysisFormalization.RosenScreen

open Filter Matrix MeasureTheory AnalysisFormalization.RosenGeneralLSC Set
open scoped BigOperators ContDiff ENNReal Matrix.Norms.Elementwise Topology

private theorem exists_Icc_smooth_cutoff {U : Set ℝ} (hU : IsOpen U) {l r : ℝ}
    (hlr : l ≤ r) (hJ : Icc l r ⊆ U) :
    ∃ a b : ℝ, a ≤ b ∧ Icc l r ⊆ Icc a b ∧ Icc a b ⊆ U ∧
      ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Icc a b ∧
        (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) ∧ ∀ u ∈ Icc l r, ψ u = 1 := by
  obtain ⟨δl, positive_l, ball_l⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hJ (left_mem_Icc.mpr hlr)))
  obtain ⟨δr, positive_r, ball_r⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hJ (right_mem_Icc.mpr hlr)))
  let δ := min δl δr / 2
  have positive : 0 < δ := half_pos (lt_min positive_l positive_r)
  have smaller_l : δ < δl := (half_lt_self (lt_min positive_l positive_r)).trans_le (min_le_left _ _)
  have smaller_r : δ < δr := (half_lt_self (lt_min positive_l positive_r)).trans_le (min_le_right _ _)
  have outer : Icc (l - δ) (r + δ) ⊆ U := by
    intro u hu
    obtain ⟨lower, upper⟩ := hu
    by_cases left : u < l
    · apply ball_l
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr left)]
      linarith
    · by_cases right : r < u
      · apply ball_r
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr right)]
        linarith
      · exact hJ ⟨le_of_not_gt left, le_of_not_gt right⟩
  let m := (l + r) / 2
  let s := (r - l) / 2
  let cutoff : ContDiffBump m := ⟨s + δ / 2, s + δ, by dsimp [s]; linarith, by linarith⟩
  refine ⟨l - δ, r + δ, by linarith, ?_, outer, cutoff, cutoff.contDiff, cutoff.hasCompactSupport, ?_,
    fun u => ⟨cutoff.nonneg' u, cutoff.le_one⟩, ?_⟩
  · exact Icc_subset_Icc (sub_le_self _ positive.le) (le_add_of_nonneg_right positive.le)
  · rw [cutoff.tsupport_eq]
    intro u hu
    have bounds : -(s + δ) ≤ u - m ∧ u - m ≤ s + δ :=
      abs_le.mp (by simpa only [Metric.mem_closedBall, Real.dist_eq] using hu)
    exact ⟨by dsimp [m, s] at *; linarith [bounds.1], by dsimp [m, s] at *; linarith [bounds.2]⟩
  · intro u hu
    apply cutoff.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -(s + δ / 2) ≤ u - m ∧ u - m ≤ s + δ / 2
    constructor <;> dsimp [m, s] <;> linarith [hu.1, hu.2]

theorem tendsto_local_Icc_pairings_all_L1_of_compact_smooth {U : Set ℝ} (hU : IsOpen U)
    {qₙ : ℕ → ℝ → ℝ} {q : ℝ → ℝ}
    (hCn : ∀ n, ContinuousOn (qₙ n) U) (hCq : ContinuousOn q U)
    (hBounds : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U → ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, ∀ᵐ u ∂(volume.restrict (Icc a b)), ‖qₙ n u‖ ≤ C) ∧
      ∀ᵐ u ∂(volume.restrict (Icc a b)), ‖q u‖ ≤ C)
    (hSmooth : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U →
      ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Icc a b →
        Tendsto (fun n => ∫ u in Icc a b, θ u * qₙ n u) atTop (𝓝 (∫ u in Icc a b, θ u * q u)))
    {l r : ℝ} (hlr : l ≤ r) (hJ : Icc l r ⊆ U) (w : ℝ → ℝ) (hw : IntegrableOn w (Icc l r)) :
    Tendsto (fun n => ∫ u in Icc l r, w u * qₙ n u) atTop (𝓝 (∫ u in Icc l r, w u * q u)) := by
  obtain ⟨a, b, hab, nested, inside, ψ, smooth, compact, supported, range, one_inside⟩ :=
    exists_Icc_smooth_cutoff hU hlr hJ
  obtain ⟨C, nonnegative, boundₙ, bound⟩ := hBounds a b hab inside
  let J := Icc l r
  let K := Icc a b
  let μ : Measure ℝ := volume.restrict K
  let extended_test := J.indicator w
  have extended_integrable : IntegrableOn extended_test K :=
    (hw.integrable_indicator measurableSet_Icc).mono_measure Measure.restrict_le_self
  let truncatedₙ (n : ℕ) (u : ℝ) := ψ u * qₙ n u
  let truncated (u : ℝ) := ψ u * q u
  have measurable {f : ℝ → ℝ} (regular : ContinuousOn f U) :
      AEStronglyMeasurable (fun u => ψ u * f u) μ :=
    ((smooth.continuous.continuousOn.mul regular).mono inside).aestronglyMeasurable measurableSet_Icc
  have bound_truncated {f : ℝ → ℝ} (bounded : ∀ᵐ u ∂μ, ‖f u‖ ≤ C) :
      ∀ᵐ u ∂μ, ‖ψ u * f u‖ ≤ C := by
    filter_upwards [bounded] with u hu
    rw [norm_mul, Real.norm_of_nonneg (range u).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (range u).2).trans hu
  have smooth_pairing (g : ℝ → ℝ) (regular : ContDiff ℝ ∞ g) :
      Tendsto (fun n => ∫ u in K, g u * truncatedₙ n u) atTop (𝓝 (∫ u in K, g u * truncated u)) := by
    let θ (u : ℝ) := ψ u * g u
    have support : tsupport θ ⊆ K := tsupport_mul_subset_left.trans supported
    have convergence := hSmooth a b hab inside θ (smooth.mul regular) compact.mul_right support
    simpa only [θ, truncatedₙ, truncated, mul_assoc, mul_left_comm] using convergence
  have convergence := tendsto_Icc_pairings_all_L1_of_smooth hab nonnegative
    (fun n => measurable (hCn n)) (measurable hCq) (fun n => bound_truncated (boundₙ n))
    (bound_truncated bound) smooth_pairing extended_test extended_integrable
  have restore (f : ℝ → ℝ) :
      (∫ u in K, extended_test u * (ψ u * f u)) = ∫ u in J, w u * f u := by
    calc
      (∫ u in K, extended_test u * (ψ u * f u)) =
          ∫ u in K, J.indicator (fun x => w x * f x) u := by
        apply integral_congr_ae
        refine Eventually.of_forall fun u => ?_
        by_cases hu : u ∈ J
        · simp only [extended_test, indicator_of_mem hu, one_inside u hu, one_mul]
        · simp only [extended_test, indicator_of_notMem hu, zero_mul]
      _ = _ := by
        rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
          inter_eq_left.mpr nested]
  change Tendsto (fun n => ∫ u in K, extended_test u * (ψ u * qₙ n u)) atTop
    (𝓝 (∫ u in K, extended_test u * (ψ u * q u))) at convergence
  simpa only [restore] using convergence

def curveScreenShape (γ : ℝ → Screen2) (u : ℝ) : Screen2 :=
  screenL (γ u) (fun a b => deriv (fun t => γ t a b) u)

def curveScreenMatrix (γ : ℝ → Screen2) (u : ℝ) : Screen2 :=
  screenS (γ u) (fun a b => deriv (fun t => γ t a b) u)

def curveScreenTrace (γ : ℝ → Screen2) (u : ℝ) : ℝ := Matrix.trace (curveScreenShape γ u)

theorem curveScreenTrace_eq_traceField (γ : ℝ → Screen2) (u : ℝ) (hPos : (γ u).PosDef) :
    curveScreenTrace γ u = traceField (curveScreenMatrix γ) u :=
  trace_screenL_eq_trace_screenS _ _ hPos

theorem curveScreenEnergy_eq_trace_shape_sq {U : Set ℝ} (hU : IsOpen U) (γ : ℝ → Screen2)
    (hPos : ∀ u ∈ U, (γ u).PosDef) (u : ℝ) (hu : u ∈ U) :
    frameEnergy (curveScreenMatrix γ u) = Matrix.trace ((curveScreenShape γ u) ^ 2) := by
  rw [frameEnergy_eq_nested]
  exact (trace_screenL_sq_eq_sum_screenS_sq _ _ (hPos u hu) (screenDeriv2_isSymm γ U hU hPos u hu)).symm

private theorem frameEnergy_norm_le_of_matrix_norm {A : Screen2} {M : ℝ}
    (hM : 0 ≤ M) (hA : ‖A‖ ≤ M) : ‖frameEnergy A‖ ≤ 4 * M ^ 2 := by
  rw [Real.norm_of_nonneg (frameEnergy_nonneg A), frameEnergy]
  calc
    _ ≤ ∑ _k : Fin 2 × Fin 2, M ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      have bounded : ‖A k.1 k.2‖ ≤ M := (Matrix.norm_apply_le_norm A).trans hA
      exact sq_le_sq.mpr (by simpa only [abs_of_nonneg hM, ← Real.norm_eq_abs] using bounded)
    _ = 4 * M ^ 2 := by norm_num [Fintype.card_prod]

private theorem ae_matrix_norm_le_of_eLpNorm_top {μ : Measure ℝ} {A : ℝ → Screen2} {M : ℝ}
    (hM : 0 ≤ M) (hA : eLpNorm A ⊤ μ ≤ ENNReal.ofReal M) : ∀ᵐ u ∂μ, ‖A u‖ ≤ M := by
  have bound := eLpNormEssSup_le_eLpNorm_top.trans hA
  filter_upwards [eNorm_ae_le_eLpNormEssSup A μ] with u hu
  apply (ENNReal.ofReal_le_ofReal_iff hM).mp
  rw [ofReal_norm]
  exact hu.trans bound

theorem screenFrobeniusEnergy_LInf_weakStar_Icc {U : Set ℝ} (hU : IsOpen U)
    {γₙ : ℕ → ℝ → Screen2} {γ : ℝ → Screen2}
    (hγₙ : ∀ n i j, ContDiffOn ℝ ∞ (fun u => γₙ n u i j) U)
    (hγ : ∀ i j, ContDiffOn ℝ ∞ (fun u => γ u i j) U)
    (hPosₙ : ∀ n u, u ∈ U → (γₙ n u).PosDef) (hPos : ∀ u ∈ U, (γ u).PosDef)
    (hUniform : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U → ∀ i j,
      TendstoUniformlyOn (fun n u => γₙ n u i j) (fun u => γ u i j) atTop (Icc a b))
    (hDeriv : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ U → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n i j u, u ∈ Icc a b → ‖deriv (fun t => γₙ n t i j) u‖ ≤ C)
    (hVac : ∀ n u, u ∈ U →
      -deriv (curveScreenTrace (γₙ n)) u = Matrix.trace ((curveScreenShape (γₙ n) u) ^ 2))
    {l r : ℝ} (hlr : l ≤ r) (hJ : Icc l r ⊆ U) :
    let μ : Measure ℝ := volume.restrict (Icc l r)
    let E := fun (n : ℕ) u => frameEnergy (curveScreenMatrix (γₙ n) u)
    let Q := fun u => -deriv (curveScreenTrace γ) u
    ∃ C : ℝ, 0 ≤ C ∧ (∀ n, eLpNorm (E n) ⊤ μ ≤ ENNReal.ofReal C) ∧
      eLpNorm Q ⊤ μ ≤ ENNReal.ofReal C ∧
      ∀ w : ℝ → ℝ, Integrable w μ →
        (∀ n, Integrable (fun u => w u * E n u) μ) ∧ Integrable (fun u => w u * Q u) μ ∧
          Tendsto (fun n => ∫ u, w u * E n u ∂μ) atTop (𝓝 (∫ u, w u * Q u ∂μ)) := by
  dsimp only
  let A (n : ℕ) := curveScreenMatrix (γₙ n)
  let B := curveScreenMatrix γ
  let E (n : ℕ) (u : ℝ) := frameEnergy (A n u)
  let Q (u : ℝ) := -deriv (curveScreenTrace γ) u
  have smoothₙ (n : ℕ) (i j : Fin 2) : ContDiffOn ℝ ∞ (fun u => A n u i j) U :=
    screenS_deriv_entry_contDiffOn _ U hU (hγₙ n) (hPosₙ n) i j
  have smooth (i j : Fin 2) : ContDiffOn ℝ ∞ (fun u => B u i j) U :=
    screenS_deriv_entry_contDiffOn _ U hU hγ hPos i j
  have continuous_E (n : ℕ) : ContinuousOn (E n) U :=
    continuousOn_frameEnergy (A n) (fun i j => (smoothₙ n i j).continuousOn)
  have trace_eq (u : ℝ) (hu : u ∈ U) : Q u = -deriv (traceField B) u := by
    have germ : curveScreenTrace γ =ᶠ[𝓝 u] traceField B := by
      filter_upwards [hU.mem_nhds hu] with x hx
      exact curveScreenTrace_eq_traceField γ x (hPos x hx)
    exact congrArg Neg.neg germ.deriv_eq
  have continuous_Q : ContinuousOn Q U :=
    ((contDiffOn_traceField B smooth).continuousOn_deriv_of_isOpen hU (by simp)).neg.congr trace_eq
  have vacuum (n : ℕ) (u : ℝ) (hu : u ∈ U) : -deriv (traceField (A n)) u = E n u := by
    have germ : curveScreenTrace (γₙ n) =ᶠ[𝓝 u] traceField (A n) := by
      filter_upwards [hU.mem_nhds hu] with x hx
      exact curveScreenTrace_eq_traceField _ _ (hPosₙ n x hx)
    rw [← germ.deriv_eq, hVac n u hu]
    exact (curveScreenEnergy_eq_trace_shape_sq hU _ (hPosₙ n) u hu).symm
  have weak : LocalC1MatrixPairings U A B := by
    intro a b hab inside w hw i j
    obtain ⟨C, nonnegative, derivative⟩ := hDeriv a b hab inside
    exact tendsto_restrict_Icc_screenS_deriv_mul_test hab hU inside hγₙ hγ hPosₙ hPos
      (hUniform a b hab inside) nonnegative derivative hw i j
  have bounds (a b : ℝ) (hab : a ≤ b) (inside : Icc a b ⊆ U) :
      ∃ C : ℝ, 0 ≤ C ∧ (∀ n, ∀ᵐ u ∂(volume.restrict (Icc a b)), ‖E n u‖ ≤ C) ∧
        ∀ᵐ u ∂(volume.restrict (Icc a b)), ‖Q u‖ ≤ C := by
    obtain ⟨D, nonneg_D, derivative⟩ := hDeriv a b hab inside
    obtain ⟨M, nonneg_M, screen_bound, _⟩ := screenS_deriv_LInf_weakStar_Icc hab hU inside
      hγₙ hγ hPosₙ hPos (hUniform a b hab inside) nonneg_D derivative
    obtain ⟨P, bound_Q⟩ := isCompact_Icc.bddAbove_image (continuous_Q.mono inside).norm
    let C := max (4 * M ^ 2) P
    refine ⟨C, (show 0 ≤ 4 * M ^ 2 by positivity).trans (le_max_left _ _), ?_, ?_⟩
    · intro n
      filter_upwards [ae_matrix_norm_le_of_eLpNorm_top nonneg_M (screen_bound n)] with u hu
      exact (frameEnergy_norm_le_of_matrix_norm nonneg_M hu).trans (le_max_left _ _)
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with u hu
      exact (bound_Q (mem_image_of_mem _ hu)).trans (le_max_right _ _)
  have smooth_pairing (a b : ℝ) (hab : a ≤ b) (inside : Icc a b ⊆ U)
      (θ : ℝ → ℝ) (regular : ContDiff ℝ ∞ θ) (compact : HasCompactSupport θ)
      (supported : tsupport θ ⊆ Icc a b) :
      Tendsto (fun n => ∫ u in Icc a b, θ u * E n u) atTop (𝓝 (∫ u in Icc a b, θ u * Q u)) := by
    have target_eq : (∫ u in Icc a b, θ u * Q u) = ∫ u in Icc a b, θ u * (-deriv (traceField B) u) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      exact congrArg (fun q => θ u * q) (trace_eq u (inside hu))
    rw [target_eq]
    exact RosenGeneralLSC.vacuum_energy_tendsto_Icc_smooth hU hab inside smoothₙ smooth weak
      vacuum θ regular compact supported
  let μ : Measure ℝ := volume.restrict (Icc l r)
  obtain ⟨C, nonnegative, bound_E, bound_Q⟩ := bounds l r hlr hJ
  have measurable_E (n : ℕ) : AEStronglyMeasurable (E n) μ :=
    ((continuous_E n).mono hJ).aestronglyMeasurable measurableSet_Icc
  have measurable_Q : AEStronglyMeasurable Q μ :=
    (continuous_Q.mono hJ).aestronglyMeasurable measurableSet_Icc
  have norm_bound {f : ℝ → ℝ} (measurable : AEStronglyMeasurable f μ)
      (bounded : ∀ᵐ u ∂μ, ‖f u‖ ≤ C) : eLpNorm f ⊤ μ ≤ ENNReal.ofReal C := by
    rw [eLpNorm_exponent_top measurable]
    exact eLpNormEssSup_le_of_ae_bound bounded
  refine ⟨C, nonnegative, fun n => norm_bound (measurable_E n) (bound_E n),
    norm_bound measurable_Q bound_Q, fun w hw => ?_⟩
  exact ⟨fun n => hw.mul_bdd (measurable_E n) (bound_E n), hw.mul_bdd measurable_Q bound_Q,
    tendsto_local_Icc_pairings_all_L1_of_compact_smooth hU continuous_E continuous_Q bounds
      smooth_pairing hlr hJ w hw⟩

end AnalysisFormalization.RosenScreen
