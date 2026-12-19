module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.MikhlinPartition
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

/-! # Finite dyadic multipliers and their convolution representatives -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open AnalysisFormalization.Analysis.DyadicSquare (rescaleSymbol)
open AnalysisFormalization.Analysis.ShiftedFourierWindow (shifted_window_physical)
open AnalysisFormalization.Analysis.SignedFourierWindow
open AnalysisFormalization.Fourier
open FourierTransform Finset MeasureTheory Filter
open scoped Topology ENNReal

private theorem zero_modulation (a : SchwartzMap E ℂ) (ξ : E) : modulatedWindowSymbol a 0 ξ = a ξ := by
  change Complex.exp ((↑(2 * Real.pi * inner ℝ ξ 0) : ℂ) * Complex.I) * a ξ = a ξ
  simp

def mikhlinBands (a : SchwartzMap E ℂ)
    (cut : ∀ ξ, a ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2) (t : ℝ) (ht : 0 < t) (I : Finset ℕ) :
    BoundedSymbol E :=
  signedBandsSymbol (modulatedWindowSymbol a 0) (fun ξ h => cut ξ (by simpa only [zero_modulation] using h))
    t ht (fun _ => 1) (by simp) I

theorem mikhlinBands_eval (a : SchwartzMap E ℂ)
    (cut : ∀ ξ, a ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2) (t : ℝ) (ht : 0 < t) (I : Finset ℕ) (ξ : E) :
    mikhlinBands a cut t ht I ξ = ∑ k ∈ I, a (((2 : ℝ) ^ k * t) • ξ) := by
  simp [mikhlinBands, signedBandsSymbol, zero_modulation]

theorem mikhlinBands_test (a : SchwartzMap E ℂ) (ha : HasCompactSupport (a : E → ℂ))
    (cut : ∀ ξ, a ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2) (t : ℝ) (ht : 0 < t) (I : Finset ℕ)
    (f : SchwartzMap E ℂ) :
    (fourierMultiplier (mikhlinBands a cut t ht I) (f.toLp 2 volume) : E → ℂ) =ᵐ[volume]
      kernelApply (finiteWindowKernel ((fourierCLE ℂ (SchwartzMap E ℂ)).symm a) t 0 I (fun _ => 1)) f := by
  let F := f.toLp 2 volume
  let φ := (fourierCLE ℂ (SchwartzMap E ℂ)).symm a
  let s (k : ℕ) := (2 : ℝ) ^ k * t
  have positive (k : ℕ) : 0 < s k := mul_pos (by positivity) ht
  let B (k : ℕ) := rescaleSymbol (modulatedWindowSymbol a 0) (s k) (positive k)
  let M := mikhlinBands a cut t ht I
  let K (k : ℕ) := shiftedSpatialKernel φ (s k) 0
  have multiplier_sum : fourierMultiplier M F = ∑ k ∈ I, fourierMultiplier (B k) F := by
    apply fourierL2Equiv.injective
    simp only [map_sum, fourier_fourierMultiplier]
    apply Lp.ext
    let v := fourierL2Equiv F
    filter_upwards [symbolL2_ae M v, Lp.coeFn_fun_finsetSum I (fun k => symbolL2 (B k) v),
      I.eventually_all.mpr (fun k _ => symbolL2_ae (B k) v)] with ξ hz hsum hterm
    change symbolL2 M v ξ = (∑ k ∈ I, symbolL2 (B k) v) ξ
    rw [hz, hsum, mikhlinBands_eval, Finset.sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [hterm k hk]
    simp only [B, rescaleSymbol, zero_modulation, s]
  have window (k : ℕ) : (fourierMultiplier (B k) F : E → ℂ) =ᵐ[volume] kernelApply (K k) f :=
    (shiftedWindow_L2_ae a ha f (s k) (positive k) 0).trans
      (Eventually.of_forall fun x => shifted_window_physical a f (s k) (positive k) 0 x)
  have integrable (k : ℕ) (x : E) : Integrable (fun y : E => K k (x - y) * f y) := by
    obtain ⟨hK, _, _, D, hD⟩ := finite_kernel_regular φ t ht 0 {k} (fun _ => 1)
    have singleton : finiteWindowKernel φ t 0 {k} (fun _ => 1) = K k := by
      funext z
      simp [finiteWindowKernel, K, s]
    rw [singleton] at hK hD
    exact kernel_integrand (K k) hK D hD f.integrable x
  change (fourierMultiplier M F : E → ℂ) =ᵐ[volume] _
  rw [multiplier_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum I (fun k => fourierMultiplier (B k) F),
    I.eventually_all.mpr (fun k _ => window k)] with x hsum hterms
  rw [hsum]
  calc
    _ = ∑ k ∈ I, kernelApply (K k) f x := sum_congr rfl hterms
    _ = ∫ y : E, ∑ k ∈ I, K k (x - y) * f y := (integral_finsetSum I (fun k _ => integrable k x)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [finiteWindowKernel, one_mul, sum_mul]
      rfl

/-- The finite Fourier multiplier has the stated physical representative on all L² inputs. -/
theorem mikhlinBands_all_L2 (a : SchwartzMap E ℂ) (ha : HasCompactSupport (a : E → ℂ))
    (cut : ∀ ξ, a ξ ≠ 0 → 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2) (t : ℝ) (ht : 0 < t) (I : Finset ℕ)
    (f : E → ℂ) (hf : MemLp f 2 volume) :
    (fourierMultiplier (mikhlinBands a cut t ht I) (hf.toLp f) : E → ℂ) =ᵐ[volume]
      kernelApply (finiteWindowKernel ((fourierCLE ℂ (SchwartzMap E ℂ)).symm a) t 0 I (fun _ => 1)) f := by
  let A := fourierMultiplier (mikhlinBands a cut t ht I)
  let φ := (fourierCLE ℂ (SchwartzMap E ℂ)).symm a
  let K := finiteWindowKernel φ t 0 I (fun _ => 1)
  obtain ⟨_, _, hK, _, _⟩ := finite_kernel_regular φ t ht 0 I (fun _ => 1)
  obtain ⟨v, hv, convergence⟩ := mem_closure_iff_seq_limit.mp (schwartz_toLp_denseRange (hf.toLp f))
  choose g reps using hv
  have output_convergence : Tendsto (fun n => A (v n)) atTop (𝓝 (A (hf.toLp f))) :=
    A.continuous.continuousAt.tendsto.comp convergence
  obtain ⟨ns, monotone, pointwise⟩ := (tendstoInMeasure_of_tendsto_Lp output_convergence).exists_seq_tendsto_ae
  have tests : ∀ᵐ x ∂volume, ∀ n : ℕ, A (v n) x = kernelApply K (g n) x := by
    apply ae_all_iff.mpr
    intro n
    rw [← reps n]
    exact mikhlinBands_test a ha cut t ht I (g n)
  filter_upwards [pointwise, tests] with x hpoint htest
  obtain ⟨k, representation⟩ := kernelApply_as_inner K hK x
  have inner_eq (n : ℕ) : A (v n) x = inner ℂ k (v n) := by
    rw [htest n, ← reps n]
    exact representation _ ((g n).memLp 2 volume)
  have physical_limit : Tendsto (fun i => A (v (ns i)) x) atTop (𝓝 (kernelApply K f x)) := by
    simp_rw [inner_eq, representation f hf]
    exact tendsto_const_nhds.inner (convergence.comp monotone.tendsto_atTop)
  exact tendsto_nhds_unique hpoint physical_limit

end AnalysisFormalization.A02.FrequencySplit
