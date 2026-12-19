module

public import AnalysisFormalization.Analysis.SignedFourierWindow.SignAverage
public import AnalysisFormalization.Analysis.SignedFourierWindow.CalderonFiniteKernel
public import AnalysisFormalization.Analysis.SignedFourierWindow.KernelLpExhaustion

@[expose] public section

/-! # A finite signed sum of the individual annular convolutions -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.Analysis.SignedFourierWindow

open AnalysisFormalization.Analysis.CenteredMaximal
open Finset MeasureTheory FourierTransform
open scoped ENNReal

def annularKernel (a : SchwartzMap Space ℂ) (t : ℝ) (q : Space) (k : ℕ) :=
  shiftedSpatialKernel ((fourierCLE ℂ (SchwartzMap Space ℂ)).symm a) ((2:ℝ)^k*t) q

def annularSquare {n : ℕ} (e : Fin n ↪ ℕ) (a : SchwartzMap Space ℂ) (t : ℝ) (q : Space) (f : Space → ℂ) (x : Space) :=
  Real.sqrt (vectorEnergy (fun i => kernelApply (annularKernel a t q (e i)) f x))

private def wordCoefficient {n : ℕ} (e : Fin n ↪ ℕ) (s : Fin n → Bool) (k : ℕ) : ℂ := by
  classical
  exact if h : ∃ i,e i=k then signValue (s (Classical.choose h)) else 0

private theorem word_at {n : ℕ} (e : Fin n ↪ ℕ) (s : Fin n → Bool) (i : Fin n) :
    wordCoefficient e s (e i) = signValue (s i) := by
  classical
  have hit : ∃ j, e j=e i := ⟨i,rfl⟩
  rw [wordCoefficient, dite_eq_left hit, e.injective (Classical.choose_spec hit)]

theorem kernelApply_measurable_ae (K : Space → ℂ) (hK : Continuous K) (f : Space → ℂ)
    (hf : AEStronglyMeasurable f volume) : Measurable (kernelApply K f) := by
  let g := hf.mk f
  have same : kernelApply K f = kernelApply K g := by
    funext x
    exact integral_congr_ae (hf.ae_eq_mk.mono fun y hy => congrArg (fun z => K (x-y)*z) hy)
  rw [same]
  exact measurable_kernelApply K g hK hf.stronglyMeasurable_mk.measurable

theorem window_sign_expansion {n : ℕ} (e : Fin n ↪ ℕ) (s : Fin n → Bool) (a : SchwartzMap Space ℂ)
    (t : ℝ) (ht : 0<t) (q : Space) (p : ℝ) (hp : 1≤p) (f : Space → ℂ) (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∃ c : ℕ → ℂ, (∀ k, ‖c k‖ ≤ 1) ∧
      ∀ x, signedVector (fun i => kernelApply (annularKernel a t q (e i)) f x) s =
        kernelApply (finiteWindowKernel ((fourierCLE ℂ (SchwartzMap Space ℂ)).symm a) t q (univ.map e) c) f x := by
  classical
  let φ := (fourierCLE ℂ (SchwartzMap Space ℂ)).symm a
  let K (i : Fin n) := annularKernel a t q (e i)
  have magnitude (k : ℕ) : ‖wordCoefficient e s k‖ ≤ 1 := by
    unfold wordCoefficient
    split_ifs with hit
    · cases s (Classical.choose hit) <;> simp [signValue]
    · simp
  refine ⟨wordCoefficient e s, magnitude, ?_⟩
  intro x
  have each (i : Fin n) : Integrable (fun y : Space => K i (x-y)*f y) := by
    have same : finiteWindowKernel φ t q {e i} (fun _ => 1) = K i := by
      ext z
      simp [finiteWindowKernel, K, annularKernel, φ]
    obtain ⟨continuous_K, integrable_K, _, D, uniform_K⟩ := finite_kernel_regular φ t ht q {e i} (fun _ => 1)
    rw [same] at continuous_K integrable_K uniform_K
    exact kernel_integrand_Lp (K i) continuous_K integrable_K D uniform_K p hp f hf x
  have term (i : Fin n) : signValue (s i)*kernelApply (K i) f x =
      ∫ y : Space, signValue (s i)*(K i (x-y)*f y) := (integral_const_mul _ _).symm
  change (∑ i, signValue (s i)*kernelApply (K i) f x) = _
  simp_rw [term]
  rw [← integral_finsetSum _ (fun i _ => (each i).const_mul (signValue (s i)))]
  unfold kernelApply
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [finiteWindowKernel, sum_map, word_at, sum_mul, mul_assoc]
  rfl

end AnalysisFormalization.Analysis.SignedFourierWindow
