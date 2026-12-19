module

public import AnalysisFormalization.Analysis.Sobolev.TestJet
public import AnalysisFormalization.Analysis.Sobolev.GraphDual

@[expose] public section

/-! # Integral pairing with the L² test jet -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.X02.TestJetPairing

open MeasureTheory SobolevTestJet

def coefficients (g : ScalarL2) (V : Fin 4 → ScalarL2) : JetSpace :=
  WithLp.toLp 2 (Fin.cases g (fun i => -V i))

@[simp] theorem coefficients_zero (g : ScalarL2) (V : Fin 4 → ScalarL2) : coefficients g V 0 = g := rfl

@[simp] theorem coefficients_succ (g : ScalarL2) (V : Fin 4 → ScalarL2) (i : Fin 4) :
    coefficients g V i.succ = -V i := rfl

theorem real_inner_eq_mul (a b : ℝ) : inner ℝ a b = a * b := by simp [mul_comm]

theorem valueLp_ae_eq (φ : D) : (valueLp φ : Space → ℝ) =ᵐ[volume] (φ : Space → ℝ) :=
  (test_memLp φ).coeFn_toLp

theorem directionalLp_ae_eq (i : Fin 4) (φ : D) : (directionalLp i φ : Space → ℝ) =ᵐ[volume]
    directional i (φ : Space → ℝ) := (directional_memLp i φ).coeFn_toLp

private theorem inner_eq_product_ae (a b : ScalarL2) {f : Space → ℝ} (hf : (b : Space → ℝ) =ᵐ[volume] f) :
    (fun x : Space => inner ℝ (a x) (b x)) =ᵐ[volume] fun x => a x * f x :=
  hf.mono fun x hx => (real_inner_eq_mul (a x) (b x)).trans (congrArg (a x * ·) hx)

theorem integrable_value_product (g : ScalarL2) (φ : D) :
    Integrable (fun x : Space => g x * (φ : Space → ℝ) x) volume :=
  (L2.integrable_inner (𝕜 := ℝ) g (valueLp φ)).congr (inner_eq_product_ae _ _ (valueLp_ae_eq φ))

theorem integrable_directional_product (V : ScalarL2) (i : Fin 4) (φ : D) :
    Integrable (fun x : Space => V x * directional i (φ : Space → ℝ) x) volume :=
  (L2.integrable_inner (𝕜 := ℝ) V (directionalLp i φ)).congr (inner_eq_product_ae _ _ (directionalLp_ae_eq i φ))

theorem inner_valueLp (g : ScalarL2) (φ : D) : inner ℝ g (valueLp φ) = ∫ x : Space, g x * (φ : Space → ℝ) x := by
  rw [L2.inner_def]
  exact integral_congr_ae (inner_eq_product_ae _ _ (valueLp_ae_eq φ))

theorem inner_directionalLp (V : ScalarL2) (i : Fin 4) (φ : D) :
    inner ℝ V (directionalLp i φ) = ∫ x : Space, V x * directional i (φ : Space → ℝ) x := by
  rw [L2.inner_def]
  exact integral_congr_ae (inner_eq_product_ae _ _ (directionalLp_ae_eq i φ))

theorem coefficientFunctional_test (g : ScalarL2) (V : Fin 4 → ScalarL2) (φ : D) :
    GraphDual.coefficientFunctional J (coefficients g V) (GraphDual.testMap J φ) =
      (∫ x : Space, g x * (φ : Space → ℝ) x) -
        ∑ i : Fin 4, ∫ x : Space, V i x * directional i (φ : Space → ℝ) x := by
  rw [GraphDual.coefficientFunctional_apply, PiLp.inner_apply, Fin.sum_univ_succ]
  change inner ℝ g (valueLp φ) + ∑ i : Fin 4, inner ℝ (-V i) (directionalLp i φ) = _
  simp only [inner_neg_left, Finset.sum_neg_distrib, inner_valueLp, inner_directionalLp, sub_eq_add_neg]

theorem integrable_value_product_of_memLp (g : Space → ℝ)
    (hg : MemLp g 2 (volume : Measure Space)) (φ : D) :
    Integrable (fun x : Space => g x * (φ : Space → ℝ) x) volume :=
  (integrable_value_product (hg.toLp g) φ).congr
    (hg.coeFn_toLp.mono fun x hx => congrArg (· * (φ : Space → ℝ) x) hx)

theorem integrable_directional_product_of_memLp (V : Space → ℝ)
    (hV : MemLp V 2 (volume : Measure Space)) (i : Fin 4) (φ : D) :
    Integrable (fun x : Space => V x * directional i (φ : Space → ℝ) x) volume :=
  (integrable_directional_product (hV.toLp V) i φ).congr
    (hV.coeFn_toLp.mono fun x hx => congrArg (· * directional i (φ : Space → ℝ) x) hx)

theorem coefficientFunctional_test_of_memLp (g : Space → ℝ) (V : Fin 4 → Space → ℝ)
    (hg : MemLp g 2 (volume : Measure Space)) (hV : ∀ i, MemLp (V i) 2 (volume : Measure Space)) (φ : D) :
    GraphDual.coefficientFunctional J (coefficients (hg.toLp g) (fun i => (hV i).toLp (V i)))
        (GraphDual.testMap J φ) =
      (∫ x : Space, g x * (φ : Space → ℝ) x) -
        ∑ i : Fin 4, ∫ x : Space, V i x * directional i (φ : Space → ℝ) x := by
  rw [coefficientFunctional_test]
  congr 1
  · exact integral_congr_ae (hg.coeFn_toLp.mono fun x hx => congrArg (· * (φ : Space → ℝ) x) hx)
  · refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    exact (hV i).coeFn_toLp.mono fun x hx => congrArg (· * directional i (φ : Space → ℝ) x) hx

end AnalysisFormalization.X02.TestJetPairing
