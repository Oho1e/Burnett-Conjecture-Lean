module

public import AnalysisFormalization.Algebra.RealPolarization

@[expose] public section

/-! # Real tensor contractions under a Lorentz-frame change -/

noncomputable section

namespace AnalysisFormalization.RicciSymbol.TensorFrame

open scoped BigOperators

def signature (a : Index) : ℝ := if a = 0 then -1 else 1

def standardInverse : Tensor2 := fun a b => if a = b then signature a else 0

def inverseMetric (e : Tensor2) : Tensor2 := fun i j =>
  ∑ a, signature a * e i a * e j a

def tensor (e k : Tensor2) : Tensor2 := fun a b =>
  ∑ i, ∑ j, e i a * e j b * k i j

def covector (e : Tensor2) (ξ : Covector) : Covector := fun a =>
  ∑ i, e i a * ξ i

theorem metricTrace_transform (e k : Tensor2) :
    metricTrace (inverseMetric e) k = ∑ a, signature a * tensor e k a a := by
  calc
    _ = ∑ p : Index × Index, ∑ a, signature a * e p.1 a * e p.2 a * k p.1 p.2 := by
      simp only [Fintype.sum_prod_type, metricTrace, inverseMetric, Finset.sum_mul]
    _ = ∑ a, ∑ p : Index × Index, signature a * e p.1 a * e p.2 a * k p.1 p.2 :=
      Finset.sum_comm
    _ = _ := by
      simp only [Fintype.sum_prod_type, tensor, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      ring

theorem tensorPairing_transform (e k l : Tensor2) :
    tensorPairing (inverseMetric e) k l =
      ∑ a, ∑ b, signature a * signature b * tensor e k a b * tensor e l a b := by
  let component (u : Tensor2) (r p : Index × Index) : ℝ :=
    e p.1 r.1 * e p.2 r.2 * u p.1 p.2
  let term (r p q : Index × Index) : ℝ :=
    signature r.1 * signature r.2 * (component k r p * component l r q)
  calc
    _ = ∑ p, ∑ q, ∑ r, term r p q := by
      simp only [Fintype.sum_prod_type, tensorPairing, inverseMetric, Finset.sum_mul,
        Finset.mul_sum, term, component]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    _ = ∑ r, ∑ p, ∑ q, term r p q := by
      calc
        _ = ∑ p, ∑ r, ∑ q, term r p q :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = ∑ r : Index × Index, signature r.1 * signature r.2 *
          ((∑ p, component k r p) * (∑ q, component l r q)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul_sum]
      simp only [term, Finset.mul_sum]
    _ = _ := by
      simp only [Fintype.sum_prod_type, tensor, component, mul_assoc]

theorem metricTrace_standard (k : Tensor2) :
    metricTrace standardInverse k = ∑ a, signature a * k a a := by
  simp [metricTrace, standardInverse, ite_mul]

theorem tensorPairing_standard (k l : Tensor2) :
    tensorPairing standardInverse k l = ∑ a, ∑ b, signature a * signature b * k a b * l a b := by
  simp [tensorPairing, standardInverse, ite_mul, mul_ite]

theorem physicalPairing_transform (e k l : Tensor2) :
    physicalPairing (inverseMetric e) k l = physicalPairing standardInverse (tensor e k) (tensor e l) := by
  simp only [physicalPairing, metricTrace_standard, tensorPairing_standard,
    metricTrace_transform, tensorPairing_transform]

theorem tensor_symmetric (e k : Tensor2) (hk : IsSymmetricTensor k) :
    IsSymmetricTensor (tensor e k) := by
  intro a b
  rw [tensor, tensor, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hk j i]
  ring

theorem inverseMetric_symmetric (e : Tensor2) : IsSymmetricTensor (inverseMetric e) := by
  intro i j
  exact Finset.sum_congr rfl fun a _ => mul_right_comm (signature a) (e i a) (e j a)

theorem raiseCovector_transform (e : Tensor2) (ξ : Covector) (i : Index) :
    raiseCovector (inverseMetric e) ξ i = ∑ a, signature a * e i a * covector e ξ a := by
  simp only [raiseCovector, inverseMetric, covector, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
    mul_assoc (signature a * e i a) (e j a) (ξ j)

theorem contracted_standard (ξ : Covector) (k : Tensor2) (a : Index) :
    contracted standardInverse ξ k a = ∑ b, signature b * ξ b * k b a := by
  simp [contracted, raiseCovector, standardInverse, ite_mul]

theorem tensor_as_covector (e k : Tensor2) (a b : Index) :
    tensor e k a b = covector e (fun i => covector e (k i) b) a := by
  simp only [tensor, covector, Finset.mul_sum, mul_assoc]

theorem contracted_transform (e k : Tensor2) (ξ : Covector) (a : Index) :
    contracted standardInverse (covector e ξ) (tensor e k) a =
      ∑ j, e j a * contracted (inverseMetric e) ξ k j := by
  calc
    _ = ∑ i, raiseCovector (inverseMetric e) ξ i * covector e (k i) a := by
      have columns (b : Index) : tensor e k b a = ∑ i, e i b * covector e (k i) a :=
        tensor_as_covector e k b a
      simp only [contracted_standard, columns, raiseCovector_transform, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    _ = _ := by
      simp only [covector, contracted, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        mul_left_comm (raiseCovector (inverseMetric e) ξ i) (e j a) (k i j)

theorem tensor_product (e : Tensor2) (ξ v : Covector) (a b : Index) :
    tensor e (fun i j => ξ i * v j) a b = covector e ξ a * covector e v b := by
  rw [tensor, covector, covector, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem symbolNorm_eq_metricTrace (gInv : Tensor2) (ξ : Covector) :
    symbolNorm gInv ξ = metricTrace gInv (fun i j => ξ i * ξ j) := by
  simp only [symbolNorm, metricTrace, mul_assoc]

theorem symbolNorm_transform (e : Tensor2) (ξ : Covector) :
    symbolNorm (inverseMetric e) ξ = symbolNorm standardInverse (covector e ξ) := by
  simp only [symbolNorm_eq_metricTrace, metricTrace_transform, metricTrace_standard, tensor_product]

theorem null_kernel_transform (e k : Tensor2) (ξ : Covector)
    (hξ : ξ ≠ 0) (hs : symbolNorm (inverseMetric e) ξ = 0)
    (hk : ∀ i j, ricciSymbol (inverseMetric e) ξ k i j = 0) :
    ∀ a b, ricciSymbol standardInverse (covector e ξ) (tensor e k) a b = 0 := by
  have trace : metricTrace standardInverse (tensor e k) = metricTrace (inverseMetric e) k := by
    simp only [metricTrace_transform, metricTrace_standard]
  have frequency : symbolNorm standardInverse (covector e ξ) = 0 :=
    (symbolNorm_transform e ξ).symm.trans hs
  have contraction := (null_kernel_iff_contracted (inverseMetric e) ξ k hξ hs).mp hk
  have transformed (a : Index) : contracted standardInverse (covector e ξ) (tensor e k) a =
      metricTrace standardInverse (tensor e k) * covector e ξ a / 2 := by
    simp only [contracted_transform, trace, contraction, covector, Finset.mul_sum, div_eq_mul_inv]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  intro a b
  rw [ricciSymbol, frequency, transformed a, transformed b]
  ring

theorem covector_zero (e : Tensor2) : covector e 0 = 0 := by
  funext a
  simp [covector]

theorem tensor_injective (e : Tensor2) (he : Function.Injective (covector e)) :
    Function.Injective (tensor e) := by
  intro k l equal
  have columns (b : Index) : (fun i => covector e (k i) b) = fun i => covector e (l i) b := by
    apply he
    funext a
    simpa only [tensor_as_covector] using congrFun (congrFun equal a) b
  funext i
  apply he
  funext b
  exact congrFun (columns b) i

theorem covector_ne_zero (e : Tensor2) (he : Function.Injective (covector e))
    (ξ : Covector) (hξ : ξ ≠ 0) : covector e ξ ≠ 0 := by
  intro zero
  exact hξ (he (zero.trans (covector_zero e).symm))

theorem tensor_add (e k l : Tensor2) : tensor e (k + l) = tensor e k + tensor e l := by
  funext a b
  simp only [tensor, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem tensor_pureGauge (e : Tensor2) (ξ v : Covector) :
    tensor e (pureGauge ξ v) = pureGauge (covector e ξ) (covector e v) := by
  change tensor e ((fun i j => ξ i * v j) + (fun i j => v i * ξ j)) = _
  rw [tensor_add]
  funext a b
  simp only [Pi.add_apply, tensor_product, pureGauge]

/-- An invertible frame change in which the inverse metric has the prescribed normal form. -/
structure LorentzFrame (gInv : Tensor2) where
  components : Tensor2
  isBasis : Function.Bijective (covector components)
  inverseMetric_eq : inverseMetric components = gInv

end AnalysisFormalization.RicciSymbol.TensorFrame
