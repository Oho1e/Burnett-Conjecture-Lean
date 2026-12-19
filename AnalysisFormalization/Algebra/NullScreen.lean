module

public import AnalysisFormalization.Algebra.RealPolarization
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace AnalysisFormalization.RicciSymbol.NullScreen

open scoped BigOperators

def minkowskiInverse : Tensor2 :=
  fun a b => if a = b then (if a = 0 then -1 else 1) else 0

/-- A fixed nonzero null covector in the standard coordinates. -/
def nullCovector : Covector :=
  fun a => if a = 0 then -1 else if a = 1 then 1 else 0

theorem minkowskiInverse_symmetric : IsSymmetricTensor minkowskiInverse := by
  intro a b
  by_cases h : a = b
  · subst b
    rfl
  · simp [minkowskiInverse, h, Ne.symm h]

theorem nullCovector_ne_zero : nullCovector ≠ 0 := by
  intro equal
  have first := congrFun equal (0 : Index)
  norm_num [nullCovector] at first

theorem nullCovector_symbolNorm : symbolNorm minkowskiInverse nullCovector = 0 := by
  norm_num [symbolNorm, minkowskiInverse, nullCovector, Fin.sum_univ_succ, Fin.isValue]

/-- The longitudinal constraints and the trace-free constraint on the two screen indices. -/
theorem kernel_constraints (k : Tensor2) (hkSymm : IsSymmetricTensor k)
    (hk : ∀ a b, ricciSymbol minkowskiInverse nullCovector k a b = 0) :
    k 0 0 + 2 * k 0 1 + k 1 1 = 0 ∧
    k 0 2 + k 1 2 = 0 ∧ k 0 3 + k 1 3 = 0 ∧ k 2 2 + k 3 3 = 0 := by
  have contractedKernel :=
    (null_kernel_iff_contracted minkowskiInverse nullCovector k
      nullCovector_ne_zero nullCovector_symbolNorm).mp hk
  have time := contractedKernel 0
  have longitudinal := contractedKernel 1
  have transverseOne := contractedKernel 2
  have transverseTwo := contractedKernel 3
  simp [contracted, raiseCovector, metricTrace, minkowskiInverse,
    nullCovector, Fin.sum_univ_succ, Fin.isValue, hkSymm 1 0] at time longitudinal transverseOne transverseTwo
  exact ⟨by linarith only [time, longitudinal], transverseOne, transverseTwo,
    by linarith only [time, longitudinal]⟩

/-- The two independent components of a trace-free symmetric screen tensor. -/
def screenTensor (a b : ℝ) : Tensor2 := fun i j =>
  if i = 2 ∧ j = 2 then a else
  if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then b else
  if i = 3 ∧ j = 3 then -a else 0

theorem screenTensor_symmetric (a b : ℝ) : IsSymmetricTensor (screenTensor a b) := by
  intro i j
  simp [screenTensor, and_comm, or_comm]

private theorem screen_trace_zero (a b : ℝ) :
    metricTrace minkowskiInverse (screenTensor a b) = 0 := by
  simp [metricTrace, minkowskiInverse, screenTensor, Fin.sum_univ_succ, Fin.isValue]

theorem screenTensor_kernel (a b : ℝ) :
    ∀ i j, ricciSymbol minkowskiInverse nullCovector (screenTensor a b) i j = 0 := by
  apply (null_kernel_iff_contracted minkowskiInverse nullCovector (screenTensor a b)
    nullCovector_ne_zero nullCovector_symbolNorm).mpr
  rw [screen_trace_zero]
  intro i
  fin_cases i <;> simp [contracted, raiseCovector, minkowskiInverse, nullCovector,
    screenTensor, Fin.sum_univ_succ, Fin.isValue]

/-- The gauge covector recovered from the longitudinal components of the tensor. -/
def gaugeVector (k : Tensor2) : Covector := fun i =>
  if i = 0 then -k 0 0 / 2 else
  if i = 1 then k 1 1 / 2 else
  if i = 2 then -k 0 2 else -k 0 3

theorem kernel_decomposition (k : Tensor2) (hkSymm : IsSymmetricTensor k)
    (hk : ∀ a b, ricciSymbol minkowskiInverse nullCovector k a b = 0) :
    k = pureGauge nullCovector (gaugeVector k) + screenTensor (k 2 2) (k 2 3) := by
  obtain ⟨longitudinal, first, second, traceFree⟩ := kernel_constraints k hkSymm hk
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [pureGauge, nullCovector, gaugeVector, screenTensor, Fin.isValue, hkSymm 1 0,
      hkSymm 2 0, hkSymm 3 0, hkSymm 2 1, hkSymm 3 1, hkSymm 3 2] <;>
    linarith only [longitudinal, first, second, traceFree]

private theorem screen_pairing (a b c d : ℝ) :
    physicalPairing minkowskiInverse (screenTensor a b) (screenTensor c d) =
      2 * (a * c + b * d) := by
  simp [physicalPairing, screen_trace_zero, tensorPairing, minkowskiInverse,
    screenTensor, Fin.sum_univ_succ, Fin.isValue]
  ring

/-- Gauge annihilation reduces the pairing to the two screen components. -/
theorem physicalPairing_eq_screen (k l : Tensor2)
    (hkSymm : IsSymmetricTensor k) (hlSymm : IsSymmetricTensor l)
    (hk : ∀ a b, ricciSymbol minkowskiInverse nullCovector k a b = 0)
    (hl : ∀ a b, ricciSymbol minkowskiInverse nullCovector l a b = 0) :
    physicalPairing minkowskiInverse k l =
      2 * (k 2 2 * l 2 2 + k 2 3 * l 2 3) := by
  let screen (t : Tensor2) := screenTensor (t 2 2) (t 2 3)
  have removeGauge (u t : Tensor2) (huSymm : IsSymmetricTensor u)
      (hu : ∀ a b, ricciSymbol minkowskiInverse nullCovector u a b = 0)
      (htSymm : IsSymmetricTensor t)
      (ht : ∀ a b, ricciSymbol minkowskiInverse nullCovector t a b = 0) :
      physicalPairing minkowskiInverse u t = physicalPairing minkowskiInverse u (screen t) := by
    calc
      _ = physicalPairing minkowskiInverse u (pureGauge nullCovector (gaugeVector t) + screen t) :=
        congrArg (physicalPairing minkowskiInverse u) (kernel_decomposition t htSymm ht)
      _ = _ := by
        rw [physicalPairing_add_right, physicalPairing_pureGauge_eq_zero_of_null_kernel
          minkowskiInverse nullCovector u (gaugeVector t) minkowskiInverse_symmetric
          huSymm nullCovector_ne_zero nullCovector_symbolNorm hu, zero_add]
  calc
    _ = physicalPairing minkowskiInverse k (screen l) := removeGauge k l hkSymm hk hlSymm hl
    _ = physicalPairing minkowskiInverse (screen l) k :=
      physicalPairing_comm _ _ _ minkowskiInverse_symmetric
    _ = physicalPairing minkowskiInverse (screen l) (screen k) :=
      removeGauge (screen l) k (screenTensor_symmetric _ _) (screenTensor_kernel _ _) hkSymm hk
    _ = physicalPairing minkowskiInverse (screen k) (screen l) :=
      physicalPairing_comm _ _ _ minkowskiInverse_symmetric
    _ = _ := screen_pairing _ _ _ _

theorem physicalPairing_self_eq_screen (k : Tensor2)
    (hkSymm : IsSymmetricTensor k)
    (hk : ∀ a b, ricciSymbol minkowskiInverse nullCovector k a b = 0) :
    physicalPairing minkowskiInverse k k = 2 * ((k 2 2)^2 + (k 2 3)^2) := by
  simpa only [pow_two] using physicalPairing_eq_screen k k hkSymm hkSymm hk hk

theorem physicalPairing_self_nonneg (k : Tensor2)
    (hkSymm : IsSymmetricTensor k)
    (hk : ∀ a b, ricciSymbol minkowskiInverse nullCovector k a b = 0) :
    0 ≤ physicalPairing minkowskiInverse k k := by
  rw [physicalPairing_self_eq_screen k hkSymm hk]
  positivity

theorem physicalPairing_self_eq_zero_iff_pureGauge (k : Tensor2)
    (hkSymm : IsSymmetricTensor k)
    (hk : ∀ a b, ricciSymbol minkowskiInverse nullCovector k a b = 0) :
    physicalPairing minkowskiInverse k k = 0 ↔
      ∃ v : Covector, k = pureGauge nullCovector v := by
  constructor
  · intro zero
    rw [physicalPairing_self_eq_screen k hkSymm hk, mul_eq_zero,
      add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at zero
    rcases zero.resolve_left (by norm_num) with ⟨a, b⟩
    have a0 : k 2 2 = 0 := by simpa only [pow_two, mul_eq_zero, or_self] using a
    have b0 : k 2 3 = 0 := by simpa only [pow_two, mul_eq_zero, or_self] using b
    refine ⟨gaugeVector k, (kernel_decomposition k hkSymm hk).trans ?_⟩
    rw [a0, b0]
    funext i j
    simp [screenTensor]
  · rintro ⟨v, hv⟩
    rw [show physicalPairing minkowskiInverse k k =
      physicalPairing minkowskiInverse k (pureGauge nullCovector v) from
        congrArg (physicalPairing minkowskiInverse k) hv]
    exact physicalPairing_pureGauge_eq_zero_of_null_kernel minkowskiInverse nullCovector k v
      minkowskiInverse_symmetric hkSymm nullCovector_ne_zero nullCovector_symbolNorm hk

end AnalysisFormalization.RicciSymbol.NullScreen
