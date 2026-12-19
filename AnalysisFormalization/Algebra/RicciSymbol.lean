module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The real Ricci symbol and its pure-gauge kernel

The component equations recover a gauge covector when the scalar symbol
is nonzero. On a pure gauge, the connection symbol factors into a raised
covector and two copies of the frequency covector.
-/

noncomputable section

namespace AnalysisFormalization.RicciSymbol

open scoped BigOperators

abbrev Index := Fin 4
abbrev Covector := Index → ℝ
abbrev Tensor2 := Index → Index → ℝ

def raiseCovector (gInv : Tensor2) (v : Covector) (a : Index) : ℝ :=
  ∑ d, gInv a d * v d

def raiseSecond (gInv k : Tensor2) (c a : Index) : ℝ :=
  ∑ d, gInv a d * k c d

def symbolNorm (gInv : Tensor2) (ξ : Covector) : ℝ :=
  ∑ a, ∑ b, gInv a b * ξ a * ξ b

def metricTrace (gInv k : Tensor2) : ℝ :=
  ∑ a, ∑ b, gInv a b * k a b

def contracted (gInv : Tensor2) (ξ : Covector) (k : Tensor2) (b : Index) : ℝ :=
  ∑ a, raiseCovector gInv ξ a * k a b

def ricciSymbol (gInv : Tensor2) (ξ : Covector) (k : Tensor2) (a b : Index) : ℝ :=
  (symbolNorm gInv ξ * k a b + ξ a * ξ b * metricTrace gInv k -
    ξ a * contracted gInv ξ k b - ξ b * contracted gInv ξ k a) / 2

def pureGauge (ξ v : Covector) (a b : Index) : ℝ :=
  ξ a * v b + v a * ξ b

def kernelGaugeVector (gInv : Tensor2) (ξ : Covector) (k : Tensor2) (b : Index) : ℝ :=
  (contracted gInv ξ k b - metricTrace gInv k * ξ b / 2) / symbolNorm gInv ξ

theorem kernel_eq_pureGauge (gInv : Tensor2) (ξ : Covector) (k : Tensor2)
    (hs : symbolNorm gInv ξ ≠ 0) (hk : ∀ a b, ricciSymbol gInv ξ k a b = 0) :
    k = pureGauge ξ (kernelGaugeVector gInv ξ k) := by
  let s := symbolNorm gInv ξ
  let t := metricTrace gInv k
  let q := contracted gInv ξ k
  let v := kernelGaugeVector gInv ξ k
  have hs' : s ≠ 0 := hs
  have scale (i : Index) : v i * s = q i - t * ξ i / 2 :=
    div_mul_cancel₀ _ hs'
  funext a b
  change k a b = pureGauge ξ v a b
  have balance : (s * k a b + ξ a * ξ b * t - ξ a * q b - ξ b * q a) / 2 = 0 :=
    hk a b
  apply mul_right_cancel₀ hs'
  calc
    k a b * s = ξ a * (q b - t * ξ b / 2) + ξ b * (q a - t * ξ a / 2) := by
      nlinarith only [balance]
    _ = ξ a * (v b * s) + ξ b * (v a * s) := by rw [scale, scale]
    _ = pureGauge ξ v a b * s := by
      unfold pureGauge
      ring

def connectionSymbol (gInv : Tensor2) (ξ : Covector) (k : Tensor2)
    (a b c : Index) : ℝ :=
  (ξ b * raiseSecond gInv k c a + ξ c * raiseSecond gInv k b a -
    raiseCovector gInv ξ a * k b c) / 2

def quadraticSymbol (gInv : Tensor2) (ξ : Covector) (k : Tensor2)
    (b c : Index) : ℝ :=
  ∑ a, ∑ e,
    (connectionSymbol gInv ξ k a c e * connectionSymbol gInv ξ k e b a -
      connectionSymbol gInv ξ k a a e * connectionSymbol gInv ξ k e b c)

theorem raiseSecond_pureGauge (gInv : Tensor2) (ξ v : Covector) (c a : Index) :
    raiseSecond gInv (pureGauge ξ v) c a =
      ξ c * raiseCovector gInv v a + v c * raiseCovector gInv ξ a := by
  calc
    _ = ∑ d, (ξ c * (gInv a d * v d) + v c * (gInv a d * ξ d)) := by
      unfold raiseSecond
      refine Finset.sum_congr rfl ?_
      intro d _
      unfold pureGauge
      ring
    _ = _ := by simp only [raiseCovector, Finset.sum_add_distrib, Finset.mul_sum]

theorem connectionSymbol_pureGauge (gInv : Tensor2) (ξ v : Covector) (a b c : Index) :
    connectionSymbol gInv ξ (pureGauge ξ v) a b c =
      ξ b * ξ c * raiseCovector gInv v a := by
  rw [connectionSymbol, raiseSecond_pureGauge, raiseSecond_pureGauge, pureGauge]
  ring

theorem quadraticSymbol_pureGauge (gInv : Tensor2) (ξ v : Covector) (b c : Index) :
    quadraticSymbol gInv ξ (pureGauge ξ v) b c = 0 := by
  let k := pureGauge ξ v
  have product_eq (a e : Index) :
      connectionSymbol gInv ξ k a c e * connectionSymbol gInv ξ k e b a =
        connectionSymbol gInv ξ k a a e * connectionSymbol gInv ξ k e b c := by
    simp only [k, connectionSymbol_pureGauge]
    ring
  change quadraticSymbol gInv ξ k b c = 0
  simp only [quadraticSymbol, product_eq, sub_self, Finset.sum_const_zero]

theorem quadraticSymbol_eq_zero_of_noncharacteristic_kernel
    (gInv : Tensor2) (ξ : Covector) (k : Tensor2)
    (hs : symbolNorm gInv ξ ≠ 0) (hk : ∀ a b, ricciSymbol gInv ξ k a b = 0)
    (b c : Index) : quadraticSymbol gInv ξ k b c = 0 := by
  calc
    _ = quadraticSymbol gInv ξ (pureGauge ξ (kernelGaugeVector gInv ξ k)) b c :=
      congrArg (fun tensor => quadraticSymbol gInv ξ tensor b c) (kernel_eq_pureGauge gInv ξ k hs hk)
    _ = 0 := quadraticSymbol_pureGauge gInv ξ (kernelGaugeVector gInv ξ k) b c

end AnalysisFormalization.RicciSymbol
