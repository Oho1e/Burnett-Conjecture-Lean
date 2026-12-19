module

public import AnalysisFormalization.Geometry.FiberMetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

/-! # The coordinate connection difference through first jets -/

noncomputable section

namespace AnalysisFormalization.Geometry.ConnectionDifference

open scoped BigOperators Topology
open AnalysisFormalization.RicciSymbol

abbrev FirstJet := Index → Tensor2
abbrev Connection := Index → Index → Index → ℝ

/-- The Christoffel coefficients with the output index lowered. -/
def koszul (dg : FirstJet) (b c d : Index) : ℝ :=
  (dg b c d + dg c b d - dg d b c) / 2

/-- Raise the output index of the Koszul expression. -/
def christoffel (gInv : Tensor2) (dg : FirstJet) : Connection := fun a b c =>
  ∑ d, gInv a d * koszul dg b c d

/-- The component covariant derivative of a covariant two-tensor. -/
def covariantJet (Γ : Connection) (h : Tensor2) (dh : FirstJet) : FirstJet := fun b c d =>
  dh b c d - (∑ e, Γ e b c * h e d) - ∑ e, Γ e b d * h c e

theorem koszul_sub (dg dk : FirstJet) (b c d : Index) :
    koszul (dg - dk) b c d = koszul dg b c d - koszul dk b c d := by
  simp only [koszul, Pi.sub_apply, add_div, sub_div]
  abel

private theorem koszul_symm (dg : FirstJet) (hs : ∀ d, IsSymmetricTensor (dg d))
    (b c d : Index) : koszul dg b c d = koszul dg c b d := by
  simp only [koszul, hs d b c, add_comm (dg b c d) (dg c b d)]

theorem christoffel_torsion_free (gInv : Tensor2) (dg : FirstJet)
    (hs : ∀ d, IsSymmetricTensor (dg d)) (a b c : Index) :
    christoffel gInv dg a b c = christoffel gInv dg a c b := by
  exact Finset.sum_congr rfl fun d _ => congrArg (gInv a d * ·) (koszul_symm dg hs b c d)

theorem inverse_contract (g gInv : Tensor2)
    (hi : ∀ a e, (∑ d, gInv a d * g d e) = if a = e then 1 else 0)
    (v : Covector) (a : Index) :
    (∑ d, gInv a d * (∑ e, g d e * v e)) = v a := by
  calc
    _ = ∑ e, (∑ d, gInv a d * g d e) * v e := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = _ := by simp [hi, ite_mul]

theorem lower_christoffel (g gInv : Tensor2) (dg : FirstJet)
    (hi : ∀ d e, (∑ a, g d a * gInv a e) = if d = e then 1 else 0)
    (b c d : Index) :
    (∑ a, g d a * christoffel gInv dg a b c) = koszul dg b c d :=
  inverse_contract gInv g hi (fun e => koszul dg b c e) d

private theorem lower_symmetric (g : Tensor2) (hg : IsSymmetricTensor g) (v : Covector)
    (d : Index) : (∑ e, v e * g e d) = ∑ e, g d e * v e := by
  exact Finset.sum_congr rfl fun e _ => by rw [hg e d, mul_comm]

theorem christoffel_metric_compatible (g gInv : Tensor2) (dg : FirstJet)
    (hg : IsSymmetricTensor g) (hs : ∀ d, IsSymmetricTensor (dg d))
    (hi : ∀ d e, (∑ a, g d a * gInv a e) = if d = e then 1 else 0)
    (b c d : Index) : covariantJet (christoffel gInv dg) g dg b c d = 0 := by
  change dg b c d - (∑ e, christoffel gInv dg e b c * g e d) -
    (∑ e, christoffel gInv dg e b d * g c e) = 0
  rw [lower_symmetric g hg (fun e => christoffel gInv dg e b c) d,
    lower_christoffel g gInv dg hi]
  have second : (∑ e, christoffel gInv dg e b d * g c e) = koszul dg b d c := by
    simpa only [mul_comm] using lower_christoffel g gInv dg hi b d c
  rw [second, koszul, koszul, hs b d c]
  ring

theorem koszul_covariantJet (Γ : Connection) (h : Tensor2) (dh : FirstJet)
    (hΓ : ∀ e b c, Γ e b c = Γ e c b) (hh : IsSymmetricTensor h) (b c d : Index) :
    koszul (covariantJet Γ h dh) b c d =
      koszul dh b c d - ∑ e, Γ e b c * h e d := by
  have correction :
      (∑ e, Γ e c b * h e d) = ∑ e, Γ e b c * h e d :=
    Finset.sum_congr rfl fun e _ => congrArg (· * h e d) (hΓ e c b)
  have cancelLeft :
      (∑ e, Γ e d b * h e c) = ∑ e, Γ e b d * h c e :=
    Finset.sum_congr rfl fun e _ => congrArg₂ (· * ·) (hΓ e d b) (hh e c)
  have cancelRight :
      (∑ e, Γ e d c * h b e) = ∑ e, Γ e c d * h b e :=
    Finset.sum_congr rfl fun e _ => congrArg (· * h b e) (hΓ e d c)
  simp only [koszul, covariantJet, correction, cancelLeft, cancelRight]
  ring

/-- Lower with the perturbed metric, subtract the background connection, and raise again. -/
theorem christoffel_difference (g₀ g₁ inv₀ inv₁ : Tensor2) (dg₀ dg₁ : FirstJet)
    (hg₀ : IsSymmetricTensor g₀) (hg₁ : IsSymmetricTensor g₁)
    (hdg₀ : ∀ d, IsSymmetricTensor (dg₀ d))
    (hi₀ : ∀ d e, (∑ a, g₀ d a * inv₀ a e) = if d = e then 1 else 0)
    (hi₁ : ∀ a e, (∑ d, inv₁ a d * g₁ d e) = if a = e then 1 else 0)
    (a b c : Index) :
    christoffel inv₁ dg₁ a b c - christoffel inv₀ dg₀ a b c =
      christoffel inv₁
        (covariantJet (christoffel inv₀ dg₀) (g₁ - g₀) (dg₁ - dg₀)) a b c := by
  let Γ := christoffel inv₀ dg₀
  have symm : IsSymmetricTensor (g₁ - g₀) := fun i j => congrArg₂ (· - ·) (hg₁ i j) (hg₀ i j)
  have lowered (d : Index) :
      koszul (covariantJet Γ (g₁ - g₀) (dg₁ - dg₀)) b c d =
        koszul dg₁ b c d - ∑ e, g₁ d e * Γ e b c := by
    rw [koszul_covariantJet Γ _ _ (christoffel_torsion_free inv₀ dg₀ hdg₀) symm, koszul_sub]
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [lower_symmetric g₁ hg₁ (fun e => Γ e b c) d, lower_symmetric g₀ hg₀ (fun e => Γ e b c) d]
    have base : (∑ e, g₀ d e * Γ e b c) = koszul dg₀ b c d :=
      lower_christoffel g₀ inv₀ dg₀ hi₀ b c d
    rw [base]
    abel
  have raised : (∑ d, inv₁ a d * (∑ e, g₁ d e * Γ e b c)) = Γ a b c :=
    inverse_contract g₁ inv₁ hi₁ (fun e => Γ e b c) a
  calc
    _ = (∑ d, inv₁ a d * koszul dg₁ b c d) -
        (∑ d, inv₁ a d * (∑ e, g₁ d e * Γ e b c)) := by rw [raised]; rfl
    _ = _ := by
      change _ = ∑ d, inv₁ a d * koszul (covariantJet Γ (g₁ - g₀) (dg₁ - dg₀)) b c d
      simp only [lowered, mul_sub, Finset.sum_sub_distrib]

abbrev CoordinateSpace := EuclideanSpace ℝ Index

def coordinateBasis : Module.Basis Index ℝ CoordinateSpace :=
  (EuclideanSpace.basisFun Index ℝ).toBasis

def coordinateJet (g : CoordinateSpace → Tensor2) (x : CoordinateSpace) : FirstJet :=
  fun d a b => fderiv ℝ (fun y => g y a b) x (EuclideanSpace.single d 1)

def DifferentiableComponentsAt (g : CoordinateSpace → Tensor2) (x : CoordinateSpace) : Prop :=
  ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x

private theorem component_derivative_congr (f k : CoordinateSpace → ℝ) (x : CoordinateSpace)
    (h : f =ᶠ[𝓝 x] k) (d : Index) :
    fderiv ℝ f x (EuclideanSpace.single d 1) = fderiv ℝ k x (EuclideanSpace.single d 1) :=
  DFunLike.congr_fun h.fderiv_eq (EuclideanSpace.single d 1)

theorem coordinateJet_symmetric (g : CoordinateSpace → Tensor2) (x : CoordinateSpace)
    (hs : ∀ᶠ y in 𝓝 x, IsSymmetricTensor (g y)) :
    ∀ d, IsSymmetricTensor (coordinateJet g x d) := by
  intro d a b
  exact component_derivative_congr _ _ x (hs.mono fun _ hy => hy a b) d

theorem coordinateJet_congr (g k : CoordinateSpace → Tensor2) (x : CoordinateSpace)
    (heq : g =ᶠ[𝓝 x] k) : coordinateJet g x = coordinateJet k x := by
  funext d a b
  exact component_derivative_congr _ _ x (heq.mono fun _ hy => congrFun (congrFun hy a) b) d

theorem coordinateJet_sub (g₁ g₀ : CoordinateSpace → Tensor2) (x : CoordinateSpace)
    (hd₁ : DifferentiableComponentsAt g₁ x) (hd₀ : DifferentiableComponentsAt g₀ x) :
    coordinateJet (fun y => g₁ y - g₀ y) x = coordinateJet g₁ x - coordinateJet g₀ x := by
  funext d a b
  simpa only [coordinateJet, Pi.sub_apply, sub_apply] using
    DFunLike.congr_fun (fderiv_fun_sub (hd₁ a b) (hd₀ a b)) (EuclideanSpace.single d 1)

def metricComponents (g : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace) :
    CoordinateSpace → Tensor2 := fun x => FiberMetric.covariant (g x) coordinateBasis

def metricInverse (g : LinearMap.BilinForm ℝ CoordinateSpace) (hg : g.Nondegenerate) : Tensor2 :=
  FiberMetric.contravariant g hg coordinateBasis

def metricConnection (g : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (x : CoordinateSpace) (hg : (g x).Nondegenerate) : Connection :=
  christoffel (metricInverse (g x) hg) (coordinateJet (metricComponents g) x)

def perturbationCovariantJet
    (g₀ g₁ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (x : CoordinateSpace) (hg₀ : (g₀ x).Nondegenerate) : FirstJet :=
  covariantJet (metricConnection g₀ x hg₀)
    (metricComponents g₁ x - metricComponents g₀ x)
    (coordinateJet (fun y => metricComponents g₁ y - metricComponents g₀ y) x)

theorem metricConnection_difference
    (g₀ g₁ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (x : CoordinateSpace) (hn₀ : (g₀ x).Nondegenerate) (hn₁ : (g₁ x).Nondegenerate)
    (hs₀ : ∀ᶠ y in 𝓝 x, (g₀ y).IsSymm) (hs₁ : ∀ᶠ y in 𝓝 x, (g₁ y).IsSymm)
    (hd₀ : DifferentiableComponentsAt (metricComponents g₀) x)
    (hd₁ : DifferentiableComponentsAt (metricComponents g₁) x) (a b c : Index) :
    metricConnection g₁ x hn₁ a b c - metricConnection g₀ x hn₀ a b c =
      christoffel (metricInverse (g₁ x) hn₁) (perturbationCovariantJet g₀ g₁ x hn₀) a b c := by
  have componentSymm (g : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
      (hs : ∀ᶠ y in 𝓝 x, (g y).IsSymm) : ∀ᶠ y in 𝓝 x, IsSymmetricTensor (metricComponents g y) :=
    hs.mono fun y hy => FiberMetric.covariant_symmetric (g y) hy coordinateBasis
  have difference := christoffel_difference
    (metricComponents g₀ x) (metricComponents g₁ x) (metricInverse (g₀ x) hn₀) (metricInverse (g₁ x) hn₁)
    (coordinateJet (metricComponents g₀) x) (coordinateJet (metricComponents g₁) x)
    (componentSymm g₀ hs₀).self_of_nhds (componentSymm g₁ hs₁).self_of_nhds
    (coordinateJet_symmetric _ x (componentSymm g₀ hs₀))
    (FiberMetric.covariant_mul_contravariant _ hn₀ hs₀.self_of_nhds coordinateBasis)
    (FiberMetric.contravariant_mul_covariant _ hn₁ hs₁.self_of_nhds coordinateBasis) a b c
  simpa only [metricConnection, perturbationCovariantJet, coordinateJet_sub _ _ x hd₁ hd₀] using difference

theorem metricConnection_difference_on
    (U : Set CoordinateSpace) (hU : IsOpen U)
    (g₀ g₁ : CoordinateSpace → LinearMap.BilinForm ℝ CoordinateSpace)
    (x : CoordinateSpace) (hx : x ∈ U)
    (hn₀ : (g₀ x).Nondegenerate) (hn₁ : (g₁ x).Nondegenerate)
    (hs₀ : ∀ y ∈ U, (g₀ y).IsSymm) (hs₁ : ∀ y ∈ U, (g₁ y).IsSymm)
    (hd₀ : ∀ a b, DifferentiableOn ℝ (fun y => metricComponents g₀ y a b) U)
    (hd₁ : ∀ a b, DifferentiableOn ℝ (fun y => metricComponents g₁ y a b) U)
    (a b c : Index) :
    metricConnection g₁ x hn₁ a b c - metricConnection g₀ x hn₀ a b c =
      christoffel (metricInverse (g₁ x) hn₁) (perturbationCovariantJet g₀ g₁ x hn₀) a b c := by
  have neighborhood := hU.mem_nhds hx
  exact metricConnection_difference g₀ g₁ x hn₀ hn₁
    (Filter.Eventually.mono neighborhood hs₀) (Filter.Eventually.mono neighborhood hs₁)
    (fun i j => (hd₀ i j x hx).differentiableAt neighborhood)
    (fun i j => (hd₁ i j x hx).differentiableAt neighborhood) a b c

end AnalysisFormalization.Geometry.ConnectionDifference
