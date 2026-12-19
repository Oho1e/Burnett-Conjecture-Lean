module

public import AnalysisFormalization.Geometry.ConnectionDifference

@[expose] public section

/-! # The exact Ricci difference for two torsion-free connections -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.Geometry.CurvatureDifference

open scoped BigOperators
open AnalysisFormalization.RicciSymbol
open AnalysisFormalization.Geometry.ConnectionDifference

abbrev ConnectionJet := Index → Connection

def covariantDerivative (Γ C : Connection) (dC : ConnectionJet)
    (d a b c : Index) : ℝ :=
  dC d a b c + ∑ e,
    (Γ a d e * C e b c - Γ e d b * C a e c - Γ e d c * C a b e)

def ricci (Γ : Connection) (dΓ : ConnectionJet) (b c : Index) : ℝ :=
  ∑ a, (dΓ a a b c - dΓ c a b a +
    ∑ e, (Γ a a e * Γ e b c - Γ a c e * Γ e b a))

def covariantDivergenceDifference (Γ C : Connection) (dC : ConnectionJet)
    (b c : Index) : ℝ :=
  ∑ a, (covariantDerivative Γ C dC a a b c -
    covariantDerivative Γ C dC c a b a)

def quadraticDifference (C : Connection) (b c : Index) : ℝ :=
  ∑ a, ∑ e, (C a a e * C e b c - C a c e * C e b a)

theorem covariant_contraction (Γ C : Connection) (dC : ConnectionJet)
    (hΓ : ∀ a b c, Γ a b c = Γ a c b)
    (hC : ∀ a b c, C a b c = C a c b) (a b c : Index) :
    covariantDerivative Γ C dC a a b c - covariantDerivative Γ C dC c a b a =
      dC a a b c - dC c a b a + ∑ e,
        (Γ a a e * C e b c + C a a e * Γ e b c -
          Γ a c e * C e b a - C a c e * Γ e b a) := by
  unfold covariantDerivative
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hΓ e a b, hΓ e c b, hΓ e c a, hC a e c, hC a e a]
  ring

theorem ricci_add (Γ C : Connection) (dΓ dC : ConnectionJet)
    (hΓ : ∀ a b c, Γ a b c = Γ a c b)
    (hC : ∀ a b c, C a b c = C a c b) (b c : Index) :
    ricci (Γ + C) (dΓ + dC) b c - ricci Γ dΓ b c =
      covariantDivergenceDifference Γ C dC b c + quadraticDifference C b c := by
  unfold ricci covariantDivergenceDifference quadraticDifference
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [covariant_contraction Γ C dC hΓ hC]
  simp only [Pi.add_apply]
  have quadratic :
      (∑ e, ((Γ a a e + C a a e) * (Γ e b c + C e b c) -
        (Γ a c e + C a c e) * (Γ e b a + C e b a))) =
      (∑ e, (Γ a a e * Γ e b c - Γ a c e * Γ e b a)) +
        (∑ e, (Γ a a e * C e b c + C a a e * Γ e b c -
          Γ a c e * C e b a - C a c e * Γ e b a)) +
        ∑ e, (C a a e * C e b c - C a c e * C e b a) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e _ => by ring)
  linarith only [quadratic]

theorem ricci_difference (Γ₀ Γ₁ : Connection) (dΓ₀ dΓ₁ : ConnectionJet)
    (hΓ₀ : ∀ a b c, Γ₀ a b c = Γ₀ a c b)
    (hΓ₁ : ∀ a b c, Γ₁ a b c = Γ₁ a c b) (b c : Index) :
    ricci Γ₁ dΓ₁ b c - ricci Γ₀ dΓ₀ b c =
      covariantDivergenceDifference Γ₀ (Γ₁ - Γ₀) (dΓ₁ - dΓ₀) b c +
        quadraticDifference (Γ₁ - Γ₀) b c := by
  have symmetric (a b c : Index) : (Γ₁ - Γ₀) a b c = (Γ₁ - Γ₀) a c b := by
    simp only [Pi.sub_apply, hΓ₁ a b c, hΓ₀ a b c]
  simpa only [add_sub_cancel] using
    ricci_add Γ₀ (Γ₁ - Γ₀) dΓ₀ (dΓ₁ - dΓ₀) hΓ₀ symmetric b c

def coordinateConnectionJet (Γ : CoordinateSpace → Connection)
    (x : CoordinateSpace) : ConnectionJet :=
  fun d a b c => fderiv ℝ (fun y => Γ y a b c) x (EuclideanSpace.single d 1)

def DifferentiableConnectionAt (Γ : CoordinateSpace → Connection)
    (x : CoordinateSpace) : Prop :=
  ∀ a b c, DifferentiableAt ℝ (fun y => Γ y a b c) x

def coordinateRicci (Γ : CoordinateSpace → Connection) (x : CoordinateSpace)
    (b c : Index) : ℝ := ricci (Γ x) (coordinateConnectionJet Γ x) b c

theorem coordinateConnectionJet_sub (Γ₁ Γ₀ : CoordinateSpace → Connection)
    (x : CoordinateSpace) (hd₁ : DifferentiableConnectionAt Γ₁ x)
    (hd₀ : DifferentiableConnectionAt Γ₀ x) :
    coordinateConnectionJet (fun y => Γ₁ y - Γ₀ y) x =
      coordinateConnectionJet Γ₁ x - coordinateConnectionJet Γ₀ x := by
  funext d a b c
  simp only [coordinateConnectionJet, Pi.sub_apply, fderiv_fun_sub (hd₁ a b c) (hd₀ a b c),
    sub_apply]

theorem coordinateRicci_difference (Γ₀ Γ₁ : CoordinateSpace → Connection)
    (x : CoordinateSpace)
    (hΓ₀ : ∀ a b c, Γ₀ x a b c = Γ₀ x a c b)
    (hΓ₁ : ∀ a b c, Γ₁ x a b c = Γ₁ x a c b)
    (hd₀ : DifferentiableConnectionAt Γ₀ x)
    (hd₁ : DifferentiableConnectionAt Γ₁ x) (b c : Index) :
    coordinateRicci Γ₁ x b c - coordinateRicci Γ₀ x b c =
      covariantDivergenceDifference (Γ₀ x) (Γ₁ x - Γ₀ x)
        (coordinateConnectionJet (fun y => Γ₁ y - Γ₀ y) x) b c +
      quadraticDifference (Γ₁ x - Γ₀ x) b c := by
  rw [coordinateConnectionJet_sub Γ₁ Γ₀ x hd₁ hd₀]
  exact ricci_difference (Γ₀ x) (Γ₁ x) _ _ hΓ₀ hΓ₁ b c

theorem coordinateRicci_vacuum_identity (Γ₀ Γ₁ : CoordinateSpace → Connection)
    (x : CoordinateSpace)
    (hΓ₀ : ∀ a b c, Γ₀ x a b c = Γ₀ x a c b)
    (hΓ₁ : ∀ a b c, Γ₁ x a b c = Γ₁ x a c b)
    (hd₀ : DifferentiableConnectionAt Γ₀ x)
    (hd₁ : DifferentiableConnectionAt Γ₁ x)
    (hVac : ∀ b c, coordinateRicci Γ₁ x b c = 0) (b c : Index) :
    0 = coordinateRicci Γ₀ x b c +
      covariantDivergenceDifference (Γ₀ x) (Γ₁ x - Γ₀ x)
        (coordinateConnectionJet (fun y => Γ₁ y - Γ₀ y) x) b c +
      quadraticDifference (Γ₁ x - Γ₀ x) b c := by
  have exactDifference := coordinateRicci_difference Γ₀ Γ₁ x hΓ₀ hΓ₁ hd₀ hd₁ b c
  rw [hVac b c, zero_sub] at exactDifference
  linarith only [exactDifference]

end AnalysisFormalization.Geometry.CurvatureDifference
