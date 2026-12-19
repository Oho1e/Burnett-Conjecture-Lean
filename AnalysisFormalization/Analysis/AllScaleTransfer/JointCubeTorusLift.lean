module

public import AnalysisFormalization.Analysis.AllScaleTransfer.JointCubeFourier
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section

/-! # Continuous periodic extensions of profiles that vanish on cube faces -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A05.BoxFourier

open Set Topology

def centeredUnitFourierCube : Set (BoxIndex → ℝ) := Icc (fun _ => -(1 / 2)) (fun _ => 1 / 2)

def centeredUnitTorusMod (x : BoxIndex → ℝ) : UnitAddTorus BoxIndex := fun j => (x j : UnitAddCircle)

theorem continuous_centered_unit_torus_mod : Continuous centeredUnitTorusMod :=
  continuous_pi fun j => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply j)

private def representative (t : UnitAddCircle) : Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1) :=
  AddCircle.equivIco (1 : ℝ) (-(1 / 2)) t

private def torusRepresentative (t : UnitAddTorus BoxIndex) : BoxIndex → ℝ := fun j => representative (t j)

private theorem representative_mem (t : UnitAddTorus BoxIndex) : torusRepresentative t ∈ centeredUnitFourierCube := by
  constructor
  · exact fun j => (representative (t j)).2.1
  · intro j
    have upper := (representative (t j)).2.2
    change torusRepresentative t j < -(1 / 2) + 1 at upper
    linarith

private theorem representative_mod (t : UnitAddTorus BoxIndex) : centeredUnitTorusMod (torusRepresentative t) = t := by
  funext j
  exact (AddCircle.equivIco (1 : ℝ) (-(1 / 2))).symm_apply_apply (t j)

private theorem representative_unique (t : UnitAddTorus BoxIndex) (j : BoxIndex) {a : ℝ}
    (ha : a ∈ Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1)) (periodic_eq : t j = (a : UnitAddCircle)) :
    torusRepresentative t j = a := by
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (representative (t j)).2 ha).mp
  exact (congrFun (representative_mod t) j).trans periodic_eq

private theorem boundary_mod : ((1 / 2 : ℝ) : UnitAddCircle) = ((-(1 / 2) : ℝ) : UnitAddCircle) := by
  calc
    _ = (((-(1 / 2) + 1 : ℝ) : UnitAddCircle)) := congrArg ((↑) : ℝ → UnitAddCircle) (by norm_num)
    _ = _ := AddCircle.coe_add_period (1 : ℝ) (-(1 / 2))

private theorem representative_agrees {E : Type*} [Zero E] (f : (BoxIndex → ℝ) → E)
    (boundary : ∀ x ∈ centeredUnitFourierCube, (∃ j, x j = -(1 / 2) ∨ x j = 1 / 2) → f x = 0)
    (x : BoxIndex → ℝ) (hx : x ∈ centeredUnitFourierCube) : f (torusRepresentative (centeredUnitTorusMod x)) = f x := by
  let t := centeredUnitTorusMod x
  by_cases upper_face : ∃ j, x j = 1 / 2
  · obtain ⟨j, face_eq⟩ := upper_face
    have boundary_eq : t j = ((-(1 / 2) : ℝ) : UnitAddCircle) := by
      dsimp only [t, centeredUnitTorusMod]
      rw [face_eq, boundary_mod]
    have lower_face : torusRepresentative t j = -(1 / 2) :=
      representative_unique t j (by constructor <;> norm_num) boundary_eq
    exact (boundary _ (representative_mem t) ⟨j, Or.inl lower_face⟩).trans
      (boundary _ hx ⟨j, Or.inr face_eq⟩).symm
  · apply congrArg f
    funext j
    have below : x j < 1 / 2 := lt_of_le_of_ne (hx.2 j) (fun eq => upper_face ⟨j, eq⟩)
    exact representative_unique t j ⟨hx.1 j, by linarith⟩ rfl

theorem exists_centered_unit_torus_lift {E : Type*} [Zero E] [TopologicalSpace E]
    (f : (BoxIndex → ℝ) → E) (hf : Continuous f)
    (boundary : ∀ x ∈ centeredUnitFourierCube, (∃ j, x j = -(1 / 2) ∨ x j = 1 / 2) → f x = 0) :
    ∃ F : C(UnitAddTorus BoxIndex, E), ∀ x ∈ centeredUnitFourierCube, F (centeredUnitTorusMod x) = f x := by
  have compact_cube : IsCompact centeredUnitFourierCube := isCompact_Icc
  have : CompactSpace ↥centeredUnitFourierCube := isCompact_iff_compactSpace.mp compact_cube
  let q : ↥centeredUnitFourierCube → UnitAddTorus BoxIndex := centeredUnitTorusMod ∘ Subtype.val
  have surjective : Function.Surjective q := fun t => ⟨⟨torusRepresentative t, representative_mem t⟩, representative_mod t⟩
  have quotient : IsQuotientMap q := IsQuotientMap.of_surjective_continuous surjective
    (continuous_centered_unit_torus_mod.comp continuous_subtype_val)
  have agrees : (f ∘ torusRepresentative) ∘ q = f ∘ (Subtype.val : ↥centeredUnitFourierCube → _) :=
    funext fun x => representative_agrees f boundary x x.2
  have lift_continuous : Continuous (f ∘ torusRepresentative) :=
    quotient.continuous_iff.mpr (agrees.symm ▸ hf.comp continuous_subtype_val)
  exact ⟨⟨f ∘ torusRepresentative, lift_continuous⟩, representative_agrees f boundary⟩

end AnalysisFormalization.A05.BoxFourier
