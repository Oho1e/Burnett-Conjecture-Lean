module

public import AnalysisFormalization.Analysis.Microlocal.Overlap.CompactClassicalQuantization
public import AnalysisFormalization.Analysis.Microlocal.Overlap.LocalClassicalPuncturedPrincipal

@[expose] public section

/-! Realize an open-chart full symbol after a compact left cutoff. -/
set_option autoImplicit false
set_option maxRecDepth 3400
set_option maxHeartbeats 3400000

noncomputable section
namespace AnalysisFormalization.Microlocal.Overlap

open Function Set MeasureTheory AnalysisFormalization.Fourier AnalysisFormalization.Geometry ConnectionDifference
open AnalysisFormalization.Microlocal.AngularCommutator (DegreeZero)
open AnalysisFormalization.Microlocal.BesselLocalization (physicalCoefficient)
open AnalysisFormalization.X02.SobolevTestJet (D test_smooth test_compactSupport)
open scoped BigOperators ContDiff InnerProduct Topology

local notation "E" => CoordinateSpace

def CompactLeftClassicalOperatorAux.angularPrincipalZeroExtension (a : E → E → ℂ) (x ξ : E) : ℂ := by
  classical
  exact if ξ = 0 then 0 else a x ξ

open CompactLeftClassicalOperatorAux

private theorem leftCutoff_exteriorBounds (χ : D) {U : Set E} (hU : IsOpen U)
    (hχ : tsupport (χ : E → ℝ) ⊆ U) {b a : E → E → ℂ}
    (hb : ContDiffOn ℝ ∞ (uncurry b) (U ×ˢ univ))
    (ha : ContDiffOn ℝ ∞ (uncurry a) (U ×ˢ ({0}ᶜ : Set E)))
    (R : ℝ) (hLarge : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ tsupport (χ : E → ℝ), ∀ ξ : E,
      R ≤ ‖ξ‖ → (1 + ‖ξ‖) * ‖iteratedFDeriv ℝ n (fun y => b y ξ - a y ξ) x‖ ≤ C) :
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : E, max 1 R ≤ ‖ξ‖ →
      (1 + ‖ξ‖) * ‖iteratedFDeriv ℝ n
        (fun y => leftCutoffClassicalSymbol χ b y ξ - leftCutoffClassicalSymbol χ a y ξ) x‖ ≤ C := by
  classical
  intro n
  let θ : E → ℂ := physicalCoefficient χ
  let S := tsupport (χ : E → ℝ)
  let q := leftCutoffClassicalSymbol χ (fun x ξ => b x ξ - a x ξ)
  have hθ : ContDiff ℝ ∞ θ := Complex.ofRealCLM.contDiff.comp (test_smooth χ)
  have hCutoffBound (m : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ S, ‖iteratedFDeriv ℝ m θ x‖ ≤ A := by
    have hDeriv : Continuous (iteratedFDeriv ℝ m θ) :=
      hθ.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    obtain ⟨A, hA⟩ := ((test_compactSupport χ).image hDeriv).isBounded.exists_norm_le
    refine ⟨max 0 A, le_max_left _ _, fun x hx => ?_⟩
    exact (hA _ (mem_image_of_mem (iteratedFDeriv ℝ m θ) hx)).trans (le_max_right _ _)
  choose A hA_nonneg hA using hCutoffBound
  choose B hB_nonneg hB using hLarge
  let C := ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * A k * B (n - k)
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA_nonneg k)) (hB_nonneg (n - k))
  refine ⟨C, hC, fun x ξ hξ => ?_⟩
  have hEq : (fun y => leftCutoffClassicalSymbol χ b y ξ - leftCutoffClassicalSymbol χ a y ξ) =
      fun y => q y ξ := by
    funext y
    exact (mul_sub (physicalCoefficient χ y) (b y ξ) (a y ξ)).symm
  rw [hEq]
  by_cases hx : x ∈ S
  · have hxU := hχ hx
    have hξ0 : ξ ∈ ({0}ᶜ : Set E) :=
      norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hξ))
    have hbξ : ContDiffOn ℝ ∞ (fun y => b y ξ) U :=
      hb.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hy => ⟨hy, mem_univ _⟩)
    have haξ : ContDiffOn ℝ ∞ (fun y => a y ξ) U :=
      ha.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hy => ⟨hy, hξ0⟩)
    have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have hProd := norm_iteratedFDerivWithin_mul_le hθ.contDiffOn (hbξ.sub haξ) hU.uniqueDiffOn hxU hn
    simp only [iteratedFDerivWithin_of_isOpen _ hU hxU] at hProd
    refine (mul_le_mul_of_nonneg_left hProd (by positivity : 0 ≤ 1 + ‖ξ‖)).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    calc
      _ = (n.choose k : ℝ) * ‖iteratedFDeriv ℝ k θ x‖ *
          ((1 + ‖ξ‖) * ‖iteratedFDeriv ℝ (n - k) (fun y => b y ξ - a y ξ) x‖) := by ring
      _ ≤ (n.choose k : ℝ) * A k * B (n - k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hA k x hx) (Nat.cast_nonneg _))
          (hB (n - k) x hx ξ ((le_max_right _ _).trans hξ)) (by positivity)
          (mul_nonneg (Nat.cast_nonneg _) (hA_nonneg k))
  · have hZero : iteratedFDeriv ℝ n (fun y => q y ξ) x = 0 := by
      by_contra h
      exact hx (leftCutoffClassicalSymbol_support χ (fun x ξ => b x ξ - a x ξ) ξ
        (support_iteratedFDeriv_subset n h))
    simpa only [hZero, norm_zero, mul_zero] using hC

/-- The local symbol itself supplies the bounded operator for the left-cutoff
pairing. Only the punctured principal data enter the assumptions. -/
theorem exists_compactLeftClassicalOperator
    (U : Set E) (hU : IsOpen U) (χ : D) (hχ : tsupport (χ : E → ℝ) ⊆ U)
    (b a : E → E → ℂ)
    (hb : ContDiffOn ℝ ∞ (uncurry b) (U ×ˢ univ))
    (ha : ContDiffOn ℝ ∞ (uncurry a) (U ×ˢ ({0}ᶜ : Set E)))
    (hDegree : ∀ x ∈ U, ∀ s : ℝ, 0 < s → ∀ ξ : E, ξ ≠ 0 → a x (s • ξ) = a x ξ)
    (R : ℝ) (hR : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ tsupport (χ : E → ℝ), ∀ ξ : E,
      R ≤ ‖ξ‖ → (1 + ‖ξ‖) * ‖iteratedFDeriv ℝ n (fun y => b y ξ - a y ξ) x‖ ≤ C) :
    ∃ T : ComplexL2 E →L[ℂ] ComplexL2 E,
      (∀ f v : SchwartzMap E ℂ, inner ℂ (f.toLp 2 volume) (T (v.toLp 2 volume)) =
        classicalLeftPairing (leftCutoffClassicalSymbol χ b) f v) ∧
      (∀ L : Set E, IsCompact L → HasLocalClassicalRepresentation T
        (leftCutoffClassicalSymbol χ (angularPrincipalZeroExtension a)) L) ∧
      (∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : E, max 1 R ≤ ‖ξ‖ →
        (1 + ‖ξ‖) * ‖iteratedFDeriv ℝ n
          (fun y => leftCutoffClassicalSymbol χ b y ξ - leftCutoffClassicalSymbol χ a y ξ) x‖ ≤ C) := by
  let a₀ := angularPrincipalZeroExtension a
  have hEq (x : E) (ξ : E) (hξ : ξ ≠ 0) : a₀ x ξ = a x ξ := by
    simp [a₀, angularPrincipalZeroExtension, hξ]
  have hDiff : ContDiffOn ℝ ∞ (uncurry a₀) (U ×ˢ ({0}ᶜ : Set E)) :=
    ha.congr fun z hz => hEq z.1 z.2 hz.2
  have hZero : ContDiffOn ℝ ∞ (fun x => a₀ x 0) U := by
    have hZeroEq : (fun x => a₀ x 0) = (fun _ => (0 : ℂ)) :=
      funext fun _ => ite_eq_left rfl
    rw [hZeroEq]
    exact contDiffOn_const
  have hDeg (x : E) (hx : x ∈ U) : DegreeZero (a₀ x) := by
    intro s hs ξ
    by_cases hξ : ξ = 0
    · rw [hξ, smul_zero]
    · rw [hEq _ _ (smul_ne_zero hs.ne' hξ), hEq _ _ hξ]
      exact hDegree x hx s hs ξ hξ
  have hB : ContDiff ℝ ∞ (uncurry (leftCutoffClassicalSymbol χ b)) := by
    simpa only [univ_prod_univ, contDiffOn_univ] using
      leftCutoffClassicalSymbol_smoothOn χ hU isOpen_univ hχ hb
  have hLarge := leftCutoff_exteriorBounds χ hU hχ hb ha R hR
  have hLarge₀ : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : E, max 1 R ≤ ‖ξ‖ →
      (1 + ‖ξ‖) * ‖iteratedFDeriv ℝ n
        (fun y => leftCutoffClassicalSymbol χ b y ξ - leftCutoffClassicalSymbol χ a₀ y ξ) x‖ ≤ C := by
    intro n
    obtain ⟨C, hC, hLim⟩ := hLarge n
    refine ⟨C, hC, fun x ξ hξ => ?_⟩
    have hnz : ξ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hξ))
    simpa only [leftCutoffClassicalSymbol, hEq _ _ hnz] using hLim x ξ hξ
  obtain ⟨T, hAct, hRep⟩ := exists_classicalFullSymbolOperator _ _ _ (test_compactSupport χ)
    (leftCutoffClassicalSymbol_support χ b) (leftCutoffClassicalSymbol_support χ a₀) hB
    (leftCutoffClassicalSymbol_smoothOn χ hU isOpen_compl_singleton hχ hDiff)
    (leftCutoffClassicalSymbol_smoothZero χ hU hχ hZero)
    (leftCutoffClassicalSymbol_degreeZero χ hχ hDeg) (max 1 R) hLarge₀
  exact ⟨T, hAct, hRep, hLarge⟩

end AnalysisFormalization.Microlocal.Overlap
