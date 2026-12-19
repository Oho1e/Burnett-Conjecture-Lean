module

public import AnalysisFormalization.Analysis.CubicEnergy.CompleteEnergy.SymbolSeminormLowSegment
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! # Sphere derivative estimates for the low and high symbols -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open Metric Set Finset AnalysisFormalization.RicciSymbol
open scoped ContDiff Topology

theorem compact_derivative_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (N : ℕ) {S U : Set X} (SCompact : IsCompact S) (UOpen : IsOpen U) (sub : S ⊆ U)
    (f : X → ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, i ≤ N → ∀ x ∈ S,
      ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  classical
  have bound_at_order (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
    have order : (i : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have continuous_jet : ContinuousOn (iteratedFDeriv ℝ i f) U :=
      (hf.continuousOn_iteratedFDerivWithin order UOpen.uniqueDiffOn).congr
        (fun _ hx => (iteratedFDerivWithin_of_isOpen i UOpen hx).symm)
    obtain ⟨C, bound⟩ := SCompact.bddAbove_image (continuous_jet.norm.mono sub)
    exact ⟨max 0 C, le_max_left _ _, fun x hx => (bound (mem_image_of_mem _ hx)).trans (le_max_right _ _)⟩
  choose C C_nonneg bound using bound_at_order
  refine ⟨∑ i ∈ range (N + 1), C i, sum_nonneg (fun i _ => C_nonneg i), ?_⟩
  intro i hi x hx
  have in_range : i ∈ range (N + 1) := Finset.mem_range.mpr (by omega)
  exact (bound i x hx).trans (single_le_sum (fun k _ => C_nonneg k) in_range)

/-- A fixed smooth symbol on the punctured space has bounded sphere
derivatives through each prescribed order. -/
theorem compact_sphere_jet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ProperSpace X] (N : ℕ) (f : X → ℝ) (hf : ContDiffOn ℝ ∞ f {x | x ≠ 0}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, i ≤ N → ∀ x ∈ sphere (0 : X) 1,
      ‖iteratedFDeriv ℝ i f x‖ ≤ C :=
  compact_derivative_bound N (isCompact_sphere (0 : X) 1) isClosed_singleton.isOpen_compl
    (fun _ hx => ne_of_mem_sphere hx (by norm_num)) f hf

theorem product_jet_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {V : Set X}
    (VOpen : IsOpen V) {f g : X → ℝ} (hf : ContDiffOn ℝ ∞ f V) (hg : ContDiffOn ℝ ∞ g V)
    {x : X} (hx : x ∈ V) {i N : ℕ} (hi : i ≤ N) {A B : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (massF : ∀ k : ℕ, k ≤ N → ‖iteratedFDeriv ℝ k f x‖ ≤ A)
    (massG : ∀ k : ℕ, k ≤ N → ‖iteratedFDeriv ℝ k g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ i (fun x => f x * g x) x‖ ≤ (2 : ℝ) ^ N * A * B := by
  have order : (i : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have product := norm_iteratedFDerivWithin_mul_le hf hg VOpen.uniqueDiffOn hx order
  simp only [iteratedFDerivWithin_of_isOpen _ VOpen hx] at product
  refine product.trans ?_
  have binomial_sum : (∑ k ∈ range (i + 1), (i.choose k : ℝ)) = (2 : ℝ) ^ i := by
    exact_mod_cast Nat.sum_range_choose i
  calc
    _ ≤ ∑ k ∈ range (i + 1), (i.choose k : ℝ) * A * B := by
      refine sum_le_sum fun k hk => ?_
      have hkN : k ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left (massF k hkN) (Nat.cast_nonneg _))
        (massG (i - k) (by omega)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) A0)
    _ = (2 : ℝ) ^ i * A * B := by rw [← Finset.sum_mul, ← Finset.sum_mul, binomial_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hi) A0) B0

/-- The cutoff low symbol inherits the derivative bound for the low
average, with local vanishing wherever separation fails. -/
theorem low_symbol_sphere_jet (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b : E → ℝ), ContDiffOn ℝ ∞ b {x | x ≠ 0} →
      (∀ (s : ℝ), 0 < s → ∀ x, b (s • x) = s * b x) → ∀ (D : ℝ), 0 ≤ D →
      (∀ i : ℕ, i ≤ N + 1 → ∀ x ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ i b x‖ ≤ D) →
      ∀ (j : Index) (i : ℕ), i ≤ N → ∀ u ∈ sphere (0 : Freq8) 1,
      ‖iteratedFDeriv ℝ i (fun w => lowSymbol b j (splitFreq w).1 (splitFreq w).2) u‖ ≤ K * D := by
  let U : Set Freq8 := {u | u ≠ 0}
  let weight (u : Freq8) := lowWeight (splitFreq u).1 (splitFreq u).2
  have weight_smooth : ContDiffOn ℝ ∞ weight U :=
    lowWeight_contDiffOn.comp splitFreq.contDiff.contDiffOn
      (fun _ hu zero_split => hu (splitFreq.injective (zero_split.trans splitFreq.map_zero.symm)))
  have safe_punctured : lowJetSafe ⊆ U := by
    intro u hu zero_u
    change u = 0 at zero_u
    simp [lowJetSafe, zero_u] at hu
  obtain ⟨C, C_nonneg, weight_bound⟩ := compact_sphere_jet N weight weight_smooth
  obtain ⟨K, K_nonneg, average_bound⟩ := low_derivative_average_jet N
  have prefactor_nonneg : 0 ≤ (2 : ℝ) ^ N * C * K :=
    mul_nonneg (mul_nonneg (by positivity) C_nonneg) K_nonneg
  refine ⟨(2 : ℝ) ^ N * C * K, prefactor_nonneg, ?_⟩
  intro b hb degree D D_nonneg derivative_bound j i hi u unit_u
  by_cases safe : u ∈ lowJetSafe
  · let average (v : Freq8) := derivComponent b j (splitFreq v).1 (splitFreq v).2
    have smooth_average : ContDiffOn ℝ ∞ average lowJetSafe := low_derivative_average_contDiffOn b hb j
    change ‖iteratedFDeriv ℝ i (fun v => weight v * average v) u‖ ≤ _
    have bound := product_jet_bound lowJetSafe_open (weight_smooth.mono safe_punctured) smooth_average
      safe hi C_nonneg (mul_nonneg K_nonneg D_nonneg)
      (fun k hk => weight_bound k hk u unit_u)
      (fun k hk => average_bound b hb degree D D_nonneg derivative_bound j k hk u unit_u safe)
    exact bound.trans_eq (mul_assoc ..).symm
  · let W : Set Freq8 := {v | ‖(splitFreq v).2‖ < 4 * ‖(splitFreq v).1‖}
    have open_W : IsOpen W := isOpen_lt (continuous_snd.comp splitFreq.continuous).norm
      (continuous_const.mul (continuous_fst.comp splitFreq.continuous).norm)
    have second_le : ‖(splitFreq u).2‖ ≤ 2 * ‖(splitFreq u).1‖ := le_of_not_gt safe
    have first_pos : 0 < ‖(splitFreq u).1‖ := by
      by_contra! nonpositive
      have first_zero : (splitFreq u).1 = 0 := norm_eq_zero.mp (le_antisymm nonpositive (norm_nonneg _))
      rw [first_zero, norm_zero, mul_zero] at second_le
      have second_zero : (splitFreq u).2 = 0 := norm_eq_zero.mp (le_antisymm second_le (norm_nonneg _))
      have zero_u : u = 0 := splitFreq.injective ((Prod.ext first_zero second_zero).trans splitFreq.map_zero.symm)
      simp [zero_u] at unit_u
    have u_in_W : u ∈ W := show ‖(splitFreq u).2‖ < 4 * ‖(splitFreq u).1‖ by linarith only [second_le, first_pos]
    have zeroOn : EqOn (fun v => lowSymbol b j (splitFreq v).1 (splitFreq v).2) (fun _ : Freq8 => (0 : ℝ)) W := by
      intro v hv
      change ‖(splitFreq v).2‖ < 4 * ‖(splitFreq v).1‖ at hv
      simp [lowSymbol, lowWeight_eq_zero hv.le]
    have same := iteratedFDerivWithin_congr (𝕜 := ℝ) zeroOn u_in_W i
    rw [iteratedFDerivWithin_of_isOpen i open_W u_in_W, iteratedFDerivWithin_of_isOpen i open_W u_in_W] at same
    rw [same, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg prefactor_nonneg D_nonneg

/-- Each fixed angular factor multiplies the original symbol with a
uniform product estimate on the unit sphere. -/
theorem angular_component_sphere_jet (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b : E → ℝ), ContDiffOn ℝ ∞ b {x | x ≠ 0} → ∀ (D : ℝ), 0 ≤ D →
      (∀ i : ℕ, i ≤ N → ∀ x ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ i b x‖ ≤ D) →
      ∀ (j : Index) (i : ℕ), i ≤ N → ∀ x ∈ sphere (0 : E) 1,
      ‖iteratedFDeriv ℝ i (angularComponent b j) x‖ ≤ K * D := by
  classical
  let U : Set E := {x | x ≠ 0}
  have open_U : IsOpen U := isClosed_singleton.isOpen_compl
  let factor (j : Index) (x : E) := x j / ‖x‖ ^ 2
  have smooth_factor (j : Index) : ContDiffOn ℝ ∞ (factor j) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn.div (contDiff_norm_sq ℝ).contDiffOn
      (fun _ hx => pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  choose C C_nonneg bound using fun j => compact_sphere_jet N (factor j) (smooth_factor j)
  let A := ∑ j, C j
  have A_nonneg : 0 ≤ A := sum_nonneg (fun j _ => C_nonneg j)
  refine ⟨(2 : ℝ) ^ N * A, mul_nonneg (by positivity) A_nonneg, ?_⟩
  intro b hb D D_nonneg original_bound j i hi x hx
  have x_in_U : x ∈ U := ne_of_mem_sphere hx (by norm_num)
  have pointwise : angularComponent b j = fun x => factor j x * b x := by
    funext x
    change b x * x j / ‖x‖ ^ 2 = x j / ‖x‖ ^ 2 * b x
    rw [mul_div_assoc, mul_comm (b x)]
  rw [pointwise]
  exact product_jet_bound open_U (smooth_factor j) hb x_in_U hi A_nonneg D_nonneg
    (fun k hk => (bound j k hk x hx).trans (single_le_sum (fun l _ => C_nonneg l) (mem_univ j)))
    (fun k hk => original_bound k hk x hx)

/-- A common sphere derivative bound for the two fixed high symbols. -/
theorem high_symbols_sphere_jet (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (j : Index) (i : ℕ), i ≤ N → ∀ x ∈ sphere (0 : Freq8) 1,
      ‖iteratedFDeriv ℝ i (fun u => productSymbol j (splitFreq u).1 (splitFreq u).2) x‖ ≤ K ∧
      ‖iteratedFDeriv ℝ i (fun u => inputSymbol j (splitFreq u).1 (splitFreq u).2) x‖ ≤ K := by
  classical
  have preserves_nonzero : MapsTo splitFreq {u | u ≠ 0} {p | p ≠ 0} :=
    fun _ hu zero_image => hu (splitFreq.injective (zero_image.trans splitFreq.map_zero.symm))
  choose C C_nonneg product_bound using fun j => compact_sphere_jet N _
    ((productSymbol_contDiffOn j).comp splitFreq.contDiff.contDiffOn preserves_nonzero)
  choose D D_nonneg input_bound using fun j => compact_sphere_jet N _
    ((inputSymbol_contDiffOn j).comp splitFreq.contDiff.contDiffOn preserves_nonzero)
  refine ⟨∑ j, (C j + D j), sum_nonneg (fun j _ => add_nonneg (C_nonneg j) (D_nonneg j)), ?_⟩
  intro j i hi x hx
  have common : C j + D j ≤ ∑ l, (C l + D l) :=
    single_le_sum (fun l _ => add_nonneg (C_nonneg l) (D_nonneg l)) (mem_univ j)
  exact ⟨(product_bound j i hi x hx).trans ((le_add_of_nonneg_right (D_nonneg j)).trans common),
    (input_bound j i hi x hx).trans ((le_add_of_nonneg_left (C_nonneg j)).trans common)⟩

end AnalysisFormalization.A02.FrequencySplit
