module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.UniformClassicalLeftGap

@[expose] public section

/-! # High-frequency diagonal remainder under a fixed spatial window

Take frequency derivatives first, then spatial derivatives. In the
four-dimensional Euclidean chart the norm used below bounds every coordinate
entry by evaluation on unit basis vectors. Conversely, expanding the `m+n`
unit arguments in that basis gives at most `4^(m+n)` entries, each multiplied
by coordinates of absolute value at most one. This also covers empty blocks.
-/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A03

open Function Metric Set AnalysisFormalization.A02.FrequencySplit
open scoped ContDiff NNReal Topology

/-- One mixed derivative in the order-zero estimate on the open tail. -/
def HighFrequencyTailMixedBound (H : ℝ) (r : E → E → ℂ) (m n : ℕ) (M : ℝ≥0) : Prop :=
  ∀ x ξ : E, H < ‖ξ‖ →
    ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (r y) ξ) x‖ ≤
      (M : ℝ) / (1 + ‖ξ‖) ^ n

/-- The qualitative tail estimate has a separate constant at each pair of orders. -/
def HighFrequencyTailEstimates (H : ℝ) (r : E → E → ℂ) : Prop :=
  ∀ m n : ℕ, ∃ C : ℝ≥0, HighFrequencyTailMixedBound H r m n C

/-- A common numerical budget over the triangle of total order at most `N`. -/
def FiniteHighFrequencyTailBudget (H : ℝ) (r : E → E → ℂ) (N : ℕ) (M : ℝ≥0) : Prop :=
  ∀ m n : ℕ, m + n ≤ N → HighFrequencyTailMixedBound H r m n M

variable {z : E}

def WindowedHighFrequencyTailAux.windowSquare (ψ : ContDiffBump z) : SchwartzMap E ℝ :=
  (ψ.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)).toSchwartzMap
    (ψ.contDiff.pow 2)

open WindowedHighFrequencyTailAux

def WindowedHighFrequencyTailAux.windowSquareJet (ψ : ContDiffBump z) (i : ℕ) : ℝ≥0 :=
  ⟨SchwartzMap.seminorm ℝ 0 i (windowSquare ψ), apply_nonneg _ _⟩

/-- Explicit window factor: two to the spatial order times the maximum of
the sup seminorms of the square of the window through that order. -/
def windowTailFactor (ψ : ContDiffBump z) (k : ℕ) : ℝ≥0 :=
  2 ^ k * (Finset.range (k + 1)).sup (windowSquareJet ψ)

/-- The diagonal of the cut amplitude has exactly the windowed original
remainder at every frequency, including zero. -/
theorem window_diagonal_tail_eq (ψ : ContDiffBump z) (Rb : ℝ)
    (hCover : closedBall (0 : E) Rb ⊆ ball z ψ.rIn)
    (amp : E → E → E → ℂ) (a : E → E → ℝ)
    (ha : ∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0) :
    (fun x ξ => (ψ x : ℂ) * (ψ x : ℂ) * amp x x ξ - (a x ξ : ℂ)) =
      fun x ξ => (ψ x : ℂ) ^ 2 * (amp x x ξ - (a x ξ : ℂ)) := by
  funext x ξ
  by_cases hx : x ∈ closedBall (0 : E) Rb
  · simp [ψ.one_of_mem_closedBall (ball_subset_closedBall (hCover hx))]
  · simp [ha x ξ hx, pow_two]

private theorem frequencyJet_contDiffAt {r : E → E → ℂ} {p : E × E}
    (hr : ContDiffAt ℝ ∞ (uncurry r) p) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun q : E × E => iteratedFDeriv ℝ n (r q.1) q.2) p := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E ℂ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      p hr
  | succ n ih =>
    let J (s : E × E) (η : E) := iteratedFDeriv ℝ n (r s.1) η
    have hJ : ContDiffAt ℝ ∞ (uncurry J) (p, p.2) :=
      ih.comp (p, p.2) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    have hd : ContDiffAt ℝ ∞ (fun s : E × E => fderiv ℝ (J s) s.2) p :=
      hJ.fderiv contDiffAt_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) ℂ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      p hd

private theorem diagonalTail_contDiffAt (H : ℝ) (hH : 1 ≤ H)
    (amp : E → E → E → ℂ)
    (hAmp : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (a : E → E → ℝ)
    (ha : ContDiffOn ℝ ∞ (fun p : E × E => (a p.1 p.2 : ℂ)) radianPuncturedSymbolDomain)
    (x ξ : E) (hξ : H < ‖ξ‖) :
    ContDiffAt ℝ ∞ (uncurry (fun y η => amp y y η - (a y η : ℂ))) (x, ξ) := by
  have hne : ξ ≠ 0 := norm_pos_iff.mp (lt_trans (zero_lt_one.trans_le hH) hξ)
  have hOpen : IsOpen radianPuncturedSymbolDomain := isOpen_univ.prod isClosed_singleton.isOpen_compl
  exact (hAmp.comp (contDiff_fst.prodMk (contDiff_fst.prodMk contDiff_snd))).contDiffAt.sub
    (ha.contDiffAt (hOpen.mem_nhds ⟨mem_univ _, hne⟩))

/-- Leibniz transfer at one pair of orders. Only joint smoothness at points
strictly above the threshold and input bounds of spatial order at most `m`
at the same frequency order `n` are used. -/
theorem window_tail_mixed_bound (ψ : ContDiffBump z) {H : ℝ} {r : E → E → ℂ}
    (hr : ∀ x ξ, H < ‖ξ‖ → ContDiffAt ℝ ∞ (uncurry r) (x, ξ))
    (k m n : ℕ) (hm : m ≤ k) (M : ℝ≥0)
    (hM : ∀ j ≤ m, HighFrequencyTailMixedBound H r j n M) :
    HighFrequencyTailMixedBound H (fun x ξ => (ψ x : ℂ) ^ 2 * r x ξ) m n
      (windowTailFactor ψ k * M) := by
  intro x ξ hξ
  let q := windowSquare ψ
  let J (y : E) := iteratedFDeriv ℝ n (r y) ξ
  have hJ : ContDiff ℝ ∞ J := contDiff_iff_contDiffAt.mpr fun y =>
    (frequencyJet_contDiffAt (hr y ξ hξ) n).comp y (contDiffAt_id.prodMk contDiffAt_const)
  have pull : (fun y => iteratedFDeriv ℝ n (fun η => (ψ y : ℂ) ^ 2 * r y η) ξ) =
      fun y => q y • J y := by
    funext y
    have hs : ContDiffAt ℝ n (r y) ξ :=
      ((hr y ξ hξ).comp ξ (contDiffAt_const.prodMk contDiffAt_id)).of_le (by exact_mod_cast le_top)
    rw [← Complex.ofReal_pow]
    exact iteratedFDeriv_const_smul_apply' (a := (ψ y) ^ 2) hs
  rw [pull]
  let B := (Finset.range (k + 1)).sup (windowSquareJet ψ)
  have hB (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i (q : E → ℝ) x‖ ≤ (B : ℝ) := by
    apply (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ q i x).trans
    exact_mod_cast (Finset.le_sup (f := windowSquareJet ψ) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  let w := (1 + ‖ξ‖) ^ n
  have hw : 0 < w := by dsimp [w]; positivity
  have hsum : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = (2 : ℝ) ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  calc
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (q : E → ℝ) x‖ *
          ‖iteratedFDeriv ℝ (m - i) J x‖ :=
      norm_iteratedFDeriv_smul_le (q.smooth ⊤) hJ x (by exact_mod_cast le_top)
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * B * (M / w : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (hB i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hm)) (by positivity))
        (hM (m-i) (Nat.sub_le _ _) x ξ hξ) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ m * B * (M / w : ℝ) := by rw [← hsum, Finset.sum_mul, Finset.sum_mul]
    _ ≤ (2 : ℝ) ^ k * B * (M / w : ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm) B.coe_nonneg)
      (div_nonneg M.coe_nonneg hw.le)
    _ = _ := by
      change (2 : ℝ) ^ k * (B : ℝ) * ((M : ℝ) / w) = ↑(2 ^ k * B * M : ℝ≥0) / w
      push_cast
      ring

private theorem HighFrequencyTailMixedBound.weighted {H : ℝ} {r : E → E → ℂ} {m n : ℕ} {M : ℝ≥0}
    (h : HighFrequencyTailMixedBound H r m n M) (x ξ : E) (hξ : H < ‖ξ‖) :
    (1 + ‖ξ‖) ^ n * ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (r y) ξ) x‖ ≤ M := by
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (h x ξ hξ)

/-- All qualitative tail orders after cutting; the original frequency
threshold is used. Only the principal symbol on the punctured domain enters. -/
theorem window_tail_of_estimates (ψ : ContDiffBump z) (Rb H : ℝ) (hH : 1 ≤ H)
    (hCover : closedBall (0 : E) Rb ⊆ ball z ψ.rIn)
    (amp : E → E → E → ℂ)
    (hAmp : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (a : E → E → ℝ)
    (ha : ContDiffOn ℝ ∞ (fun p : E × E => (a p.1 p.2 : ℂ)) radianPuncturedSymbolDomain)
    (hsupp : ∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0)
    (tail : HighFrequencyTailEstimates H (fun x ξ => amp x x ξ - (a x ξ : ℂ))) :
    RadianOrderZeroSymbolTail H (fun x ξ => (ψ x : ℂ) * (ψ x : ℂ) * amp x x ξ - (a x ξ : ℂ)) := by
  rw [window_diagonal_tail_eq ψ Rb hCover amp a hsupp]
  intro n m
  choose C hC using fun j => tail j n
  let M := (Finset.range (m + 1)).sup C
  refine ⟨((windowTailFactor ψ m * M : ℝ≥0) : ℝ), NNReal.coe_nonneg _, ?_⟩
  apply HighFrequencyTailMixedBound.weighted (M := windowTailFactor ψ m * M)
  apply window_tail_mixed_bound ψ (diagonalTail_contDiffAt H hH amp hAmp a ha) m m n le_rfl M
  intro j hj x ξ hξ
  apply (hC j x ξ hξ).trans
  exact div_le_div_of_nonneg_right (by exact_mod_cast
    (Finset.le_sup (f := C) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))) (by positivity)

/-- The finite tail rectangle uses spatial orders through eight.
The input budget is taken through total order `N ≥ 16`. -/
theorem window_tail_finite_budget (ψ : ContDiffBump z) (Rb H : ℝ) (hH : 1 ≤ H)
    (hCover : closedBall (0 : E) Rb ⊆ ball z ψ.rIn)
    (amp : E → E → E → ℂ)
    (hAmp : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (a : E → E → ℝ)
    (ha : ContDiffOn ℝ ∞ (fun p : E × E => (a p.1 p.2 : ℂ)) radianPuncturedSymbolDomain)
    (hsupp : ∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0)
    (N : ℕ) (hN : 16 ≤ N) (M : ℝ≥0)
    (budget : FiniteHighFrequencyTailBudget H (fun x ξ => amp x x ξ - (a x ξ : ℂ)) N M) :
    RadianFiniteSymbolBudgetOn {ξ | H < ‖ξ‖}
      (fun x ξ => (ψ x : ℂ) * (ψ x : ℂ) * amp x x ξ - (a x ξ : ℂ))
      (windowTailFactor ψ 8 * M : ℝ≥0) := by
  rw [window_diagonal_tail_eq ψ Rb hCover amp a hsupp]
  intro n hn m hm
  exact (window_tail_mixed_bound ψ (diagonalTail_contDiffAt H hH amp hAmp a ha)
    8 m n hm M (fun j hj => budget j n (by omega))).weighted

/-- On the open test region the localized and original principal symbols
have identical mixed jets in both blocks, including the pure frequency jets. -/
theorem outer_principal_mixed_jet_eq (θ : E → ℝ) {U : Set E} (hU : IsOpen U)
    (hθ : ∀ x ∈ U, θ x = 1) (aOriginal : E → E → ℝ) {c : E} (hc : c ∈ U) (m n : ℕ) (ξ : E) :
    iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (fun η => θ y ^ 2 * aOriginal y η) ξ) c =
      iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (aOriginal y) ξ) c := by
  have heq : (fun y => iteratedFDeriv ℝ n (fun η => θ y ^ 2 * aOriginal y η) ξ) =ᶠ[𝓝 c]
      fun y => iteratedFDeriv ℝ n (aOriginal y) ξ := by
    filter_upwards [hU.mem_nhds hc] with y hy
    simp only [hθ y hy, one_pow, one_mul]
  exact (heq.iteratedFDeriv ℝ m).self_of_nhds

/-- At each test center the real cutoff is one. Freezing its square
times the principal symbol gives exactly the original infrared multiplier. -/
theorem outer_frozen_symbol_eq (θ : E → ℝ) (U : Set E) (hθ : ∀ x ∈ U, θ x = 1)
    (aOriginal : E → E → ℝ) (cut : SchwartzMap E ℂ) {c : E} (hc : c ∈ U) :
    fixedInfraredSymbol cut 0 (fun ξ => θ c ^ 2 * aOriginal c ξ) =
      fixedInfraredSymbol cut 0 (aOriginal c) := by
  simp [hθ c hc]

end AnalysisFormalization.A03
