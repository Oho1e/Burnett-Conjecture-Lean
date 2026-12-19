module

public import AnalysisFormalization.Analysis.AllScaleTransfer.SignedRadianGapSeries

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4200000

noncomputable section

namespace AnalysisFormalization.A05

open MeasureTheory
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.Analysis.CapFourier (radianTrilinearForm radianTrilinearWeight
  radialAnnularCutoff_nonzero)

theorem exists_radianSignedGapSymbol_upper (R : ℝ) (hR : 0 < R) :
    ∃ H : ℕ, ∀ (m : Joint → ℂ), (∀ p, m p ≠ 0 → ‖p.1‖ ≤ R * ‖p.2‖) →
      ∀ k : ℤ, (H : ℤ) < k → radianSignedGapSymbol m k = 0 := by
  obtain ⟨H, growth⟩ := pow_unbounded_of_one_lt (4 * R) (show (1 : ℝ) < 2 by norm_num)
  have threshold : 4 * R < (2 : ℝ)^(H : ℤ) := by
    rw [zpow_natCast]
    exact growth
  refine ⟨H, fun m support k hk => ?_⟩
  funext p
  by_cases zero : m p = 0
  · simp [radianSignedGapSymbol, zero]
  have disjoint (j : ℤ) : integerRadialWindow (j + k) p.1 * integerRadialWindow j p.2 = 0 := by
    by_contra both
    have p_in := (radialAnnularCutoff_nonzero (by positivity : 0 < (2 : ℝ)^(j + k))
      (left_ne_zero_of_mul both)).1
    have q_in := (radialAnnularCutoff_nonzero (by positivity : 0 < (2 : ℝ)^j)
      (right_ne_zero_of_mul both)).2
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at p_in
    have grows : (2 : ℝ)^j * (4 * R) < (2 : ℝ)^j * (2 : ℝ)^k :=
      mul_lt_mul_of_pos_left
        (threshold.trans (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hk)) (by positivity)
    nlinarith only [p_in, support p zero, mul_lt_mul_of_pos_left q_in hR, grows]
  simp only [radianSignedGapSymbol, disjoint, tsum_zero, Complex.ofReal_zero, zero_mul, Pi.zero_apply]

/-- Split the signed scales into a summable negative tail and a finite interval. -/
theorem exists_radianTrilinearForm_remainder_gap_split (R : ℝ) (hR : 0 < R) :
    ∃ H : ℕ, ∀ (cutoff : ℕ) (m : Joint → ℂ), AEStronglyMeasurable m volume →
      ∀ (B : ℝ), 0 ≤ B → (∀ p, ‖m p‖ ≤ B) →
      (∀ p, m p ≠ 0 → ‖p.1‖ ≤ R * ‖p.2‖) → ∀ (f g h : SchwartzMap E ℂ),
      let T (s : {s : ℕ // cutoff ≤ s}) :=
        radianTrilinearForm (radianLowGapSymbol m s.val) f g h
      Summable T ∧ radianTrilinearForm m f g h =
        (∑' s, T s) + ∑ k ∈ Finset.Icc (-(cutoff : ℤ) + 1) (H : ℤ),
          radianTrilinearForm (radianSignedGapSymbol m k) f g h := by
  obtain ⟨H, vanish_above⟩ := exists_radianSignedGapSymbol_upper R hR
  refine ⟨H, ?_⟩
  intro cutoff m hm B hB hNorm hSupport f g h T
  let S := {s : ℕ // cutoff ≤ s}
  let I := Finset.Icc (-(cutoff : ℤ) + 1) (H : ℤ)
  let F (k : ℤ) := radianTrilinearForm (radianSignedGapSymbol m k) f g h
  let e : S ⊕ (↑I : Type) → ℤ := Sum.elim (fun s : S => -(s.val : ℤ)) Subtype.val
  have injective : Function.Injective e := by
    intro a b eq
    rcases a with s | k <;> rcases b with t | l
    · change -(s.val : ℤ) = -(t.val : ℤ) at eq
      exact congrArg Sum.inl (Subtype.ext (by omega))
    · change -(s.val : ℤ) = l.val at eq
      have hs := s.property
      have hl := (Finset.mem_Icc.mp l.property).1
      omega
    · change k.val = -(t.val : ℤ) at eq
      have hk := (Finset.mem_Icc.mp k.property).1
      have ht := t.property
      omega
    · change k.val = l.val at eq
      exact congrArg Sum.inr (Subtype.ext eq)
  have absent (k : ℤ) (outside : k ∉ Set.range e) : F k = 0 := by
    have above_tail : -(cutoff : ℤ) < k := by
      by_contra! below
      have nonnegative : 0 ≤ -k := by omega
      let s := (-k).toNat
      have cast_s : (s : ℤ) = -k := Int.toNat_of_nonneg nonnegative
      have large : cutoff ≤ s := by omega
      exact outside ⟨Sum.inl ⟨s, large⟩, by change -(s : ℤ) = k; omega⟩
    have above_interval : (H : ℤ) < k := by
      by_contra! below
      exact outside ⟨Sum.inr ⟨k, Finset.mem_Icc.mpr ⟨by omega, below⟩⟩, rfl⟩
    unfold F
    rw [vanish_above m hSupport k above_interval]
    simp [radianTrilinearForm, radianTrilinearWeight]
  have full : HasSum F (radianTrilinearForm m f g h) :=
    radianTrilinearForm_hasSum_signed_gaps m hm B hB hNorm f g h
  have reindexed : HasSum (F ∘ e) (radianTrilinearForm m f g h) :=
    (injective.hasSum_iff absent).mpr full
  have tail : Summable ((F ∘ e) ∘ Sum.inl) := reindexed.summable.comp_injective Sum.inl_injective
  have transition : Summable ((F ∘ e) ∘ Sum.inr) := Summable.of_finite
  have tail_eq (s : S) : (F ∘ e) (Sum.inl s) = T s := by
    change radianTrilinearForm (radianSignedGapSymbol m (-(s.val : ℤ))) f g h = _
    rw [radianSignedGapSymbol_neg_nat]
  have transition_eq : (∑' k : (↑I : Type), (F ∘ e) (Sum.inr k)) = ∑ k ∈ I, F k := by
    rw [tsum_fintype]
    change (∑ k ∈ I.attach, F k) = _
    rw [Finset.sum_attach I F]
  have pointwise : ((F ∘ e) ∘ Sum.inl) = T := funext tail_eq
  refine ⟨pointwise ▸ tail, ?_⟩
  rw [← reindexed.tsum_eq, tail.tsum_sum transition, transition_eq]
  exact congrArg (fun z => z + ∑ k ∈ I, F k) (tsum_congr tail_eq)

end AnalysisFormalization.A05
