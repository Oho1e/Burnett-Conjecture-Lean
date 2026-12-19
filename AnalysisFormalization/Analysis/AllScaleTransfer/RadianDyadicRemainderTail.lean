module

public import AnalysisFormalization.Analysis.AllScaleTransfer.RadianBoxGapOnSource

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A05

open Metric MeasureTheory
open AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A05.BoxFourier
open AnalysisFormalization.Analysis.CapFourier (radianTrilinearForm radialAnnularCutoff_nonzero)
open scoped ContDiff ENNReal

private theorem active_pair_ratio_of_gap {s : ℕ} (hs : 4 ≤ s) (j : ℤ) (p : Joint)
    (hlo : integerRadialWindow (j - (s : ℤ)) p.1 ≠ 0) (hhi : integerRadialWindow j p.2 ≠ 0) :
    ‖p.1‖ ≤ (1 / 4 : ℝ) * ‖p.2‖ := by
  have first := (radialAnnularCutoff_nonzero (by positivity : 0 < (2 : ℝ)^(j - (s : ℤ))) hlo).2
  have second := (radialAnnularCutoff_nonzero (by positivity : 0 < (2 : ℝ)^j) hhi).1
  have scale_le : (2 : ℝ)^(j - (s : ℤ)) ≤ (2 : ℝ)^j / 16 := by
    calc
      _ ≤ (2 : ℝ)^(j - 4) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = _ := by rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  linarith only [first, second, scale_le]

/-- The integer annuli at a gap of at least four force the low-frequency
ratio on every pair where their product is nonzero. -/
theorem radianTrilinearForm_radial_box_eq_dyadic_gap {s : ℕ} (hs : 4 ≤ s)
    (m : Joint → ℂ) (G : BoxSpace → ℂ) (f g h : SchwartzMap E ℂ)
    (hMatch : ∀ (j : ℤ) (p : Joint), radianWeight (fun _ => 1) f g h p ≠ 0 →
      integerRadialWindow (j - (s : ℤ)) p.1 ≠ 0 → integerRadialWindow j p.2 ≠ 0 →
      G (joinedInputs (((2 : ℝ)^(-(j - (s : ℤ)))) • p.1) (((2 : ℝ)^(-j)) • p.2)) = m p) :
    radianTrilinearForm (fun p => ∑' j : ℤ,
        radianBoxBlock endpointHighProfile endpointHighProfile endpointThickProfile
          ((2 : ℝ)^(-j) * ((2 : ℝ)^s * tau)) ((2 : ℝ)^(-j) * tau) ((2 : ℝ)^(-j) * tau) G p) f g h =
      radianTrilinearForm (radianLowGapSymbol m s) f g h := by
  let M (p : Joint) := if ‖p.1‖ ≤ (1 / 4 : ℝ) * ‖p.2‖ then m p else 0
  have support (p : Joint) (hp : M p ≠ 0) :
      ‖p.1‖ ≤ ((2 : ℝ)^(-(0 : ℤ)) / 4) * ‖p.2‖ := by
    simp only [neg_zero, zpow_zero]
    by_contra outside
    exact hp (ite_eq_right outside)
  have matchM (j : ℤ) (p : Joint) (hw : radianWeight (fun _ => 1) f g h p ≠ 0)
      (hl : integerRadialWindow (j - (s : ℤ)) p.1 ≠ 0) (hh : integerRadialWindow j p.2 ≠ 0) :
      G (joinedInputs (((2 : ℝ)^(-(j - (s : ℤ)))) • p.1) (((2 : ℝ)^(-j)) • p.2)) = M p := by
    have eq : M p = m p := ite_eq_left (active_pair_ratio_of_gap hs j p hl hh)
    exact (hMatch j p hw hl hh).trans eq.symm
  have symbol_eq : radianLowGapSymbol M s = radianLowGapSymbol m s := by
    funext p
    by_cases inside : ‖p.1‖ ≤ (1 / 4 : ℝ) * ‖p.2‖
    · simp only [radianLowGapSymbol, M, ite_eq_left inside]
    · have vanishes (j : ℤ) :
          integerRadialWindow (j - (s : ℤ)) p.1 * integerRadialWindow j p.2 = 0 := by
        by_contra active
        obtain ⟨hl, hh⟩ := mul_ne_zero_iff.mp active
        exact inside (active_pair_ratio_of_gap hs j p hl hh)
      simp only [radianLowGapSymbol, vanishes, tsum_zero, Complex.ofReal_zero, zero_mul]
  exact (radianTrilinearForm_radial_box_eq_lowGap 0 s M G f g h support matchM).trans
    (congrArg (fun m' => radianTrilinearForm m' f g h) symbol_eq)

/-- The original low-gap forms inherit the pointwise gap estimate and the
absolute sum over all gaps above the cutoff. -/
theorem exists_radianTrilinearForm_dyadic_remainder_tail_bound (P : ℝ) (hP : 4 < P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (cutoff : ℕ), 4 ≤ cutoff →
      ∀ (m : Joint → ℂ) (G : ℕ → BoxSpace → ℂ) (A : ℝ), 0 ≤ A →
      (∀ s, ContDiffOn ℝ 99 (G s) (ball (0 : BoxSpace) P)) →
      (∀ s n, n ≤ 40 → ∀ z ∈ ball (0 : BoxSpace) P,
        ‖iteratedFDeriv ℝ n (G s) z‖ ≤ A * radialGapDecay s) →
      ∀ (f g h : SchwartzMap E ℂ),
      (∀ (s : ℕ), cutoff ≤ s → ∀ (j : ℤ) (p : Joint), radianWeight (fun _ => 1) f g h p ≠ 0 →
        integerRadialWindow (j - (s : ℤ)) p.1 ≠ 0 → integerRadialWindow j p.2 ≠ 0 →
        G s (joinedInputs (((2 : ℝ)^(-(j - (s : ℤ)))) • p.1) (((2 : ℝ)^(-j)) • p.2)) = m p) →
      let T (s : {s : ℕ // cutoff ≤ s}) := radianTrilinearForm (radianLowGapSymbol m s.val) f g h
      let M := (triLpMass f g h 3 3 3).toReal
      (∀ s, ‖T s‖ ≤ C * A * radialGapDecay s.val * M) ∧
      Summable (fun s => ‖T s‖) ∧ ‖∑' s, T s‖ ≤ C * A * (radialGapDecay cutoff * 2) * M := by
  obtain ⟨C, C_nonneg, bounds⟩ :=
    exists_radianRadialBoxGap_bound P hP endpointHighProfile endpointHighProfile endpointThickProfile
      endpointHighProfile_properties.2.1 endpointHighProfile_properties.2.1
      endpointHighProfile_properties.2.2 endpointHighProfile_properties.2.2
  refine ⟨C, C_nonneg, ?_⟩
  intro cutoff cutoff_large m G A A_nonneg smooth jets f g h matchG T M
  have tau_pos : 0 < tau := mul_pos (by norm_num) Real.pi_pos
  obtain ⟨term, tail⟩ := bounds G A A_nonneg smooth jets (fun s => (2 : ℝ)^s * tau) (fun _ => tau)
    (fun s => mul_pos (by positivity) tau_pos) (fun _ => tau_pos)
    (fun _ j => (2 : ℝ)^(-j) * tau) (fun _ j => mul_pos (by positivity) tau_pos) f g h
  let box (s : ℕ) := radianTrilinearForm (fun p => ∑' j : ℤ,
    radianBoxBlock endpointHighProfile endpointHighProfile endpointThickProfile
      ((2 : ℝ)^(-j) * ((2 : ℝ)^s * tau)) ((2 : ℝ)^(-j) * tau) ((2 : ℝ)^(-j) * tau) (G s) p) f g h
  have agree : (fun s : {s : ℕ // cutoff ≤ s} => box s.val) = T := by
    funext s
    exact radianTrilinearForm_radial_box_eq_dyadic_gap (cutoff_large.trans s.property)
      m (G s.val) f g h (matchG s.val s.property)
  rw [← agree]
  exact ⟨fun s => term s.val, tail cutoff⟩

end AnalysisFormalization.A05
