module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.JointWindowPairing
public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.JointSchwartzSlots

@[expose] public section

/-! # Finite window expansion of the actual trilinear block -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open MeasureTheory Finset
open scoped ContDiff FourierTransform

def highOffset (i : ℕ) : ℝ := 2 ^ i / 4

def windowBlock (A : Joint → ℂ) (s : ℝ) (f g h a b c : SchwartzMap E ℂ) (u v w : ℝ) : ℂ :=
  testedBlock A s (windowTest a f (u*s)) (windowTest b g (v*s)) (windowTest c h (w*s))

private def densityAt (A : Joint → ℂ) (s : ℝ) (f g h a b c : SchwartzMap E ℂ)
    (u v w : ℝ) (p : Joint) : ℂ :=
  triDensity A s (windowTest a f (u*s)) (windowTest b g (v*s)) (windowTest c h (w*s)) p

private theorem expand_three (I : Finset ℕ) (u v w : ℕ → ℂ) (x y z D : ℂ) :
    D * ((∑ i ∈ I, u i) * (∑ j ∈ I, v j) * z + x * (∑ i ∈ I, v i) * (∑ j ∈ I, w j) +
       (∑ i ∈ I, u i) * y * (∑ j ∈ I, w j)) =
    ∑ i ∈ I, ∑ j ∈ I, (D * (u i * v j * z) + D * (x * v i * w j) + D * (u i * y * w j)) := by
  have scalar (P Q : ℕ → ℂ) (c : ℂ) :
      (∑ i ∈ I, P i) * (∑ j ∈ I, Q j) * c = ∑ i ∈ I, ∑ j ∈ I, P i * Q j * c := by
    rw [sum_mul_sum]
    simp only [sum_mul]
  calc
    _ = ((∑ i ∈ I, u i) * (∑ j ∈ I, v j) * (D*z)) +
        ((∑ i ∈ I, v i) * (∑ j ∈ I, w j) * (D*x)) +
        ((∑ i ∈ I, u i) * (∑ j ∈ I, w j) * (D*y)) := by ring
    _ = _ := by
      simp only [scalar, sum_add_distrib]
      apply congrArg₂ (·+·)
      · apply congrArg₂ (·+·) <;>
          apply sum_congr rfl <;> intro i _ <;> apply sum_congr rfl <;> intro j _ <;> ring
      · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        ring

/-- One pair of windows gives the expansion at every scale and for each joint symbol. -/
theorem testedBlock_slot_expansion :
    ∃ a d : SchwartzMap E ℂ, HasCompactSupport (a : E → ℂ) ∧
      (∀ z, a z ≠ 0 → 1/2 < ‖z‖ ∧ ‖z‖ < 2) ∧
      ∀ (m : Joint → ℝ), ContDiffOn ℝ ∞ m {p | p ≠ 0} → ∀ (s : ℝ) (f g h : SchwartzMap E ℂ),
      testedBlock (symbolBlock m) s f g h = ∑ i ∈ range 7, ∑ j ∈ range 7,
        (windowBlock (symbolBlock m) s f g h a a d (highOffset i) (highOffset j) (1/4) +
         windowBlock (symbolBlock m) s f g h d a a 32 (highOffset i) (highOffset j) +
         windowBlock (symbolBlock m) s f g h a d a (highOffset i) 32 (highOffset j)) := by
  obtain ⟨a, d, compact, band, _, _, slots⟩ := symbolBlock_schwartz_slots
  refine ⟨a, d, compact, band, ?_⟩
  intro m hm s f g h
  obtain ⟨compact_symbol, smooth_symbol⟩ := symbolBlock_regular m hm
  let A := symbolBlock m
  let density := densityAt A s f g h
  have integrable_density (u v w : SchwartzMap E ℂ) (r t l : ℝ) : Integrable (density u v w r t l) :=
    integrable_triDensity A compact_symbol smooth_symbol s _ _ _
  let term (i j : ℕ) (p : Joint) := density a a d (highOffset i) (highOffset j) (1/4) p +
      density d a a 32 (highOffset i) (highOffset j) p + density a d a (highOffset i) 32 (highOffset j) p
  have integrable_term (i j : ℕ) : Integrable (term i j) :=
    ((integrable_density ..).add (integrable_density ..)).add (integrable_density ..)
  have pointwise (p : Joint) : triDensity A s f g h p = ∑ i ∈ range 7, ∑ j ∈ range 7, term i j p := by
    let u (i : ℕ) (z : E) := a ((highOffset i * s) • z)
    let W (z : E) := d (((1/4 : ℝ) * s) • z)
    let L (z : E) := d ((32*s) • z)
    let Z := -(p.1+p.2)
    have partition := slots m s p.1 p.2
    dsimp only at partition
    have offset (k : ℕ) : (2 : ℝ) ^ k * (s/4) = highOffset k * s := by
      unfold highOffset
      ring
    simp only [offset] at partition
    simp only [show s/4 = (1/4 : ℝ)*s by ring] at partition
    let D := triDensity A s f g h p
    let weight := (∑ i ∈ range 7, u i p.1) * (∑ j ∈ range 7, u j p.2) * W Z +
      L p.1 * (∑ i ∈ range 7, u i p.2) * (∑ j ∈ range 7, u j Z) +
      (∑ i ∈ range 7, u i p.1) * L p.2 * (∑ j ∈ range 7, u j Z)
    have split : A (s • p) = A (s • p) * weight := partition
    have expand : D = D * weight := by
      unfold D triDensity
      conv_lhs => rw [split]
      ring
    exact expand.trans (by
      simpa only [term, density, densityAt, windowed_density] using
        expand_three (range 7) (fun i => u i p.1) (fun j => u j p.2) (fun j => u j Z)
          (L p.1) (L p.2) (W Z) D)
  rw [testedBlock_density (symbolBlock m) compact_symbol smooth_symbol]
  change (∫ p, triDensity A s f g h p) = _
  simp_rw [pointwise]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => integrable_term i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => integrable_term i j)]
  refine sum_congr rfl fun j _ => ?_
  unfold term
  have h₁ := integrable_density a a d (highOffset i) (highOffset j) (1/4)
  have h₂ := integrable_density d a a 32 (highOffset i) (highOffset j)
  have h₃ := integrable_density a d a (highOffset i) 32 (highOffset j)
  have h₁₂ : Integrable (fun p => density a a d (highOffset i) (highOffset j) (1/4) p +
      density d a a 32 (highOffset i) (highOffset j) p) := h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂]
  simp only [windowBlock, testedBlock_density _ compact_symbol smooth_symbol]
  rfl

end AnalysisFormalization.A02.FrequencySplit
