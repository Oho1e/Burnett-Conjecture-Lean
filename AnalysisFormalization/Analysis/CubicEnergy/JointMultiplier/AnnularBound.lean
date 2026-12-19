module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.BilinearKernel

@[expose] public section

/-! # Annular pieces of the first-order commutator symbols -/

set_option autoImplicit false
noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open MeasureTheory Metric Set Filter AnalysisFormalization.RicciSymbol
open scoped ENNReal ContDiff Topology

def ballWindow : ContDiffBump (0 : Freq8) := ⟨1,2,by norm_num,by norm_num⟩

def annularWindow (u : Freq8) : ℝ := ballWindow u - ballWindow ((2:ℝ) • u)

private theorem window_smooth : ContDiff ℝ ∞ annularWindow := by
  have dilation : ContDiff ℝ ∞ (fun u : Freq8 => (2:ℝ) • u) := by fun_prop
  exact ballWindow.contDiff.sub (ballWindow.contDiff.comp dilation)

private theorem window_one (u : Freq8) (hu : ‖u‖ ≤ 1) : ballWindow u = 1 :=
  ballWindow.one_of_mem_closedBall (by simpa only [ballWindow, mem_closedBall, dist_zero_right] using hu)

private theorem ball_window_zero (u : Freq8) (hu : 2 ≤ ‖u‖) : ballWindow u = 0 :=
  ballWindow.zero_of_le_dist (by simpa only [ballWindow, dist_zero_right] using hu)

private theorem annular_small (u : Freq8) (hu : ‖u‖ ≤ 1/2) : annularWindow u = 0 := by
  have doubled : ‖(2:ℝ) • u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  rw [annularWindow, window_one u (by linarith), window_one _ doubled, sub_self]

private theorem annular_large (u : Freq8) (hu : 2 ≤ ‖u‖) : annularWindow u = 0 := by
  have doubled : 2 ≤ ‖(2:ℝ) • u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  rw [annularWindow, ball_window_zero u hu, ball_window_zero _ doubled, sub_self]

def symbolBlock (m : Joint → ℝ) (p : Joint) : ℂ := (annularWindow (splitFreq.symm p)*m p : ℝ)

theorem symbolBlock_regular (m : Joint → ℝ) (hm : ContDiffOn ℝ ∞ m {q | q ≠ 0}) :
    HasCompactSupport (symbolBlock m) ∧ ContDiff ℝ ∞ (symbolBlock m) := by
  let h (u : Freq8) := ((annularWindow u * m (splitFreq u) : ℝ) : ℂ)
  have supported : HasCompactSupport h := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Freq8) 2)
    intro u hu
    by_contra outside
    have large : 2 < ‖u‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using outside
    exact hu (by simp [h, annular_large u large.le])
  have smooth : ContDiff ℝ ∞ h := by
    apply contDiff_iff_contDiffAt.mpr
    intro u
    by_cases zero : u = 0
    · subst u
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Freq8 => (0:ℂ)) 0).congr_of_eventuallyEq
      filter_upwards [ball_mem_nhds (0:Freq8) (by norm_num : 0 < (1:ℝ)/2)] with v hv
      have small : ‖v‖ < 1/2 := by simpa only [mem_ball, dist_zero_right] using hv
      simp [h, annular_small v small.le]
    · have image_ne : splitFreq u ≠ 0 := fun eq => zero (splitFreq.injective (eq.trans splitFreq.map_zero.symm))
      have away : ContDiffAt ℝ ∞ m (splitFreq u) := hm.contDiffAt (isOpen_compl_singleton.mem_nhds image_ne)
      have product := window_smooth.contDiffAt.mul (away.comp u splitFreq.contDiff.contDiffAt)
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp u product
  have composition : symbolBlock m = h ∘ splitFreq.symm := by
    funext p
    simp only [symbolBlock, Function.comp_apply, h, ContinuousLinearEquiv.apply_symm_apply]
  rw [composition]
  exact ⟨supported.comp_homeomorph splitFreq.symm.toHomeomorph, smooth.comp splitFreq.symm.contDiff⟩

theorem commutator_block_bound (b : E → ℝ) (hb : ContDiffOn ℝ ∞ b {x | x ≠ 0})
    (hh : ∀ t : ℝ, 0<t → ∀ z, b (t • z)=t*b z) (j : Index)
    (m : Joint → ℝ) (h : m = (fun q => lowSymbol b j q.1 q.2) ∨
      m = (fun q => productSymbol j q.1 q.2) ∨ m = (fun q => inputSymbol j q.1 q.2)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {p s r t : ℝ≥0∞} [ENNReal.HolderTriple p s r]
      [ENNReal.HolderTriple r t 1] (f v w : SchwartzMap E ℂ) (scale : ℝ),
      (∫⁻ y : Joint, ∫⁻ x, ‖blockKernel (symbolBlock m) y * (f (x-scale • y.1)*v (x-scale • y.2)*w x)‖ₑ) ≤
        C * (eLpNorm (f : E → ℂ) p volume * eLpNorm (v : E → ℂ) s volume * eLpNorm (w : E → ℂ) t volume) := by
  obtain ⟨low, product, input, _⟩ := (commutator_symbol_decomposition b hb hh).1 j
  have smooth : ContDiffOn ℝ ∞ m {q | q ≠ 0} := by
    rcases h with rfl|rfl|rfl
    · exact low.1
    · exact product.1
    · exact input.1
  obtain ⟨support, smooth_block⟩ := symbolBlock_regular m smooth
  exact blockKernel_uniform_pairing _ support smooth_block

end AnalysisFormalization.A02.FrequencySplit
