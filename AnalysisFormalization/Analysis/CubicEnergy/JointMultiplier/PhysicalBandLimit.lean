module

public import AnalysisFormalization.Analysis.CubicEnergy.JointMultiplier.BandLimit

@[expose] public section

/-! # Reconstructing bilinear operators from their spatial convolution blocks -/

set_option autoImplicit false

noncomputable section

namespace AnalysisFormalization.A02.FrequencySplit

open Filter MeasureTheory AnalysisFormalization.RicciSymbol
open scoped BigOperators ContDiff Topology

def spatialBlock (m : Joint → ℝ) (s : ℝ) (f v : SchwartzMap E ℂ) (x : E) : ℂ :=
  ∫ y : Joint, blockKernel (symbolBlock m) y * (f (x - s • y.1) * v (x - s • y.2))

private theorem profile_bound (m : Joint → ℝ) (hs : ContDiffOn ℝ ∞ m {p | p ≠ 0})
    (homogeneous : ∀ t : ℝ, 0 < t → ∀ z, m (t • z) = m z) : ∃ C : ℝ, ∀ p, ‖m p‖ ≤ C := by
  obtain ⟨C, _, bounded⟩ := degreeZero_derivative_bounds m hs homogeneous 0
  refine ⟨max C ‖m 0‖, fun p => ?_⟩
  by_cases zero : p = 0
  · simpa only [zero] using le_max_right C ‖m 0‖
  · have at_p : ‖m p‖ ≤ C := by simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using bounded p zero
    exact at_p.trans (le_max_left _ _)

theorem spatial_partial_sums_tendsto (m : Joint → ℝ) (hs : ContDiffOn ℝ ∞ m {p | p ≠ 0})
    (homogeneous : ∀ t : ℝ, 0 < t → ∀ z, m (t • z) = m z)
    (f v : SchwartzMap E ℂ) (x : E) :
    Tendsto (fun N => ∑ k ∈ Finset.range (N + N), spatialBlock m (bandFactor N k) f v x) atTop
      (𝓝 (∫ p, (m p : ℂ) * testCarrier f v x p)) := by
  obtain ⟨C, profile_bounded⟩ := profile_bound m hs homogeneous
  obtain ⟨compact, smooth⟩ := symbolBlock_regular m hs
  have pointwise_fourier (s : ℝ) : spatialBlock m s f v x =
      ∫ p, symbolBlock m (s • p) * testCarrier f v x p :=
    block_operator_fourier (symbolBlock m) compact smooth s f v x
  obtain ⟨p, maximum⟩ := smooth.continuous.norm.exists_forall_ge_of_hasCompactSupport compact.norm
  have carrier := testCarrier_integrable f v x
  have integrable_block (s : ℝ) : Integrable (fun p => symbolBlock m (s • p) * testCarrier f v x p) := by
    have dilation : Continuous (fun p : Joint => s • p) := by fun_prop
    exact carrier.bdd_mul (smooth.continuous.comp dilation).aestronglyMeasurable
      (.of_forall fun q => maximum (s • q))
  refine (partialSymbol_integrals_tendsto m hs homogeneous C profile_bounded f v x).congr fun N => ?_
  simp_rw [pointwise_fourier]
  rw [← integral_finsetSum _ (fun k _ => integrable_block (bandFactor N k))]
  exact integral_congr_ae (.of_forall fun p => Finset.sum_mul ..)

theorem cubic_symbols_spatial_reconstruction (b : E → ℝ) (hb : ContDiffOn ℝ ∞ b {x | x ≠ 0})
    (hh : ∀ t : ℝ, 0 < t → ∀ z, b (t • z) = t * b z) (j : Index)
    (m : Joint → ℝ) (h : m = (fun q => lowSymbol b j q.1 q.2) ∨
      m = (fun q => productSymbol j q.1 q.2) ∨ m = (fun q => inputSymbol j q.1 q.2))
    (f v : SchwartzMap E ℂ) (x : E) :
    Tendsto (fun N => ∑ k ∈ Finset.range (N + N), spatialBlock m (bandFactor N k) f v x) atTop
      (𝓝 (∫ p, (m p : ℂ) * testCarrier f v x p)) := by
  obtain ⟨low, product, input, _⟩ := (commutator_symbol_decomposition b hb hh).1 j
  rcases h with rfl | rfl | rfl
  · exact spatial_partial_sums_tendsto _ low.1 (fun t ht q => lowSymbol_scale hb hh j t ht q.1 q.2) f v x
  · exact spatial_partial_sums_tendsto _ product.1 (fun t ht q => (highSymbols_scale j t ht q.1 q.2).1) f v x
  · exact spatial_partial_sums_tendsto _ input.1 (fun t ht q => (highSymbols_scale j t ht q.1 q.2).2) f v x

end AnalysisFormalization.A02.FrequencySplit
