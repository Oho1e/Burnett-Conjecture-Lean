module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Energy.OriginalLipschitzEnergy

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace AnalysisFormalization.Analysis.CompactSymmetry

open MeasureTheory Filter Metric
open AnalysisFormalization.Analysis.FirstOrderDyadic
open AnalysisFormalization.Analysis.CarlesonEmbedding
open scoped Topology BigOperators ComplexConjugate ContDiff FourierTransform

/- A rescaled unit bump gives simultaneous compact approximations of every field.
   We prove the required special case of Schwartz cutoff convergence here.
   Compare Mathlib/Analysis/Distribution/SchwartzSpace/CompactSupport.lean
   (Terence Tao, 2026, Apache 2.0). -/
private def unitBump : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩

private def cut (t : ℝ) (f : SchwartzMap Space ℂ) : SchwartzMap Space ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x => unitBump (t • x)) f

private lemma cut_apply (t : ℝ) (f : SchwartzMap Space ℂ) :
    ⇑(cut t f) = fun x => unitBump (t • x) • f x := by
  exact SchwartzMap.smulLeftCLM_apply
    ((unitBump.hasCompactSupport.hasTemperateGrowth unitBump.contDiff).comp
      (f := fun x : Space => t • x) (by fun_prop)) f

private lemma cut_compact {t : ℝ} (ht : t ≠ 0) (f : SchwartzMap Space ℂ) :
    HasCompactSupport (cut t f : Space → ℂ) := by
  rw [cut_apply]
  exact (unitBump.hasCompactSupport.comp_smul ht).smul_right

private lemma bump_diff_derivatives (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖t‖ ≤ 1 → ∀ i ≤ n, ∀ x : Space,
      ‖iteratedFDeriv ℝ i (fun y => unitBump (t • y) - 1) x‖ ≤ C := by
  have h : ContDiff ℝ ∞ (unitBump : Space → ℝ) := unitBump.contDiff
  obtain ⟨C, hC, hbound⟩ := unitBump.hasCompactSupport.exists_bound_iteratedFDeriv h n
  refine ⟨C + 1, by positivity, ?_⟩
  intro t ht i hi x
  rw [iteratedFDeriv_comp_const_smul (f := fun z => unitBump z - 1) t
    ((h.sub contDiff_const).of_le (by exact_mod_cast le_top)), norm_smul, norm_pow]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)).trans ?_
  have hb := hbound i hi (t • x)
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero] at hb ⊢
    exact (norm_sub_le _ _).trans (add_le_add hb (norm_one.le))
  | succ i =>
    rw [fun_iteratedFDeriv_sub_apply (h.contDiffAt.of_le (by exact_mod_cast le_top))
      contDiffAt_const, iteratedFDeriv_succ_const, Pi.zero_apply, sub_zero]
    exact hb.trans (le_add_of_nonneg_right zero_le_one)

private lemma cut_tendsto (f : SchwartzMap Space ℂ) :
    Tendsto (fun t => cut t f) (𝓝 0) (𝓝 f) := by
  rw [(schwartz_withSeminorms ℝ Space ℂ).tendsto_nhds]
  rintro ⟨k, n⟩ δ hδ
  obtain ⟨C, hC, hbound⟩ := bump_diff_derivatives n
  let M := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * C * SchwartzMap.seminorm ℝ (k + 1) (n - i) f
  have hM : 0 ≤ M := by unfold M; positivity
  have ht : Tendsto (fun t : ℝ => ‖t‖ * M) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_norm_zero (E := ℝ)).mul_const M
  filter_upwards [ht.eventually (gt_mem_nhds hδ), closedBall_mem_nhds (0 : ℝ) one_pos]
    with t htδ ht1
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n (cut t f - f)
    (mul_nonneg (norm_nonneg t) hM) ?_) htδ
  intro x
  have he : ⇑(cut t f - f) = fun y => (unitBump (t • y) - 1) • f y := by
    funext y
    simp only [sub_apply, cut_apply, sub_smul, one_smul]
  rw [he]
  by_cases hx : ‖t • x‖ < 1
  · have hz : (fun y => (unitBump (t • y) - 1) • f y) =ᶠ[𝓝 x] 0 := by
      have ho : IsOpen {y : Space | ‖t • y‖ < 1} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [ho.mem_nhds hx] with y hy
      have hm : t • y ∈ closedBall (0 : Space) unitBump.rIn :=
        mem_closedBall_zero_iff.mpr (le_of_lt (show ‖t • y‖ < 1 from hy))
      simp [unitBump.one_of_mem_closedBall hm]
    rw [(hz.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero]
    exact mul_nonneg (norm_nonneg t) hM
  · have hlarge : 1 ≤ ‖t‖ * ‖x‖ := by simpa only [norm_smul] using le_of_not_gt hx
    have hsmall := hbound t (mem_closedBall_zero_iff.mp ht1)
    calc
      _ ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => (unitBump (t • y) - 1) • f y) x‖ *
          (‖t‖ * ‖x‖) := le_mul_of_one_le_right (by positivity) hlarge
      _ ≤ ‖t‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun y => unitBump (t • y) - 1) x‖ *
          (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) f x‖) := by
        have hd : ContDiff ℝ ∞ (fun y : Space => unitBump (t • y) - 1) :=
          (unitBump.contDiff.comp (contDiff_const_smul t)).sub contDiff_const
        grw [norm_iteratedFDeriv_smul_le hd (f.smooth ⊤) x (by exact_mod_cast le_top)]
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact (Finset.sum_congr rfl fun _ _ => by ring).le
      _ ≤ ‖t‖ * M := by
        unfold M
        gcongr with i hi
        · exact hsmall i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) x
        · exact SchwartzMap.le_seminorm ℝ _ _ f x

private lemma moment_tendsto {F : ℝ → SchwartzMap Space ℂ}
    (hF : Tendsto F (𝓝 0) (𝓝 0)) (k : ℕ) :
    Tendsto (fun t => ∫ ξ, ‖ξ‖ ^ k * ‖F t ξ‖) (𝓝 0) (𝓝 0) := by
  let μ := volume (α := Space)
  have hs (j : ℕ) : Tendsto (fun t => SchwartzMap.seminorm ℝ j 0 (F t)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (SchwartzMap.seminorm ℝ j 0 : SchwartzMap Space ℂ → ℝ) :=
      (schwartz_withSeminorms ℝ Space ℂ).continuous_seminorm (j, 0)
    simpa only [Function.comp_def, map_zero] using (hc.tendsto 0).comp hF
  let B := 2 ^ μ.integrablePower * ∫ ξ, (1 + ‖ξ‖) ^ (-(μ.integrablePower : ℝ)) ∂μ
  have h := ((hs 0).add (hs (k + μ.integrablePower))).const_mul B
  rw [add_zero, mul_zero] at h
  refine squeeze_zero (fun t => integral_nonneg (fun ξ => by positivity)) ?_ h
  intro t
  simpa only [norm_iteratedFDeriv_zero] using
    SchwartzMap.integral_pow_mul_iteratedFDeriv_le ℝ μ (F t) k 0

private lemma first_moment_tendsto {F : ℝ → SchwartzMap Space ℂ}
    (hF : Tendsto F (𝓝 0) (𝓝 0)) :
    Tendsto (fun t => ∫ ξ, (1 + ‖ξ‖) * ‖F t ξ‖) (𝓝 0) (𝓝 0) := by
  have h := (moment_tendsto hF 0).add (moment_tendsto hF 1)
  rw [add_zero] at h
  refine h.congr (fun t => ?_)
  rw [← integral_add ((F t).integrable_pow_mul volume 0) ((F t).integrable_pow_mul volume 1)]
  simp only [pow_zero, pow_one, add_mul]

/-- The same full operator acts on every truncation. Its error tends to zero
uniformly in the base point by the zeroth-order symbol bound. -/
private lemma cut_action_error {a : Space → Space → ℂ} (ha : FrequencyOrderOne a)
    (f : SchwartzMap Space ℂ) :
    ∃ d : ℝ → ℝ, Tendsto d (𝓝 0) (𝓝 0) ∧ ∀ t x,
      ‖firstOrderAction a (cut t f) x - firstOrderAction a f x‖ ≤ d t := by
  obtain ⟨A, _, hA⟩ := ha.order 0
  let F (t : ℝ) := SchwartzMap.fourierTransformCLM ℂ (cut t f - f)
  have hF : Tendsto F (𝓝 0) (𝓝 0) := by
    have h := (cut_tendsto f).sub_const f
    rw [sub_self] at h
    simpa only [F, Function.comp_def, map_zero] using
      ((SchwartzMap.fourierTransformCLM ℂ (V := Space) (E := ℂ)).continuous.tendsto 0).comp h
  refine ⟨fun t => A * ∫ ξ, (1 + ‖ξ‖) * ‖F t ξ‖, ?_, ?_⟩
  · simpa only [mul_zero] using (first_moment_tendsto hF).const_mul A
  intro t x
  have hsub : firstOrderAction a (cut t f - f : SchwartzMap Space ℂ) x =
      firstOrderAction a (cut t f) x - firstOrderAction a f x := by
    simpa only [one_smul, one_mul] using firstOrderAction_sub_smul a ha x (cut t f) f 1
  dsimp only
  rw [← hsub, firstOrderAction, Real.fourierInv_eq, ← integral_const_mul]
  have hI : Integrable (fun ξ => A * ((1 + ‖ξ‖) * ‖F t ξ‖)) :=
    by simpa only [pow_one] using (integrable_schwartz_weighted (F t) 1).const_mul A
  refine norm_integral_le_of_norm_le hI (.of_forall fun ξ => ?_)
  have hax : ‖a x ξ‖ ≤ A * (1 + ‖ξ‖) := by
    simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hA x ξ
  rw [Circle.norm_smul, norm_mul, ← mul_assoc A]
  exact mul_le_mul_of_nonneg_right hax (norm_nonneg (F t ξ))

private lemma cut_pair_tendsto {a : Space → Space → ℂ} (ha : HormanderOrderOne a)
    (f g : SchwartzMap Space ℂ) :
    Tendsto (fun t => ∫ x, conj (cut t g x) * firstOrderAction a (cut t f) x)
      (𝓝 0) (𝓝 (∫ x, conj (g x) * firstOrderAction a f x)) := by
  have hf := ha.firstBaseFrequencyOrderOne.frequency
  obtain ⟨d, hd, herror⟩ := cut_action_error hf f
  obtain ⟨_, M, hM, hbound⟩ := firstOrderAction_continuous_and_bounded hf ha.smooth.continuous f
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖ * (1 + M)) ?_ ?_
    (g.integrable.norm.mul_const (1 + M)) ?_
  · refine .of_forall fun t => ?_
    exact ((Complex.continuous_conj.comp (cut t g).continuous).mul
      (firstOrderAction_continuous_and_bounded hf ha.smooth.continuous (cut t f)).1).aestronglyMeasurable
  · filter_upwards [hd.eventually (gt_mem_nhds zero_lt_one)] with t ht
    refine .of_forall fun x => ?_
    rw [norm_mul, Complex.norm_conj]
    apply mul_le_mul _ _ (norm_nonneg _) (norm_nonneg _)
    · rw [cut_apply, norm_smul, Real.norm_of_nonneg unitBump.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) unitBump.le_one
    · exact (norm_le_norm_sub_add _ (firstOrderAction a f x)).trans
        (add_le_add ((herror t x).trans ht.le) (hbound x))
  · refine .of_forall fun x => ?_
    have hgt : Tendsto (fun t => cut t g x) (𝓝 0) (𝓝 (g x)) := by
      refine tendsto_const_nhds.congr' ?_
      have hx : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ => t • x) := by fun_prop
        simpa only [zero_smul] using hc.tendsto (0 : ℝ)
      filter_upwards [hx.eventually unitBump.eventuallyEq_one] with t ht
      simp only [cut_apply, show unitBump (t • x) = 1 from ht, one_smul]
    have hat : Tendsto (fun t => firstOrderAction a (cut t f) x) (𝓝 0)
        (𝓝 (firstOrderAction a f x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun t => herror t x) hd
    exact (Complex.continuous_conj.continuousAt.tendsto.comp hgt).mul hat

private lemma conj_pair (f g : Space → ℂ) :
    conj (∫ x, conj (f x) * g x) = ∫ x, conj (g x) * f x := by
  rw [← integral_conj]
  exact integral_congr_ae (.of_forall fun x => by simp [mul_comm])

private lemma eq_of_cut_pair {L R : ℝ → ℂ} {l r : ℂ}
    (hL : Tendsto L (𝓝 0) (𝓝 l)) (hR : Tendsto R (𝓝 0) (𝓝 r))
    (h : ∀ t, t ≠ 0 → L t = conj (R t)) : l = conj r := by
  have hEq : L =ᶠ[𝓝[≠] (0 : ℝ)] (fun t => conj (R t)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht using h t ht
  have hconj := (Complex.continuous_conj.tendsto r).comp hR
  exact tendsto_nhds_unique ((hL.mono_left nhdsWithin_le_nhds).congr' hEq)
    (hconj.mono_left nhdsWithin_le_nhds)

/-- A scalar full symbol symmetric on compactly supported tests is symmetric
on Schwartz functions, with precisely the same left action. -/
theorem scalarFormal_of_compact {a : Space → Space → ℂ} (ha : HormanderOrderOne a)
    (h : ∀ f g : SchwartzMap Space ℂ, HasCompactSupport (f : Space → ℂ) →
      HasCompactSupport (g : Space → ℂ) →
      (∫ x, conj (g x) * firstOrderAction a f x) =
        ∫ x, conj (firstOrderAction a g x) * f x) :
    FirstOrderFormalSymmetry a := by
  intro g f
  rw [← conj_pair f (firstOrderAction a g)]
  refine eq_of_cut_pair (cut_pair_tendsto ha f g) (cut_pair_tendsto ha g f) ?_
  intro t ht
  rw [conj_pair]
  exact h _ _ (cut_compact ht f) (cut_compact ht g)

section Matrix
variable {ι : Type*} [Fintype ι] {a : ι → ι → Space → Space → ℂ}

private lemma matrix_pair_eq_sum (ha : ∀ i j, HormanderOrderOne (a i j))
    (f g : ι → SchwartzMap Space ℂ) (i : ι) :
    (∫ x, conj (g i x) * matrixFirstOrderAction a f i x) =
      ∑ j, ∫ x, conj (g i x) * firstOrderAction (a i j) (f j) x := by
  simp only [matrixFirstOrderAction, Finset.mul_sum]
  refine integral_finsetSum Finset.univ ?_
  intro j _
  obtain ⟨hC, M, _, hB⟩ := firstOrderAction_continuous_and_bounded
    (ha i j).firstBaseFrequencyOrderOne.frequency (ha i j).smooth.continuous (f j)
  refine ((g i).integrable.norm.mul_const M).mono'
    (((Complex.continuous_conj.comp (g i).continuous).mul hC).aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)

private lemma matrix_pair_tendsto (ha : ∀ i j, HormanderOrderOne (a i j))
    (f g : ι → SchwartzMap Space ℂ) :
    Tendsto (fun t => ∑ i, ∫ x, conj (cut t (g i) x) *
      matrixFirstOrderAction a (fun j => cut t (f j)) i x) (𝓝 0)
      (𝓝 (∑ i, ∫ x, conj (g i x) * matrixFirstOrderAction a f i x)) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  rw [matrix_pair_eq_sum ha]
  have h := tendsto_finsetSum Finset.univ (fun j _ => cut_pair_tendsto (ha i j) (f j) (g i))
  exact h.congr fun t => (matrix_pair_eq_sum ha (fun j => cut t (f j))
    (fun j => cut t (g j)) i).symm

private lemma conj_matrix_pair (f g : ι → SchwartzMap Space ℂ) :
    conj (∑ i, ∫ x, conj (f i x) * matrixFirstOrderAction a g i x) =
      ∑ i, ∫ x, conj (matrixFirstOrderAction a g i x) * f i x := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => conj_pair (f i) _

/-- The compact-test matrix identity implies the full Schwartz identity.
No support restriction on the symbol or kernel is needed in this step. -/
theorem matrixFormal_of_compact (ha : ∀ i j, HormanderOrderOne (a i j))
    (h : ∀ f g : CompactSchwartzComponents ι,
      (∑ i, ∫ x, conj (g.val i x) * matrixFirstOrderAction a f.val i x) =
        ∑ i, ∫ x, conj (matrixFirstOrderAction a g.val i x) * f.val i x) :
    MatrixFirstOrderFormalSymmetry a := by
  intro f g
  rw [← conj_matrix_pair]
  refine eq_of_cut_pair (matrix_pair_tendsto ha f g) (matrix_pair_tendsto ha g f) ?_
  intro t ht
  have he := h ⟨fun i => cut t (f i), fun i => cut_compact ht (f i)⟩
    ⟨fun i => cut t (g i), fun i => cut_compact ht (g i)⟩
  exact he.trans (conj_matrix_pair _ _).symm

end Matrix

end AnalysisFormalization.Analysis.CompactSymmetry

end

noncomputable section
set_option autoImplicit false
namespace AnalysisFormalization.Analysis.CompactSymmetry

open MeasureTheory AnalysisFormalization.Analysis.FirstOrderDyadic
open AnalysisFormalization.Analysis.CarlesonEmbedding
open scoped BigOperators ComplexConjugate ContDiff

/-- The global scalar-coefficient estimate for a matrix action symmetric on
compactly supported fields. One constant works for every compact support. -/
theorem originalRadianScalarLipschitzEnergy_of_compact {ι : Type*} [Fintype ι]
    {a : ι → ι → Space → Space → ℂ} (ha : ∀ i j, HormanderOrderOne (a i j))
    (hProper : ∀ i j, ProperKernelRelation (firstOrderKernelRelation (cycleFrequencySymbol (a i j))))
    (hSym : ∀ f g : CompactSchwartzComponents ι,
      (∑ i, ∫ x, conj (g.val i x) * radianMatrixFirstOrderAction a f.val i x) =
        ∑ i, ∫ x, conj (radianMatrixFirstOrderAction a g.val i x) * f.val i x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : Fin 4 → Fin 4 → Space → ℂ),
      (∀ b d, ContDiff ℝ ∞ (r b d)) →
      (∀ b d x, conj (r b d x) = r b d x) →
      (∀ b d x, r b d x = r d b x) →
      let entries : Fin 4 × Fin 4 → Space → ℂ := fun i => r i.1 i.2
      HasFiniteCoordinateW1Infty entries → ∀ f : CompactSchwartzComponents ι,
        |2 * (∑ i, ∫ x, conj (radianMatrixFirstOrderAction a f.val i x) *
          compactScalarPrincipalField r f i x).im| ≤ C * coordinateW1Infty entries *
            (compactMatrixCoordinateH1 f)^2 := by
  have he := matrixFormal_of_compact (fun i j => (ha i j).cycleFrequencySymbol)
    (fun f g => by simpa only [radianMatrixFirstOrderAction_eq] using hSym f g)
  apply originalRadianScalarLipschitzEnergy ha hProper
  intro f g
  simpa only [radianMatrixFirstOrderAction_eq] using he f g

/-- The global Hermitian-coefficient estimate for a scalar action symmetric
on compactly supported scalar tests, unchanged on all field components. -/
theorem originalRadianHermitianLipschitzEnergy_of_compact {ι : Type*} [Fintype ι]
    {a : Space → Space → ℂ} (ha : HormanderOrderOne a)
    (hProper : ProperKernelRelation (firstOrderKernelRelation (cycleFrequencySymbol a)))
    (hSym : ∀ f g : SchwartzMap Space ℂ, HasCompactSupport (f : Space → ℂ) →
      HasCompactSupport (g : Space → ℂ) →
      (∫ x, conj (g x) * radianFirstOrderAction a f x) =
        ∫ x, conj (radianFirstOrderAction a g x) * f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : Fin 4 → Fin 4 → ι → ι → Space → ℂ),
      (∀ b d i j, ContDiff ℝ ∞ (r b d i j)) →
      (∀ b d i j x, conj (r b d i j x) = r d b j i x) →
      let entries : Fin 4 × Fin 4 × ι × ι → Space → ℂ := fun i => r i.1 i.2.1 i.2.2.1 i.2.2.2
      HasFiniteCoordinateW1Infty entries → ∀ f : CompactSchwartzComponents ι,
        |2 * (∑ i, ∫ x, conj (radianFirstOrderAction a (f.val i) x) *
          compactFinitePrincipalField r f i x).im| ≤ C * coordinateW1Infty entries *
            (compactMatrixCoordinateH1 f)^2 := by
  have he := scalarFormal_of_compact ha.cycleFrequencySymbol
    (fun f g hf hg => by simpa only [radianFirstOrderAction_eq] using hSym f g hf hg)
  apply originalRadianHermitianLipschitzEnergy (ι := ι) ha hProper
  intro f g
  simpa only [radianFirstOrderAction_eq] using he g f

end AnalysisFormalization.Analysis.CompactSymmetry

end
