module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.QuantitativeFreezingInputs

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 12000000

noncomputable section

namespace AnalysisFormalization.A03

open Filter Function MeasureTheory Metric Set AnalysisFormalization.A02.FrequencySplit
open scoped BigOperators ContDiff NNReal Topology

theorem exists_smooth_principal_symbol_jet_budget (a : E → E → ℝ) (Rb : ℝ)
    (ha : ContDiffOn ℝ ∞ (uncurry a) {p : E × E | p.2 ≠ 0})
    (support : ∀ x ξ, x ∉ closedBall (0 : E) Rb → a x ξ = 0) :
    ∃ Ma : ℝ, 0 ≤ Ma ∧ PrincipalSymbolJetBudget a Ma := by
  classical
  let cutoff : ContDiffBump (0 : E) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  let b (x ξ : E) := (1 - cutoff ξ) * a x ξ
  have hb : ContDiff ℝ ∞ (uncurry b) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p.2 = 0
    · have hNear : ∀ᶠ q : E × E in 𝓝 p, q.2 ∈ ball (0 : E) (1/8) :=
        (continuous_snd.tendsto p).eventually (isOpen_ball.mem_nhds (by
          rw [hp]
          exact mem_ball_self (by norm_num : (0 : ℝ) < 1/8)))
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hNear] with q hq
      change (1 - cutoff q.2) * a q.1 q.2 = 0
      rw [cutoff.one_of_mem_closedBall (ball_subset_closedBall hq), sub_self, zero_mul]
    · have hOpen : IsOpen {q : E × E | q.2 ≠ 0} := isOpen_ne.preimage continuous_snd
      exact (contDiffAt_const.sub (cutoff.contDiff.comp contDiff_snd).contDiffAt).mul
        (ha.contDiffAt (hOpen.mem_nhds hp))
  let swap (p : E × E) : E × E := (p.2, p.1)
  have swapSmooth : ContDiff ℝ ∞ swap := contDiff_snd.prodMk contDiff_fst
  let ringSet : Set E := closedBall 0 2 ∩ {ξ | (1/2 : ℝ) ≤ ‖ξ‖}
  have hring : IsCompact ringSet := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hSubset : principalSymbolAnnulus ⊆ ringSet := by
    intro ξ hξ
    exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hξ.2.le, hξ.1.le⟩
  have entry (orders : Fin 17 × Fin 9) : ∃ B : ℝ≥0,
      ∀ x ξ, ξ ∈ principalSymbolAnnulus →
      ‖iteratedFDeriv ℝ orders.2.val (fun y => iteratedFDeriv ℝ orders.1.val (a y) ξ) x‖ ≤ (B : ℝ) := by
    let mixedIn (ξ x : E) := iteratedFDeriv ℝ orders.1.val (b x) ξ
    have hInner : ContDiff ℝ ∞ (uncurry mixedIn) :=
      (smooth_right_slice_iterated_fderiv b hb orders.1.val).comp swapSmooth
    let mixed (p : E × E) := iteratedFDeriv ℝ orders.2.val (mixedIn p.2) p.1
    have hMixed : ContDiff ℝ ∞ mixed :=
      (smooth_right_slice_iterated_fderiv mixedIn hInner orders.2.val).comp swapSmooth
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : E) Rb).prod hring).exists_bound_of_continuousOn
      hMixed.continuous.continuousOn
    refine ⟨⟨max B 0, le_max_right _ _⟩, ?_⟩
    intro x ξ hξ
    by_cases hx : x ∈ closedBall (0 : E) Rb
    · have hed (y : E) : b y =ᶠ[𝓝 ξ] a y := by
        have hOpen : IsOpen {η : E | (1/4 : ℝ) < ‖η‖} := isOpen_lt continuous_const continuous_norm
        have hξ' : (1/4 : ℝ) < ‖ξ‖ := lt_trans (by norm_num) hξ.1
        filter_upwards [hOpen.mem_nhds hξ'] with η hη
        have out : cutoff.rOut ≤ dist η 0 := by simpa only [dist_zero_right] using le_of_lt hη
        simp only [b, cutoff.zero_of_le_dist out, sub_zero, one_mul]
      have eq : (fun y => iteratedFDeriv ℝ orders.1.val (a y) ξ) = mixedIn ξ :=
        funext fun y => ((hed y).iteratedFDeriv ℝ orders.1.val).self_of_nhds.symm
      rw [eq]
      exact (hB (x,ξ) ⟨hx, hSubset hξ⟩).trans (le_max_left _ _)
    · have eq : (fun y => iteratedFDeriv ℝ orders.1.val (a y) ξ) =ᶠ[𝓝 x] (fun _ : E => 0) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
        rw [show a y = (fun _ : E => (0 : ℝ)) from funext (fun ζ => support y ζ hy)]
        simp only [iteratedFDeriv_fun_zero, Pi.zero_apply]
      rw [(eq.iteratedFDeriv ℝ orders.2.val).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact le_max_right _ _
  choose bounds valid using entry
  let Ma := Finset.univ.sup bounds
  have bound : ∀ r ≤ 16, ∀ j ≤ 8, ∀ x ξ, ξ ∈ principalSymbolAnnulus →
      ‖iteratedFDeriv ℝ j (fun y => iteratedFDeriv ℝ r (a y) ξ) x‖ ≤ (Ma : ℝ) := by
    intro r hr j hj x ξ hξ
    let idx : Fin 17 × Fin 9 := (⟨r, by omega⟩, ⟨j, by omega⟩)
    have hLe : bounds idx ≤ Ma := Finset.le_sup (f := bounds) (Finset.mem_univ idx)
    exact (valid idx x ξ hξ).trans (by exact_mod_cast hLe)
  refine ⟨Ma, Ma.coe_nonneg, ⟨fun r hr j _ hj => bound r hr j hj, ?_⟩⟩
  intro r hr x ξ hξ
  simpa only [norm_iteratedFDeriv_zero] using bound r hr 0 (by decide) x ξ
    (sphere_subset_principalSymbolAnnulus hξ)

theorem tail_coordinates_of_directional_bounds {H : ℝ} {r : E → E → ℂ}
    (tail : RadianOrderZeroSymbolTail H r) (N : ℕ) :
    HighFrequencyTailCoordinateEstimates H r ∧ ∃ M : ℝ≥0, FiniteHighFrequencyTailCoordinateBudget H r N M := by
  classical
  have mixed (m n : ℕ) : ∃ M : ℝ≥0, HighFrequencyTailMixedBound H r m n M := by
    obtain ⟨B, hB, bound⟩ := tail n m
    refine ⟨⟨B, hB⟩, fun x ξ hξ => ?_⟩
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact bound x ξ hξ
  choose M hM using mixed
  let entries := fun (m n : ℕ) (_ : Fin m → Fin 4) (_ : Fin n → Fin 4) => M m n
  refine ⟨fun m n c d => ⟨M m n, (hM m n).coordinate c d⟩, highFrequencyTailCoordinateBudgetMax N entries, ?_⟩
  exact finite_tail_coordinate_budget_of_entry_bounds entries (fun m n _ c d => (hM m n).coordinate c d)

private abbrev Triple := E × E × E
private abbrev Slot := Fin 3 × Fin 4

private def along (vector : Triple) (field : Triple → ℂ) (p : Triple) : ℂ :=
  fderiv ℝ field p vector

private theorem coordinate_eq (slot : Slot) (field : Triple → ℂ) (smooth : ContDiff ℝ ∞ field) :
    amplitudeCoordinateDerivative slot.1 slot.2 field = along (amplitudeAxisVector slot) field := by
  funext p
  let unit := EuclideanSpace.single slot.2 (1 : ℝ)
  have atP := (smooth.differentiable (by simp)).differentiableAt (x := p)
  by_cases first : slot.1 = 0
  · simp only [amplitudeCoordinateDerivative, amplitudeAxisVector, along, first, ite_true]
    exact congrArg (fun L : E →L[ℝ] ℂ => L unit)
      ((atP.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv)
  by_cases second : slot.1 = 1
  · simp only [amplitudeCoordinateDerivative, amplitudeAxisVector, along, second, ite_true]
    exact congrArg (fun L : E →L[ℝ] ℂ => L unit)
      ((atP.hasFDerivAt.comp p.2.1 ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2.1).prodMk
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.2.1 p.2.2))).fderiv)
  · simp only [amplitudeCoordinateDerivative, amplitudeAxisVector, along, first, second, ite_false]
    exact congrArg (fun L : E →L[ℝ] ℂ => L unit)
      ((atP.hasFDerivAt.comp p.2.2 ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2.2).prodMk
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.2.1 p.2.2))).fderiv)

private theorem along_smooth (v : Triple) {f : Triple → ℂ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (along v f) := (h.fderiv_right (by simp)).clm_apply contDiff_const

private theorem fold_smooth (vectors : List Triple) {f : Triple → ℂ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (vectors.foldr along f) := by
  induction vectors with
  | nil => exact h
  | cons v _ ih => exact along_smooth v ih

private theorem along_swap (u v : Triple) {f : Triple → ℂ} (h : ContDiff ℝ ∞ f) :
    along u (along v f) = along v (along u f) := by
  funext p
  have step (a b : Triple) : along a (along b f) p = fderiv ℝ (fderiv ℝ f) p a b := by
    let ev := ContinuousLinearMap.apply ℝ ℂ b
    change fderiv ℝ (ev ∘ fderiv ℝ f) p a = _
    rw [fderiv_comp p ev.differentiableAt ((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt,
      ev.fderiv]
    rfl
  rw [step, step]
  exact h.contDiffAt.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) u v

private theorem fold_perm {left right : List Triple} (perm : left.Perm right)
    {f : Triple → ℂ} (h : ContDiff ℝ ∞ f) : left.foldr along f = right.foldr along f := by
  induction perm with
  | nil => rfl
  | cons v _ ih => exact congrArg (along v) ih
  | swap v w rest => exact along_swap w v (fold_smooth rest h)
  | trans _ _ ih ij => exact ih.trans ij

private theorem fold_ofFn (f : Triple → ℂ) (h : ContDiff ℝ ∞ f) (n : ℕ) (v : Fin n → Triple) (p : Triple) :
    ((List.ofFn v).foldr along f) p = iteratedFDeriv ℝ n f p v := by
  induction n generalizing p with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons, iteratedFDeriv_succ_apply_left]
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Triple) ℂ (Fin.tail v)
    have rest : (List.ofFn fun i => v i.succ).foldr along f = ev ∘ iteratedFDeriv ℝ n f :=
      funext fun q => ih (Fin.tail v) q
    rw [rest]
    unfold along
    have hjet : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h.iteratedFDeriv_right
      (by exact_mod_cast (le_top : (⊤ : ℕ∞) + n ≤ ⊤))
    rw [fderiv_comp p ev.differentiableAt (hjet.differentiable (by simp)).differentiableAt,
      ev.fderiv]
    rfl

private def tags (b : Fin 3) (indices : List (Fin 4)) : List Slot := indices.map (Prod.mk b)

private theorem grouped (slots : List Slot) : ∃ α β ν : List (Fin 4),
    slots.Perm (tags 0 α ++ (tags 1 β ++ tags 2 ν)) := by
  induction slots with
  | nil => exact ⟨[], [], [], List.Perm.nil⟩
  | cons slot rest ih =>
    obtain ⟨α, β, ν, perm⟩ := ih
    rcases slot with ⟨block,axis⟩
    fin_cases block
    · exact ⟨axis :: α, β, ν, perm.cons _⟩
    · exact ⟨α, axis :: β, ν, (perm.cons _).trans List.perm_middle.symm⟩
    · refine ⟨α, β, axis :: ν, (perm.cons _).trans ?_⟩
      exact List.perm_middle.symm.trans (List.Perm.append_left _ List.perm_middle.symm)

private theorem fold_coordinate (slots : List Slot) {f : Triple → ℂ} (h : ContDiff ℝ ∞ f) :
    (slots.map amplitudeAxisVector).foldr along f =
      slots.foldr (fun slot => amplitudeCoordinateDerivative slot.1 slot.2) f := by
  induction slots with
  | nil => rfl
  | cons slot rest ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih, coordinate_eq slot _ (fold_smooth _ h)]

private def scaleMap (weight : ℝ) : Triple →L[ℝ] Triple :=
  (ContinuousLinearMap.fst ℝ E (E × E)).prod <|
    ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))).prod <|
      weight • (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))

private def factor (weight : ℝ) (slot : Slot) : ℝ := if slot.1 = 2 then weight else 1

private theorem scale_axis (weight : ℝ) (slot : Slot) :
    scaleMap weight (amplitudeAxisVector slot) = factor weight slot • amplitudeAxisVector slot := by
  rcases slot with ⟨block,axis⟩
  fin_cases block <;> ext <;> simp [scaleMap, amplitudeAxisVector, factor]

private theorem scaled_coordinate_eq (amp : E → E → E → ℂ)
    (smooth : ContDiff ℝ ∞ (fun p : E × E × E => amp p.1 p.2.1 p.2.2))
    (k : ℕ) (x y ξ : E) (choices : Fin k → Slot) (α β ν : List (Fin 4))
    (perm : (List.ofFn choices).Perm (tags 0 α ++ (tags 1 β ++ tags 2 ν))) :
    iteratedFDeriv ℝ k (fun p : E × E × E => amp (x+p.1) (y+p.2.1) (ξ+(1+‖ξ‖) • p.2.2))
      0 (amplitudeAxisVector ∘ choices) = (1+‖ξ‖)^ν.length • amplitudeMixedPartial amp α β ν (x,y,ξ) := by
  let point : Triple := (x,y,ξ)
  let weight := 1+‖ξ‖
  let field : Triple → ℂ := fun p => amp p.1 p.2.1 p.2.2
  let jet := iteratedFDeriv ℝ k field point
  have evaluated : jet (amplitudeAxisVector ∘ choices) = amplitudeMixedPartial amp α β ν point := by
    change iteratedFDeriv ℝ k field point _ = _
    rw [← fold_ofFn field smooth, ← List.map_ofFn,
      fold_perm (perm.map amplitudeAxisVector) smooth, fold_coordinate _ smooth]
    simp only [tags, List.foldr_append, List.foldr_map, amplitudeMixedPartial]
  have product : (∏ i, factor weight (choices i)) = weight ^ ν.length := by
    have sum := (perm.map (factor weight)).prod_eq
    simpa [List.map_ofFn, List.prod_ofFn, tags, List.map_map, Function.comp_def,
      factor, List.map_const'] using sum
  have multiply := jet.map_smul_univ (fun i => factor weight (choices i)) (amplitudeAxisVector ∘ choices)
  change jet (fun i => factor weight (choices i) • amplitudeAxisVector (choices i)) = _ • jet _ at multiply
  change iteratedFDeriv ℝ k (fun p => field (point + scaleMap weight p)) 0 (amplitudeAxisVector ∘ choices) = _
  rw [iteratedFDeriv_affine_actual field smooth, map_zero, add_zero]
  change jet (fun i => scaleMap weight (amplitudeAxisVector (choices i))) = _
  simp_rw [scale_axis]
  rw [multiply, product, evaluated]

private def baseParameterProjection : RadianParameter →L[ℝ] RadianParameter :=
  (ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.fst ℝ E E)

private def frequencyParameterProjection : RadianParameter →L[ℝ] RadianParameter :=
  (ContinuousLinearMap.inr ℝ E E).comp (ContinuousLinearMap.snd ℝ E E)

private theorem scaled_amplitude_jet_of_directional_budget
    (a : E → E → E → ℂ) (Rx Ry : ℝ) (h : CompactRadianTwoPointOrderOne a Rx Ry)
    (N : ℕ) (M : ℝ) (budget : RadianFiniteDirectionalAmplitudeBudget a N M)
    (n j : ℕ) (hnj : n + j ≤ N) (p : RadianParameter) (y : E) :
    ‖iteratedFDeriv ℝ j (fun z => radianScaledParameterJet (radianTwoPointParameter a z) n p) y‖ ≤
      (2:ℝ)^n * M * radianFrequencyWeight p.2 := by
  classical
  let J (s : Finset (Fin n)) (z : E) := radianDirectionalParameterJet (radianTwoPointParameter a z) n s p
  let w (s : Finset (Fin n)) := radianFrequencyWeight p.2 ^ s.card
  let K (s : Finset (Fin n)) : RadianParameterJet n ℂ →L[ℝ] RadianParameterJet n ℂ :=
    ContinuousLinearMap.lsmul ℝ ℝ (w s)
  have d (s : Finset (Fin n)) : ContDiff ℝ ∞ (J s) := by
    let L : RadianParameterJet n ℂ →L[ℝ] RadianParameterJet n ℂ :=
      ContinuousMultilinearMap.compContinuousLinearMapL
        (fun i : Fin n => if i ∈ s then frequencyParameterProjection else baseParameterProjection)
    change ContDiff ℝ ∞ (L ∘ fun z => iteratedFDeriv ℝ n (radianTwoPointParameter a z) p)
    exact L.contDiff.comp ((radian_two_point_parameter_jet_joint_smooth a Rx Ry h n).comp
      (contDiff_id.prodMk contDiff_const))
  have sc (s : Finset (Fin n)) :
      iteratedFDeriv ℝ j (K s ∘ J s) y = w s • iteratedFDeriv ℝ j (J s) y := by
    rw [(K s).iteratedFDeriv_comp_left (d s).contDiffAt (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))]
    rfl
  have lows : (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
  have ep : (fun z => radianScaledParameterJet (radianTwoPointParameter a z) n p) =
      (fun z => ∑ s : Finset (Fin n), (K s ∘ J s) z) := by
    funext z
    exact radian_scaled_parameter_jet_eq_directional_sum (radianTwoPointParameter a z) n p
  rw [ep, iteratedFDeriv_sum (u := (Finset.univ : Finset (Finset (Fin n))))
    (f := fun s => K s ∘ J s) (i := j) (𝕜 := ℝ)
    (fun s _ => ((K s).contDiff.comp (d s)).of_le lows)]
  simp only [Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => M*radianFrequencyWeight p.2)
    (fun s _ => ?_)).trans_eq ?_)
  · rw [sc s,norm_smul,Real.norm_of_nonneg (pow_nonneg (radian_frequency_weight_pos p.2).le _)]
    exact budget n j hnj s p y
  · simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private theorem amplitude_partial_budget_of_directional_bounds (amp : E → E → E → ℂ) (Rx Ry : ℝ)
    (hAmp : CompactRadianTwoPointOrderOne amp Rx Ry) (N : ℕ) (M : ℝ≥0)
    (budget : RadianFiniteDirectionalAmplitudeBudget amp N M) :
    AmplitudePartialBudget amp N (2 ^ N * M) := by
  intro α β ν total x y ξ
  let p : RadianParameter := (x, ξ)
  let weight := radianFrequencyWeight ξ
  let F (q : E × E × E) := amp (x + q.1) (y + q.2.1) (ξ + weight • q.2.2)
  have hF : ContDiff ℝ ∞ F := hAmp.jointSmooth.comp <|
    (contDiff_const.add contDiff_fst).prodMk ((contDiff_const.add (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_const.add ((contDiff_snd.comp contDiff_snd).const_smul weight)))
  have hParam : ContDiff ℝ ∞ (uncurry (radianTwoPointParameter amp)) :=
    hAmp.jointSmooth.comp ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
  let parameterSlots := tags 0 α ++ tags 2 ν
  let inputSlots := tags 1 β
  let slots := inputSlots ++ parameterSlots
  let n := parameterSlots.length
  let j := inputSlots.length
  let D (z : E) := radianScaledParameterJet (radianTwoPointParameter amp z) n p
  let I : RadianParameter →L[ℝ] E × E × E :=
    (ContinuousLinearMap.fst ℝ E E).prod ((0 : RadianParameter →L[ℝ] E).prod
      (ContinuousLinearMap.snd ℝ E E))
  let Y : E →L[ℝ] E × E × E :=
    (ContinuousLinearMap.inr ℝ E (E × E)).comp (ContinuousLinearMap.inl ℝ E E)
  let paramDirs (i : Fin n) : RadianParameter :=
    let v := amplitudeAxisVector (parameterSlots.get i)
    (v.1, v.2.2)
  let inputDirs (i : Fin j) : E := EuclideanSpace.single (inputSlots.get i).2 1
  have noInput (i : Fin n) : (parameterSlots.get i).1 ≠ 1 := by
    have hm := List.get_mem parameterSlots i
    simp only [parameterSlots, List.mem_append, tags, List.mem_map] at hm
    rcases hm with ⟨axis, _, he⟩ | ⟨axis, _, he⟩
    · have hslot : (0 : Fin 3) = (parameterSlots.get i).1 := congrArg Prod.fst he
      rw [← hslot]
      decide
    · have hslot : (2 : Fin 3) = (parameterSlots.get i).1 := congrArg Prod.fst he
      rw [← hslot]
      decide
  have axisNorm (slot : AmplitudeAxis) (hSlot : slot.1 ≠ 1) :
      ‖((amplitudeAxisVector slot).1, (amplitudeAxisVector slot).2.2)‖ ≤ 1 := by
    by_cases hBase : slot.1 = 0 <;>
      simp [amplitudeAxisVector, hBase, hSlot, Prod.norm_def, EuclideanSpace.single, PiLp.norm_single]
  have hParamDirs (i : Fin n) : ‖paramDirs i‖ ≤ 1 := by
    exact axisNorm _ (noInput i)
  have hInputDirs (i : Fin j) : ‖inputDirs i‖ ≤ 1 := by simp [inputDirs, EuclideanSpace.single, PiLp.norm_single]
  have axisFactor (slot : AmplitudeAxis) (hSlot : slot.1 ≠ 1) :
      I ((amplitudeAxisVector slot).1, (amplitudeAxisVector slot).2.2) =
        amplitudeAxisVector slot := by
    by_cases hBase : slot.1 = 0 <;> simp [I, amplitudeAxisVector, hBase, hSlot]
  have paramAxes : I ∘ paramDirs = amplitudeAxisVector ∘ parameterSlots.get := by
    funext i
    exact axisFactor _ (noInput i)
  have inputAxes : Y ∘ inputDirs = amplitudeAxisVector ∘ inputSlots.get := by
    funext i
    have hm : inputSlots.get i ∈ β.map (Prod.mk (1 : Fin 3)) := List.get_mem inputSlots i
    obtain ⟨axis, _, he⟩ := List.mem_map.mp hm
    change Y (EuclideanSpace.single (inputSlots.get i).2 1) = amplitudeAxisVector (inputSlots.get i)
    rw [← he]
    simp [Y, amplitudeAxisVector]
  let evalJoint := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E × E × E) ℂ (I ∘ paramDirs)
  let evalParameter := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => RadianParameter) ℂ paramDirs
  let evaluated := evalJoint ∘ iteratedFDeriv ℝ n F
  have hD : ContDiff ℝ ∞ D := by
    let stretch := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ)
      (fun _ : Fin n => radianParameterScale weight)
    exact stretch.contDiff.comp ((smooth_right_slice_iterated_fderiv _ hParam n).comp
      (contDiff_id.prodMk contDiff_const))
  have hEvaluated : ContDiff ℝ ∞ evaluated := evalJoint.contDiff.comp (hF.iteratedFDeriv_right
    (by exact_mod_cast (le_top : (⊤ : ℕ∞) + n ≤ ⊤)))
  have slice (z : E) : evaluated (Y z) = evalParameter (D (y+z)) := by
    have restr := iteratedFDeriv_affine_actual F hF I (Y z) 0 n
    rw [map_zero, add_zero] at restr
    have transform : (fun q => F (Y z + I q)) =
        (fun q => radianTwoPointParameter amp (y+z) (p + radianParameterScale weight q)) := by
      funext q
      simp [F, I, Y, p, radianTwoPointParameter, radianParameterScale, ContinuousLinearMap.prod_apply]
    have hSlice : ContDiff ℝ ∞ (radianTwoPointParameter amp (y+z)) :=
      hParam.comp (contDiff_const.prodMk contDiff_id)
    rw [transform, radian_parameter_jet_affine _ hSlice] at restr
    exact congrArg (fun jet : RadianParameterJet n ℂ => jet paramDirs) restr.symm
  have evaluateOuter : iteratedFDeriv ℝ j evaluated 0 (Y ∘ inputDirs) =
      iteratedFDeriv ℝ j D y inputDirs paramDirs := by
    have hj : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
    have chain := Y.iteratedFDeriv_comp_right hEvaluated (0 : E) hj
    rw [map_zero] at chain
    have comp := congrArg (fun jet : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℂ =>
      jet inputDirs) chain
    refine comp.symm.trans ?_
    have shifted : ContDiff ℝ ∞ (fun z => D (y+z)) := hD.comp (contDiff_const.add contDiff_id)
    rw [show evaluated ∘ Y = evalParameter ∘ (fun z => D (y+z)) from funext slice,
      evalParameter.iteratedFDeriv_comp_left shifted.contDiffAt hj, iteratedFDeriv_comp_add_left, add_zero]
    rfl
  have foldInner : evaluated = (parameterSlots.map amplitudeAxisVector).foldr along F := by
    funext q
    change iteratedFDeriv ℝ n F q (I ∘ paramDirs) = _
    rw [paramAxes, ← fold_ofFn F hF, ← List.map_ofFn,
      List.ofFn_get]
  have foldAll : iteratedFDeriv ℝ slots.length F 0 (amplitudeAxisVector ∘ slots.get) =
      iteratedFDeriv ℝ j D y inputDirs paramDirs := by
    have mapInput : inputSlots.map amplitudeAxisVector = List.ofFn (Y ∘ inputDirs) := by
      rw [inputAxes, ← List.map_ofFn, List.ofFn_get]
    rw [← fold_ofFn F hF, ← List.map_ofFn, List.ofFn_get]
    change (((inputSlots ++ parameterSlots).map amplitudeAxisVector).foldr along F) 0 = _
    rw [List.map_append, List.foldr_append, ← foldInner, mapInput, fold_ofFn _ hEvaluated, evaluateOuter]
  have perm : (List.ofFn slots.get).Perm (tags 0 α ++ (tags 1 β ++ tags 2 ν)) := by
    rw [List.ofFn_get]
    simpa only [slots, inputSlots, parameterSlots, List.append_assoc] using
      (List.perm_append_comm : (tags 1 β ++ tags 0 α).Perm (tags 0 α ++ tags 1 β)).append_right (tags 2 ν)
  have evalScaled := scaled_coordinate_eq amp hAmp.jointSmooth slots.length x y ξ slots.get α β ν perm
  change iteratedFDeriv ℝ slots.length F 0 (amplitudeAxisVector ∘ slots.get) = _ at evalScaled
  rw [foldAll] at evalScaled
  have order : n + j ≤ N := by
    simp only [n, j, parameterSlots, inputSlots, tags, List.length_append, List.length_map]
    omega
  have norm_le {k : ℕ} {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup V] [NormedSpace ℝ V]
      (jet : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) V) (v : Fin k → X)
      (hv : ∀ i, ‖v i‖ ≤ 1) : ‖jet v‖ ≤ ‖jet‖ :=
    (jet.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hv i)))
  have evaluatedBound := (norm_le ((iteratedFDeriv ℝ j D y) inputDirs) paramDirs hParamDirs).trans
    (norm_le (iteratedFDeriv ℝ j D y) inputDirs hInputDirs)
  rw [evalScaled, norm_smul, Real.norm_of_nonneg (by positivity)] at evaluatedBound
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  refine evaluatedBound.trans ((scaled_amplitude_jet_of_directional_budget amp Rx Ry hAmp N M budget
    n j order p y).trans ?_)
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : n ≤ N)) M.coe_nonneg)
    (radian_frequency_weight_pos ξ).le

theorem amplitude_partials_of_directional_bounds (amp : E → E → E → ℂ) (Rx Ry : ℝ)
    (hAmp : CompactRadianTwoPointOrderOne amp Rx Ry) (directions : RadianOrdinaryDirectionalAmplitudeBounds amp) :
    AmplitudePartialEstimates amp ∧ ∀ N : ℕ, ∃ M : ℝ≥0, AmplitudePartialBudget amp N M := by
  have finite (N : ℕ) : ∃ M : ℝ≥0, AmplitudePartialBudget amp N M := by
    obtain ⟨M, hM, budget⟩ := exists_finite_directional_amplitude_budget amp directions N
    exact ⟨_, amplitude_partial_budget_of_directional_bounds amp Rx Ry hAmp N ⟨M, hM⟩ budget⟩
  refine ⟨?_, finite⟩
  intro α β ν
  obtain ⟨bound, valid⟩ := finite (α.length + β.length + ν.length)
  exact ⟨bound, valid α β ν le_rfl⟩

end AnalysisFormalization.A03
