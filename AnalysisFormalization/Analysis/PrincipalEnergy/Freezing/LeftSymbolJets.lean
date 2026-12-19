module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.LocalKernelAction
public import AnalysisFormalization.Analysis.PrincipalEnergy.Localization.GlobalOrderOneSmoothAction

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
namespace AnalysisFormalization.QuantitativeFreezing.TestSymbols

open Filter Function Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03
open AnalysisFormalization.QuantitativeFreezing.ChartModel
open scoped ContDiff NNReal Topology BigOperators

section Directions
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def along (v : X) (f : X → ℂ) (x : X) : ℂ := fderiv ℝ f x v

private theorem foldSmooth (vs : List X) {f : X → ℂ} {x : X} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (vs.foldr along f) x := by
  induction vs with
  | nil => exact h
  | cons _ _ ih => exact (ih.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem alongSwap (u v : X) {f : X → ℂ} {x : X} (h : ContDiffAt ℝ ∞ f x) :
    along u (along v f) x = along v (along u f) x := by
  have step (a b : X) : along a (along b f) x = fderiv ℝ (fderiv ℝ f) x a b := by
    let ev := ContinuousLinearMap.apply ℝ ℂ b
    change fderiv ℝ (ev ∘ fderiv ℝ f) x a = _
    rw [fderiv_comp x ev.differentiableAt
      ((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)), ev.fderiv]
    rfl
  rw [step, step]
  exact h.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) u v

-- Local form of the direction reordering in AmplitudePartialDerivatives.
private theorem foldPerm {S : Set X} (op : IsOpen S) {f : X → ℂ}
    (h : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) {vs ws : List X} (perm : vs.Perm ws) :
    ∀ x ∈ S, vs.foldr along f x = ws.foldr along f x := by
  induction perm with
  | nil => exact fun _ _ => rfl
  | @cons v left right _ ih =>
    intro x hx
    have eq : left.foldr along f =ᶠ[𝓝 x] right.foldr along f := by
      filter_upwards [op.mem_nhds hx] with y hy using ih y hy
    exact congrArg (fun L : X →L[ℝ] ℂ => L v) eq.fderiv_eq
  | swap u v rest => exact fun x hx => alongSwap v u (foldSmooth rest (h x hx))
  | trans _ _ ih ij => exact fun x hx => (ih x hx).trans (ij x hx)

private theorem foldJet {S : Set X} (op : IsOpen S) {f : X → ℂ}
    (h : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) (n : ℕ) (v : Fin n → X) (x : X) (hx : x ∈ S) :
    ((List.ofFn v).foldr along f) x = iteratedFDeriv ℝ n f x v := by
  induction n generalizing x with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons, iteratedFDeriv_succ_apply_left]
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => X) ℂ (Fin.tail v)
    have rest : (List.ofFn fun i => v i.succ).foldr along f =ᶠ[𝓝 x] ev ∘ iteratedFDeriv ℝ n f := by
      filter_upwards [op.mem_nhds hx] with y hy using ih (Fin.tail v) y hy
    have hj : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ n f) x := (h x hx).iteratedFDeriv_right
      (by exact_mod_cast (le_top : (⊤ : ℕ∞) + n ≤ ⊤))
    change fderiv ℝ _ x (v 0) = _
    rw [rest.fderiv_eq, fderiv_comp x ev.differentiableAt (hj.differentiableAt (by simp)),
      ev.fderiv]
    rfl

-- This handles both the projection (x,y,ξ) ↦ (x,ξ) and affine coordinate slices.
private theorem foldPull {S : Set X} (op : IsOpen S) (g : X → Y) (L : X →L[ℝ] Y)
    (dg : ∀ x, HasFDerivAt g L x) (f : Y → ℂ) (h : ∀ x ∈ S, ContDiffAt ℝ ∞ f (g x))
    (vs : List X) (x : X) (hx : x ∈ S) :
    vs.foldr along (f ∘ g) x = (vs.map L).foldr along f (g x) := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    have eq : vs.foldr along (f ∘ g) =ᶠ[𝓝 x] ((vs.map L).foldr along f) ∘ g := by
      filter_upwards [op.mem_nhds hx] with z hz using ih z hz
    have diff := (foldSmooth (vs.map L) (h x hx)).differentiableAt (by simp)
    simp only [List.map_cons,List.foldr_cons]
    change fderiv ℝ _ x v = _
    rw [eq.fderiv_eq, (diff.hasFDerivAt.comp x (dg x)).fderiv]
    rfl

end Directions

private def project : E × E × E →L[ℝ] E × E :=
  (ContinuousLinearMap.fst ℝ E (E × E)).prod
    ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E)))

private def weight (w : ℝ) (s : AmplitudeAxis) : ℝ := if s.1 = 2 then w else 1

-- The second spatial slot projects to the zero vector. Keeping it in the
-- base list avoids any restriction on the ordered choices of directions.
private theorem groupAxes (w : ℝ) (slots : List AmplitudeAxis) :
    ∃ a b : List E,
      (∀ v ∈ a, ‖v‖ ≤ 1) ∧ (∀ v ∈ b, ‖v‖ ≤ 1) ∧
      (slots.map (project ∘ amplitudeAxisVector)).Perm
        (a.map (ContinuousLinearMap.inl ℝ E E) ++ b.map (ContinuousLinearMap.inr ℝ E E)) ∧
      (slots.map (weight w)).prod = w ^ b.length := by
  induction slots with
  | nil => exact ⟨[],[],by simp,by simp,List.Perm.nil,by simp⟩
  | cons s rest ih =>
    obtain ⟨a,b,ha,hb,hp,hw⟩ := ih
    rcases s with ⟨i,j⟩
    let u : E := EuclideanSpace.single j 1
    have hu : ‖u‖ ≤ 1 := by simp [u,EuclideanSpace.single,PiLp.norm_single]
    fin_cases i
    · refine ⟨u::a,b,?_,hb,?_,?_⟩
      · simpa only [List.forall_mem_cons] using And.intro hu ha
      · exact hp.cons _
      · simp only [List.map_cons,List.prod_cons,hw]
        exact one_mul _
    · refine ⟨0::a,b,?_,hb,?_,?_⟩
      · simp only [List.forall_mem_cons,norm_zero]
        exact ⟨zero_le_one,ha⟩
      · exact hp.cons _
      · simp only [List.map_cons,List.prod_cons,hw]
        exact one_mul _
    · refine ⟨a,u::b,ha,?_,?_,?_⟩
      · simpa only [List.forall_mem_cons] using And.intro hu hb
      · exact (hp.cons _).trans List.perm_middle.symm
      · simp only [List.map_cons,List.prod_cons,hw,List.length_cons,pow_succ']
        rfl

-- Local smoothness of the frequency jet, as in Window.sliceAt.
private theorem frequencyJetAt {s : E → E → ℂ} {p : E × E}
    (hs : ContDiffAt ℝ ∞ (uncurry s) p) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun q : E × E => iteratedFDeriv ℝ n (s q.1) q.2) p := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E ℂ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp p hs
  | succ n ih =>
    let J (q : E × E) (ξ : E) := iteratedFDeriv ℝ n (s q.1) ξ
    have hJ : ContDiffAt ℝ ∞ (uncurry J) (p, p.2) :=
      ih.comp (p,p.2) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    have hd : ContDiffAt ℝ ∞ (fun q : E × E => fderiv ℝ (J q) q.2) p :=
      hJ.fderiv contDiffAt_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) ℂ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp p hd

private theorem foldedMixed {U : Set E} (op : IsOpen U) (p : E → E → ℂ)
    (sm : ∀ z ∈ U ×ˢ (univ : Set E), ContDiffAt ℝ ∞ (uncurry p) z)
    (a b : List E) (x ξ : E) (hx : x ∈ U) :
    ((a.map (ContinuousLinearMap.inl ℝ E E) ++ b.map (ContinuousLinearMap.inr ℝ E E)).foldr
        along (uncurry p)) (x,ξ) =
      iteratedFDeriv ℝ a.length (fun u => iteratedFDeriv ℝ b.length (p u) ξ) x a.get b.get := by
  let F := (b.map (ContinuousLinearMap.inr ℝ E E)).foldr along (uncurry p)
  let g (u : E) := (u,ξ)
  let J (u : E) := iteratedFDeriv ℝ b.length (p u) ξ
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin b.length => E) ℂ b.get
  have hF : ∀ u ∈ U, ContDiffAt ℝ ∞ F (g u) :=
    fun u hu => foldSmooth _ (sm (u,ξ) ⟨hu,mem_univ _⟩)
  have eval : F ∘ g =ᶠ[𝓝 x] ev ∘ J := by
    filter_upwards [op.mem_nhds hx] with u hu
    have hs (η : E) (_ : η ∈ univ) : ContDiffAt ℝ ∞ (p u) η :=
      (sm (u,η) ⟨hu,mem_univ _⟩).comp η (contDiffAt_const.prodMk contDiffAt_id)
    have eq := foldPull isOpen_univ (fun η => (u,η)) (ContinuousLinearMap.inr ℝ E E)
      (fun η => hasFDerivAt_prodMk_right u η) (uncurry p)
      (fun η _ => sm (u,η) ⟨hu,mem_univ _⟩) b ξ (mem_univ _)
    change b.foldr along (p u) ξ = F (g u) at eq
    change F (g u) = iteratedFDeriv ℝ b.length (p u) ξ b.get
    rw [← eq,← foldJet isOpen_univ hs b.length b.get ξ (mem_univ _), List.ofFn_get]
  have hJ : ContDiffAt ℝ ∞ J x :=
    (frequencyJetAt (sm (x,ξ) ⟨hx,mem_univ _⟩) b.length).comp x
      (contDiffAt_id.prodMk contDiffAt_const)
  have hs (u : E) (hu : u ∈ U) : ContDiffAt ℝ ∞ (F ∘ g) u :=
    (hF u hu).comp u (contDiffAt_id.prodMk contDiffAt_const)
  rw [List.foldr_append]
  change (a.map (ContinuousLinearMap.inl ℝ E E)).foldr along F (g x) = _
  rw [← foldPull op g (ContinuousLinearMap.inl ℝ E E)
    (fun u => hasFDerivAt_prodMk_left u ξ) F hF a x hx]
  have eq := foldJet op hs a.length a.get x hx
  rw [List.ofFn_get] at eq
  rw [eq, (eval.iteratedFDeriv ℝ a.length).self_of_nhds,
    ev.iteratedFDeriv_comp_left hJ (by exact_mod_cast le_top)]
  rfl

private theorem normApply {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) V)
    (v : Fin n → E) (h : ∀ i, ‖v i‖ ≤ 1) : ‖J v‖ ≤ ‖J‖ :=
  (J.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => h i)))

/-- On an open chart, the ordinary mixed order-one bounds of a left
symbol imply every ordered axis estimate for its two-point amplitude.
The constant at order k uses only the k+1 mixed orders with n+m=k. -/
theorem leftJets {U : Set E} (op : IsOpen U) (p : E → E → ℂ)
    (sm : ContDiffOn ℝ ∞ (Function.uncurry p) (U ×ˢ Set.univ))
    (bd : ∀ n m : ℕ, ∃ C : ℝ≥0, ∀ x ∈ U, ∀ ξ : E,
      (1+‖ξ‖)^n * ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (p y) ξ) x‖ ≤
        C * (1+‖ξ‖)) : ChartOrderOne U (fun x _ ξ => p x ξ) := by
  choose C hc using bd
  intro k
  let M (n : ℕ) := C n (k-n)
  refine ⟨(Finset.range (k+1)).sup M, fun x hx y _ ξ e => ?_⟩
  let D := U ×ˢ (univ : Set E)
  have opD : IsOpen D := op.prod isOpen_univ
  have h (z : E × E) (hz : z ∈ D) : ContDiffAt ℝ ∞ (uncurry p) z :=
    sm.contDiffAt (opD.mem_nhds hz)
  let V := project ⁻¹' D
  have opV : IsOpen V := opD.preimage project.continuous
  have pt : (x,y,ξ) ∈ V := ⟨hx,mem_univ ξ⟩
  have hs (q : E × E × E) (hq : q ∈ V) : ContDiffAt ℝ ∞ (uncurry p ∘ project) q :=
    (h (project q) hq).comp q project.contDiff.contDiffAt
  obtain ⟨a,b,ha,hb,perm,prod⟩ := groupAxes (1+‖ξ‖) (List.ofFn e)
  have len : k = a.length + b.length := by simpa using perm.length_eq
  have w : (∏ i : Fin k, if (e i).1 = 2 then (1 + ‖ξ‖) else 1) =
      (1 + ‖ξ‖)^b.length := by
    rw [List.map_ofFn,List.prod_ofFn] at prod
    exact prod
  have mixed :
      iteratedFDeriv ℝ k (uncurry p ∘ project) (x,y,ξ) (amplitudeAxisVector ∘ e) =
        iteratedFDeriv ℝ a.length (fun u => iteratedFDeriv ℝ b.length (p u) ξ) x a.get b.get := by
    rw [← foldJet opV hs k _ _ pt, ← List.map_ofFn,
      foldPull opV project project (fun _ => project.hasFDerivAt) (uncurry p)
        (fun z hz => h (project z) hz) _ _ pt, List.map_map,
      foldPerm opD h perm _ pt]
    exact foldedMixed op p h a b x ξ hx
  have bound : C b.length a.length ≤ (Finset.range (k+1)).sup M := by
    have eq : a.length = k - b.length := by omega
    rw [eq]
    exact Finset.le_sup (f := M) (Finset.mem_range.mpr (show b.length < k+1 by omega))
  rw [w]
  change _ * ‖iteratedFDeriv ℝ k (uncurry p ∘ project) (x,y,ξ) (amplitudeAxisVector ∘ e)‖ ≤ _
  rw [mixed]
  have norm := (normApply
    (iteratedFDeriv ℝ a.length (fun u => iteratedFDeriv ℝ b.length (p u) ξ) x a.get)
      b.get (fun i => hb _ (List.get_mem b i))).trans
    (normApply _ a.get (fun i => ha _ (List.get_mem a i)))
  exact (mul_le_mul_of_nonneg_left norm (by positivity)).trans
    ((hc b.length a.length x hx ξ).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (by positivity)))

end AnalysisFormalization.QuantitativeFreezing.TestSymbols

end

noncomputable section
/-!
Smooth output of a left symbol on an open chart.  At any base point we
localize the output alone, use the global order-one Fourier action on the
whole Schwartz input, and return to the original formula on the plateau.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 2400
namespace AnalysisFormalization.QuantitativeFreezing.TestSymbols

open Filter Function MeasureTheory Set
open AnalysisFormalization.QuantitativeFreezing.ChartModel
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03
open AnalysisFormalization.Analysis.FirstOrderDyadic (firstOrderAction)
open AnalysisFormalization.Analysis.CarlesonEmbedding (firstOrderAction_contDiff_of_pureBaseOrder)
open AnalysisFormalization.Microlocal.Overlap
  (leftCutoffClassicalSymbol leftCutoffClassicalSymbol_smoothOn leftCutoffClassicalSymbol_support)
open AnalysisFormalization.Microlocal.BesselLocalization (physicalCoefficient)
open AnalysisFormalization.X02.SobolevTestJet (D test_smooth test_compactSupport)
open AnalysisFormalization.P01 (exists_projectedChartCutoff)
open scoped ContDiff NNReal Topology FourierTransform

/-- The physical double integral for a left symbol coincides with the
single Fourier action in cycles, including the radian conversion. -/
private theorem leftAction_eq (p : E → E → ℂ) (u : SchwartzMap E ℂ) (x : E) :
    chartIntegral (fun x _ ξ => p x ξ) u x = firstOrderAction (normalizedWeylSymbol p) u x := by
  have hLeft : radianLeftQuantization p u x = firstOrderAction (normalizedWeylSymbol p) u x := by
    simp only [radianLeftQuantization, firstOrderAction, Real.fourierInv_eq', normalizedWeylSymbol,
      AnalysisFormalization.Microlocal.Overlap.baseFourierPhase, smul_eq_mul, mul_assoc]
  rw [← hLeft, chartIntegral, radianLeftQuantization]
  apply integral_congr_ae
  filter_upwards with ξ
  have hi : (∫ y : E, patchFourierPhase (-ξ) y * p x (tau • ξ) * u y) =
      p x (tau • ξ) * 𝓕 (u : E → ℂ) ξ := by
    rw [radian_fourier_phase_neg_integral, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [mul_comm (patchFourierPhase (-ξ) y) (p x (tau • ξ)), mul_assoc]
  exact (congrArg (patchFourierPhase ξ x * ·) hi).trans (mul_assoc _ _ _).symm

/-- The order-zero frequency jet stores the actual symbol in a linearly
isometric copy of the scalar space. -/
private theorem leftBaseBound {U : Set E} (p : E → E → ℂ)
    (bd : ∀ m : ℕ, ∃ C : ℝ≥0, ∀ x ∈ U, ∀ ξ : E,
      (1+‖ξ‖)^0 * ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ 0 (p y) ξ) x‖ ≤ C * (1+‖ξ‖)) :
    ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ U, ∀ ξ : E,
      ‖iteratedFDeriv ℝ m (fun y => normalizedWeylSymbol p y ξ) x‖ ≤ B * (1+‖ξ‖) := by
  intro m
  obtain ⟨C, hC⟩ := bd m
  have ht : 0 ≤ tau := mul_nonneg (by norm_num) Real.pi_pos.le
  refine ⟨(C : ℝ) * (1+tau), by positivity, ?_⟩
  intro x hx ξ
  let η := tau • ξ
  let I := (continuousMultilinearCurryFin0 ℝ E ℂ).symm
  let L := I.toLinearIsometry.toContinuousLinearMap
  have hEq : (fun y => iteratedFDeriv ℝ 0 (p y) η) = L ∘ (fun y => p y η) :=
    funext fun y => congrFun iteratedFDeriv_zero_eq_comp η
  have hJet := ContinuousLinearEquiv.iteratedFDeriv_comp_left (𝕜 := ℝ)
    (f := fun y => p y η) (x := x) (i := m) I.toContinuousLinearEquiv
  change iteratedFDeriv ℝ m (L ∘ (fun y => p y η)) x =
    L.compContinuousMultilinearMap (iteratedFDeriv ℝ m (fun y => p y η) x) at hJet
  have h := hC x hx η
  rw [hEq, hJet, pow_zero, one_mul, LinearIsometry.norm_compContinuousMultilinearMap
    I.toLinearIsometry] at h
  refine h.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
  dsimp only [η]
  rw [norm_smul, Real.norm_of_nonneg ht]
  nlinarith only [ht, norm_nonneg ξ]

/-- The output cutoff turns every local pure base estimate into a global
estimate. No extension of the original symbol across the boundary is needed. -/
private theorem croppedBaseBound {U : Set E} (op : IsOpen U)
    (χ : D) (sub : tsupport (χ : E → ℝ) ⊆ U)
    (q : E → E → ℂ) (sm : ContDiffOn ℝ ∞ (uncurry q) (U ×ˢ univ))
    (bd : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ U, ∀ ξ : E,
      ‖iteratedFDeriv ℝ m (fun y => q y ξ) x‖ ≤ B * (1+‖ξ‖)) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : E,
      ‖iteratedFDeriv ℝ m (fun y => leftCutoffClassicalSymbol χ q y ξ) x‖ ≤ C * (1+‖ξ‖) := by
  let θ : E → ℂ := physicalCoefficient χ
  have hθ : ContDiff ℝ ∞ θ := Complex.ofRealCLM.contDiff.comp (test_smooth χ)
  have cp : HasCompactSupport θ := (test_compactSupport χ).comp_left Complex.ofReal_zero
  let w := cp.toSchwartzMap hθ
  let A (k : ℕ) := SchwartzMap.seminorm ℝ 0 k w
  have hA (k : ℕ) : 0 ≤ A k := apply_nonneg _ _
  have hθb (k : ℕ) (x : E) : ‖iteratedFDeriv ℝ k θ x‖ ≤ A k :=
    w.norm_iteratedFDeriv_le_seminorm ℝ k x
  choose B hB hb using bd
  intro m
  let C := ∑ k ∈ Finset.range (m+1), (m.choose k : ℝ) * A k * B (m-k)
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA k)) (hB (m-k))
  refine ⟨C, hC, fun x ξ => ?_⟩
  by_cases hx : x ∈ U
  · have hq : ContDiffOn ℝ ∞ (fun y => q y ξ) U :=
      sm.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hy => ⟨hy, mem_univ _⟩)
    have prod := norm_iteratedFDerivWithin_mul_le hθ.contDiffOn hq op.uniqueDiffOn hx
      (n := m) (by exact_mod_cast le_top)
    simp only [iteratedFDerivWithin_of_isOpen _ op hx] at prod
    apply prod.trans
    unfold C
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_assoc ((m.choose k : ℝ) * A k)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hθb k x) (Nat.cast_nonneg _))
      (hb (m-k) x hx ξ) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hA k))
  · have hz : iteratedFDeriv ℝ m (fun y => leftCutoffClassicalSymbol χ q y ξ) x = 0 := by
      by_contra hn
      exact hx (sub (leftCutoffClassicalSymbol_support χ q ξ (support_iteratedFDeriv_subset m hn)))
    rw [hz, norm_zero]
    exact mul_nonneg hC (by positivity)

/-- A smooth local left symbol of order one acts smoothly on every
Schwartz input. Only the base derivatives of its zeroth frequency jet enter. -/
theorem leftSmooth {U : Set E} (op : IsOpen U) (p : E → E → ℂ)
    (sm : ContDiffOn ℝ ∞ (Function.uncurry p) (U ×ˢ Set.univ))
    (bd : ∀ n m : ℕ, ∃ C : ℝ≥0, ∀ x ∈ U, ∀ ξ : E,
      (1+‖ξ‖)^n * ‖iteratedFDeriv ℝ m (fun y => iteratedFDeriv ℝ n (p y) ξ) x‖ ≤ C * (1+‖ξ‖))
    (u : SchwartzMap E ℂ) :
    ContDiffOn ℝ ∞ (chartIntegral (fun x _ ξ => p x ξ) u) U := by
  let q := normalizedWeylSymbol p
  have hq : ContDiffOn ℝ ∞ (uncurry q) (U ×ˢ univ) :=
    sm.comp (contDiff_fst.prodMk (contDiff_snd.const_smul tau)).contDiffOn
      (fun _ hy => ⟨hy.1, mem_univ _⟩)
  intro x hx
  obtain ⟨η, dη, cη, sη, V, oV, hV, _, one⟩ :=
    exists_projectedChartCutoff isCompact_singleton op (singleton_subset_iff.mpr hx)
  let χ : D := ⟨η, dη, cη⟩
  have hCrop : ContDiff ℝ ∞ (uncurry (leftCutoffClassicalSymbol χ q)) := by
    simpa only [univ_prod_univ, contDiffOn_univ] using
      leftCutoffClassicalSymbol_smoothOn χ op isOpen_univ sη hq
  have hAct := firstOrderAction_contDiff_of_pureBaseOrder hCrop
    (croppedBaseBound op χ sη q hq (leftBaseBound p (bd 0))) u
  apply ContDiffAt.contDiffWithinAt
  apply hAct.contDiffAt.congr_of_eventuallyEq
  filter_upwards [oV.mem_nhds (hV (mem_singleton x))] with y hy
  have hη : η y = 1 := one hy
  have heq : leftCutoffClassicalSymbol χ q y = q y := by
    funext ξ
    change (η y : ℂ) * q y ξ = q y ξ
    rw [hη, Complex.ofReal_one, one_mul]
  rw [leftAction_eq, firstOrderAction, firstOrderAction, heq]

end AnalysisFormalization.QuantitativeFreezing.TestSymbols

end
