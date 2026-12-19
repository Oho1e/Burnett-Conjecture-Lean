module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.CompactWindows

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace AnalysisFormalization.QuantitativeFreezing.Localization

open Set Filter
open AnalysisFormalization.A02.FrequencySplit (E)
open AnalysisFormalization.P01 (exists_projectedChartCutoff)
open scoped ContDiff Topology

private theorem cutoff {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : SchwartzMap E ℂ, HasCompactSupport (f : E → ℂ) ∧ tsupport (f : E → ℂ) ⊆ U ∧
      ∀ x ∈ K, (f : E → ℂ) =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨η, sm, compact, supp, W, hW, hKW, _, one⟩ := exists_projectedChartCutoff hK hU hKU
  have hc : HasCompactSupport (fun x : E => (η x : ℂ)) := compact.comp_left Complex.ofReal_zero
  refine ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp sm), hc, ?_, ?_⟩
  · refine Subset.trans (show tsupport (fun x : E => (η x : ℂ)) ⊆ tsupport η from ?_) supp
    apply closure_mono
    intro y hy hz
    exact hy ((congrArg Complex.ofReal hz).trans Complex.ofReal_zero)
  · intro x hx
    filter_upwards [hW.mem_nhds (hKW hx)] with y hy
    exact (congrArg Complex.ofReal (one hy)).trans Complex.ofReal_one

/-- Insert a new plateau by multiplying it by the deficit of the existing sum.
This leaves every previous summand unchanged and requires no division. -/
private theorem fill (b : E → SchwartzMap E ℂ) (s : Finset E)
    (hb : ∀ i ∈ s, HasCompactSupport (b i : E → ℂ)) :
    ∃ p : E → SchwartzMap E ℂ,
      (∀ i ∈ s, HasCompactSupport (p i : E → ℂ) ∧
        tsupport (p i : E → ℂ) ⊆ tsupport (b i : E → ℂ)) ∧
      ∀ y, (∃ i ∈ s, b i y = 1) → ∑ i ∈ s, p i y = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨b, by simp, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨p, hp, hsum⟩ := ih (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    let r (y : E) := 1 - ∑ j ∈ t, p j y
    have hr : ContDiff ℝ ∞ r :=
      contDiff_const.sub (ContDiff.sum fun j _ => (p j).smooth ⊤)
    have hc : HasCompactSupport (fun y => b i y * r y) :=
      (hb i (Finset.mem_insert_self _ _)).mul_right
    let f := hc.toSchwartzMap (((b i).smooth ⊤).mul hr)
    let u (j : E) := if j = i then f else p j
    have ui : u i = f := ite_eq_left rfl
    have ut (j : E) (hj : j ∈ t) : u j = p j :=
      ite_eq_right (show j ≠ i from fun h => hi (h ▸ hj))
    refine ⟨u, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with h | h
      · subst j
        rw [ui]
        exact ⟨hc, tsupport_mul_subset_left (f := (b i : E → ℂ)) (g := r)⟩
      · rw [ut j h]
        exact hp j h
    · rintro y ⟨j, hj, hone⟩
      have he : ∑ k ∈ t, u k y = ∑ k ∈ t, p k y :=
        Finset.sum_congr rfl fun k hk => congrArg (fun g : SchwartzMap E ℂ => g y) (ut k hk)
      rw [Finset.sum_insert hi, ui, he]
      change b i y * (1 - ∑ k ∈ t, p k y) + ∑ k ∈ t, p k y = 1
      rcases Finset.mem_insert.mp hj with h | h
      · subst j
        rw [hone, one_mul, sub_add_cancel]
      · rw [hsum y ⟨j, h, hone⟩, sub_self, mul_zero, zero_add]

/-- A finite smooth partition near a compact set, with a second cutoff
equal to one near the full support of each individual window. -/
theorem finiteWindows (D : Set E) (hD : IsCompact D) (V : E → Set E)
    (hV : ∀ x ∈ D, IsOpen (V x)) (hx : ∀ x ∈ D, x ∈ V x) :
    ∃ (s : Finset E) (p q : E → SchwartzMap E ℂ), ↑s ⊆ D ∧
      (∀ i ∈ s, HasCompactSupport (p i : E → ℂ) ∧ HasCompactSupport (q i : E → ℂ) ∧
        tsupport (p i : E → ℂ) ⊆ V i ∧ tsupport (q i : E → ℂ) ⊆ V i ∧
        ∀ x ∈ tsupport (p i : E → ℂ), (q i : E → ℂ) =ᶠ[𝓝 x] fun _ => 1) ∧
      ∀ x ∈ D, (fun y => ∑ i ∈ s, p i y) =ᶠ[𝓝 x] fun _ => 1 := by
  classical
  choose! b hb using (fun i hi => cutoff (isCompact_singleton (x := i)) (hV i hi)
    (singleton_subset_iff.mpr (hx i hi)))
  obtain ⟨s, hs, cover⟩ := hD.elim_nhds_subcover_nhdsSet (U := fun i => {y | b i y = 1})
    (fun i hi => (hb i hi).2.2 i (mem_singleton i))
  obtain ⟨p, hp, sum⟩ := fill b s (fun i hi => (hb i (hs i hi)).1)
  have sub (i : E) (hi : i ∈ s) : tsupport (p i : E → ℂ) ⊆ V i :=
    (hp i hi).2.trans (hb i (hs i hi)).2.1
  choose! q hq using (fun i hi => cutoff (hp i hi).1 (hV i (hs i hi)) (sub i hi))
  refine ⟨s, p, q, fun {_} hi => hs _ hi, ?_, ?_⟩
  · exact fun i hi => ⟨(hp i hi).1, (hq i hi).1, sub i hi, (hq i hi).2⟩
  · intro x h
    filter_upwards [mem_nhdsSet_iff_forall.mp cover x h] with y hy
    obtain ⟨i, hi, he⟩ := mem_iUnion₂.mp hy
    exact sum y ⟨i, hi, he⟩

end AnalysisFormalization.QuantitativeFreezing.Localization

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
namespace AnalysisFormalization.QuantitativeFreezing.Localization
open AnalysisFormalization.QuantitativeFreezing.ChartModel
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open scoped ContDiff NNReal ENNReal Topology ComplexConjugate

/-- A neighborhood of one diagonal point, before any choice of windows. -/
structure DiagonalPatch where
  U : Set E
  threshold : ℝ
  amp : E → E → E → ℂ
  kernel : E → E → ℂ
  deriving Inhabited

abbrev ChartOp := SchwartzMap E ℂ → E → ℂ

/-- The estimates are only required within this patch. -/
structure ValidPatch (Ω : Set E) (a : E → E → ℝ) (B : ChartOp)
    (c : E) (P : DiagonalPatch) : Prop where
  op : IsOpen P.U
  center : c ∈ P.U
  inside : P.U ⊆ Ω
  high : 1 ≤ P.threshold
  smooth : ContDiffOn ℝ ∞ (fun z : E × E × E => P.amp z.1 z.2.1 z.2.2) (P.U ×ˢ P.U ×ˢ univ)
  order : ChartOrderOne P.U P.amp
  tail : ChartTail P.U P.threshold (fun x ξ => P.amp x x ξ - (a x ξ : ℂ))
  regular : ContDiffOn ℝ 1 (uncurry P.kernel) (P.U ×ˢ P.U)
  action : ∀ u : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) →
    tsupport (u : E → ℂ) ⊆ P.U → ∀ x ∈ P.U,
      B u x = chartIntegral P.amp u x + compactKernelAction P.kernel u x

def offDiagonal (Ω : Set E) : Set (E × E) :=
  {z | z.1 ∈ Ω ∧ z.2 ∈ Ω ∧ z.1 ≠ z.2}

/-- The off-diagonal formula is only tested at a point outside the support
of the input. Additivity is restricted to compact inputs on the chart. -/
structure SeparatedKernel (Ω : Set E) (B : ChartOp) (G : E → E → ℂ) : Prop where
  regular : ContDiffOn ℝ 1 (uncurry G) (offDiagonal Ω)
  action : ∀ u : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) →
    tsupport (u : E → ℂ) ⊆ Ω → ∀ x ∈ Ω, x ∉ tsupport (u : E → ℂ) →
      B u x = compactKernelAction G u x
  add : ∀ u v : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) →
    HasCompactSupport (v : E → ℂ) → tsupport (u : E → ℂ) ⊆ Ω →
    tsupport (v : E → ℂ) ⊆ Ω → ∀ x ∈ Ω, B (u+v) x = B u x + B v x

structure WindowPair (U : Set E) (p q : SchwartzMap E ℂ) : Prop where
  cp : HasCompactSupport (p : E → ℂ)
  cq : HasCompactSupport (q : E → ℂ)
  hp : tsupport (p : E → ℂ) ⊆ U
  hq : tsupport (q : E → ℂ) ⊆ U
  one : ∀ x ∈ tsupport (p : E → ℂ), (q : E → ℂ) =ᶠ[𝓝 x] fun _ => 1

def wave (P : DiagonalPatch) (p q : SchwartzMap E ℂ) (x y ξ : E) :=
  p x * q y * P.amp x y ξ

def closePart (P : DiagonalPatch) (p q : SchwartzMap E ℂ) (x y : E) :=
  p x * q y * P.kernel x y

def awayPart (G : E → E → ℂ) (p q : SchwartzMap E ℂ) (x y : E) :=
  p x * (1-q y) * G x y

def remnant (P : DiagonalPatch) (G : E → E → ℂ) (p q : SchwartzMap E ℂ) (x y : E) :=
  closePart P p q x y + awayPart G p q x y

def principalError (P : DiagonalPatch) (a : E → E → ℝ) (p : SchwartzMap E ℂ) (x ξ : E) :=
  p x * (P.amp x x ξ - (a x ξ : ℂ))

theorem diagonalIdentity {P : DiagonalPatch} {p q : SchwartzMap E ℂ}
    (h : WindowPair P.U p q) (a : E → E → ℝ) (x ξ : E) :
    principalError P a p x ξ = wave P p q x x ξ - p x * (a x ξ : ℂ) := by
  by_cases hx : x ∈ tsupport (p : E → ℂ)
  · have eq : q x = 1 := (h.one x hx).self_of_nhds
    simp only [principalError, wave, eq, mul_one, mul_sub]
  · have eq : p x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [principalError,wave,eq]

theorem separatedOpen {Ω : Set E} (hΩ : IsOpen Ω) : IsOpen (offDiagonal Ω) :=
  (hΩ.preimage continuous_fst).inter
    ((hΩ.preimage continuous_snd).inter (isOpen_ne_fun continuous_fst continuous_snd))

end AnalysisFormalization.QuantitativeFreezing.Localization

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
namespace AnalysisFormalization.QuantitativeFreezing.Localization
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03
open AnalysisFormalization.QuantitativeFreezing.ChartModel
open scoped ContDiff NNReal Topology BigOperators

private theorem scaledAxis (F : E → E → E → ℂ) (x y ξ : E)
    (k : ℕ) (e : Fin k → AmplitudeAxis) :
    ‖iteratedFDeriv ℝ k (scaledAmplitude F x y ξ) 0 (amplitudeAxisVector ∘ e)‖ =
      (∏ i : Fin k, if (e i).1 = 2 then (1 + ‖ξ‖) else 1) *
        ‖iteratedFDeriv ℝ k (fun z : E × E × E => F z.1 z.2.1 z.2.2) (x,y,ξ)
          (fun i => amplitudeAxisVector (e i))‖ := by
  let w (i : Fin k) := if (e i).1 = 2 then (1+‖ξ‖) else 1
  let v (i : Fin k) := amplitudeAxisVector (e i)
  have factor (s : AmplitudeAxis) :
      amplitudeFrequencyScale (1+‖ξ‖) (amplitudeAxisVector s) =
        (if s.1 = 2 then (1+‖ξ‖) else 1) • amplitudeAxisVector s := by
    rcases s with ⟨b,j⟩
    fin_cases b <;> simp [amplitudeAxisVector]
  have e' : (fun i => amplitudeFrequencyScale (1+‖ξ‖) (v i)) = fun i => w i • v i :=
    funext fun i => factor (e i)
  let J := iteratedFDeriv ℝ k (fun z : E × E × E => F z.1 z.2.1 z.2.2) (x,y,ξ)
  rw [scaledAmplitude_iteratedFDeriv]
  change ‖J (fun i => amplitudeFrequencyScale (1+‖ξ‖) (v i))‖ = _
  have pos (i) : 0 ≤ w i := by dsimp [w]; split <;> positivity
  rw [e',J.map_smul_univ w v,norm_smul,Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => pos i)]

/-- The grouped ordered partials of a smooth global amplitude control every
sequence of coordinate directions, in the convention of the chart input. -/
theorem chartOrderOne_of_estimates (F : E → E → E → ℂ)
    (sm : ContDiff ℝ ∞ (fun z : E × E × E => F z.1 z.2.1 z.2.2))
    (est : AmplitudePartialEstimates F) : ChartOrderOne univ F := by
  intro k
  obtain ⟨C,c⟩ := est.finite k
  refine ⟨C,fun x _ y _ ξ e => ?_⟩
  rw [← scaledAxis]
  exact scaled_amplitude_coordinate_bound F sm k C c k le_rfl x y ξ e

private theorem chartOrderBound (D : Set E) (A : E → E → E → ℂ)
    (h : ChartOrderOne D A) (k : ℕ) :
    ∃ M : ℝ≥0, ∀ x ∈ D, ∀ y ∈ D, ∀ ξ : E,
      ‖iteratedFDeriv ℝ k (scaledAmplitude A x y ξ) 0‖ ≤ M * (1+‖ξ‖) := by
  obtain ⟨C,hc⟩ := h k
  refine ⟨12^k*C, fun x hx y hy ξ => ?_⟩
  push_cast
  rw [mul_assoc]
  apply amplitude_opNorm_le_of_axis_bounds
  intro e
  exact (scaledAxis A x y ξ k e).trans_le (hc x hx y hy ξ e)

private def cost (p : SchwartzMap E ℂ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (N+1), (N.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i p

private theorem cost_nonneg (p : SchwartzMap E ℂ) (N : ℕ) : 0 ≤ cost p N :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)

private theorem cost_mono (p : SchwartzMap E ℂ) : Monotone (cost p) := by
  intro k n h
  calc
    cost p k ≤
        ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i p :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.choose_le_choose i h) (apply_nonneg _ _)
    _ ≤ cost p n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
        fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)

private theorem jet_mul (p : SchwartzMap E ℂ) (x : E)
    (P : (E × E × E) →L[ℝ] E) (contract : ‖P‖ ≤ 1)
    {D : Set (E × E × E)} (op : IsOpen D) (zero : 0 ∈ D)
    {g : E × E × E → ℂ} (sm : ContDiffOn ℝ ∞ g D) {N : ℕ} {T : ℝ}
    (jet : ∀ i ≤ N, ‖iteratedFDeriv ℝ i g 0‖ ≤ T)
    (k : ℕ) (hk : k ≤ N) :
    ‖iteratedFDeriv ℝ k (fun z => p (x+P z) * g z) 0‖ ≤ cost p N * T := by
  have hT : 0 ≤ T := (norm_nonneg _).trans (jet 0 (Nat.zero_le _))
  have hp : ContDiff ℝ ∞ (fun z => p (x+P z)) := p.smooth'.comp (contDiff_const.add P.contDiff)
  have win (i : ℕ) :
      ‖iteratedFDeriv ℝ i (fun z => p (x+P z)) 0‖ ≤ SchwartzMap.seminorm ℝ 0 i p := by
    rw [iteratedFDeriv_affine_actual p p.smooth' P x 0 i, map_zero,add_zero]
    have t := (iteratedFDeriv ℝ i p x).norm_compContinuousLinearMap_le (fun _ : Fin i => P)
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at t
    exact t.trans ((mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) contract)).trans (p.norm_iteratedFDeriv_le_seminorm ℝ i x))
  have h := norm_iteratedFDerivWithin_mul_le hp.contDiffOn sm op.uniqueDiffOn zero
    (n := k) (by exact_mod_cast le_top)
  simp_rw [iteratedFDerivWithin_of_isOpen _ op zero] at h
  apply h.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (cost_mono p hk) hT)
  rw [cost, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul
    (mul_le_mul_of_nonneg_left (win i) (Nat.cast_nonneg _))
    (jet (k-i) ((Nat.sub_le _ _).trans hk)) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))

private theorem local_jet (U : Set E) (op : IsOpen U) (p q : SchwartzMap E ℂ)
    (F : E → E → E → ℂ)
    (sm : ContDiffOn ℝ ∞ (fun z : E × E × E => F z.1 z.2.1 z.2.2) (U ×ˢ U ×ˢ univ))
    (x y ξ : E) (hx : x ∈ U) (hy : y ∈ U) (N : ℕ) {T : ℝ}
    (jet : ∀ i ≤ N, ‖iteratedFDeriv ℝ i (scaledAmplitude F x y ξ) 0‖ ≤ T)
    (k : ℕ) (hk : k ≤ N) :
    ‖iteratedFDeriv ℝ k (scaledAmplitude (fun u v ζ => p u * q v * F u v ζ) x y ξ) 0‖ ≤
      cost p N * (cost q N * T) := by
  let X := ContinuousLinearMap.fst ℝ E (E × E)
  let Y := (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  have hY : ‖Y‖ ≤ 1 := Y.opNorm_le_bound zero_le_one fun z => by
    change ‖z.2.1‖ ≤ 1 * ‖z‖
    simpa only [one_mul] using (norm_fst_le z.2).trans (norm_snd_le z)
  let Φ (z : E × E × E) := (x,y,ξ) + amplitudeFrequencyScale (1+‖ξ‖) z
  let D := Φ ⁻¹' (U ×ˢ U ×ˢ univ)
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_const.add (amplitudeFrequencyScale (1+‖ξ‖)).contDiff
  have hD : IsOpen D := (op.prod (op.prod isOpen_univ)).preimage hΦ.continuous
  have zero : 0 ∈ D := by simp [D,Φ,hx,hy]
  let g := scaledAmplitude F x y ξ
  have hg : ContDiffOn ℝ ∞ g D := sm.comp hΦ.contDiffOn (mapsTo_preimage _ _)
  let v (z : E × E × E) := q (y+Y z)
  have hv : ContDiff ℝ ∞ v := q.smooth'.comp (contDiff_const.add Y.contDiff)
  have innerJet := jet_mul q y Y hY hD zero hg jet
  have outerJet := jet_mul p x X (ContinuousLinearMap.norm_fst_le ..)
    hD zero (hv.contDiffOn.mul hg) innerJet k hk
  change ‖iteratedFDeriv ℝ k (fun z => p (x+X z) * v z * g z) 0‖ ≤ _
  simp_rw [mul_assoc]
  exact outerJet

/-- Two independent compactly supported complex windows give a smooth
global amplitude. Both the ordered and the grouped symbol bounds follow
from their local ordered counterparts. Nothing is used about F off U. -/
theorem windowOrder (U : Set E) (op : IsOpen U) (p q : SchwartzMap E ℂ)
    (cp : HasCompactSupport (p : E → ℂ)) (cq : HasCompactSupport (q : E → ℂ))
    (hp : tsupport (p : E → ℂ) ⊆ U) (hq : tsupport (q : E → ℂ) ⊆ U)
    (F : E → E → E → ℂ)
    (sm : ContDiffOn ℝ ∞ (fun z : E × E × E => F z.1 z.2.1 z.2.2) (U ×ˢ U ×ˢ univ))
    (est : ChartOrderOne U F) :
    let G := fun x y ξ => p x * q y * F x y ξ
    ContDiff ℝ ∞ (fun z : E × E × E => G z.1 z.2.1 z.2.2) ∧
      AmplitudePartialEstimates G ∧ ChartOrderOne univ G := by
  let G := fun x y ξ => p x * q y * F x y ξ
  let g := fun z : E × E × E => G z.1 z.2.1 z.2.2
  have outside (x y ξ : E) (h : ¬ (x ∈ U ∧ y ∈ U)) : g =ᶠ[𝓝 (x,y,ξ)] (fun _ => 0) := by
    have notin : (x,y,ξ) ∉ tsupport (p : E → ℂ) ×ˢ tsupport (q : E → ℂ) ×ˢ univ :=
      fun hz => h ⟨hp hz.1,hq hz.2.1⟩
    filter_upwards [(cp.isClosed.prod (cq.isClosed.prod isClosed_univ)).isOpen_compl.mem_nhds
      notin] with z hz
    by_cases hx : z.1 ∈ tsupport (p : E → ℂ)
    · have hy : z.2.1 ∉ tsupport (q : E → ℂ) := fun hh => hz ⟨hx,hh,mem_univ _⟩
      simp only [g,G,image_eq_zero_of_notMem_tsupport hy,mul_zero,zero_mul]
    · simp only [g,G,image_eq_zero_of_notMem_tsupport hx,zero_mul]
  have smooth : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.mpr ?_
    rintro ⟨x,y,ξ⟩
    by_cases pair : x ∈ U ∧ y ∈ U
    · exact (((p.smooth'.comp contDiff_fst).mul
        (q.smooth'.comp (contDiff_fst.comp contDiff_snd))).contDiffAt).mul
        (sm.contDiffAt ((op.prod (op.prod isOpen_univ)).mem_nhds ⟨pair.1,pair.2,mem_univ _⟩))
    · exact contDiffAt_const.congr_of_eventuallyEq (outside x y ξ pair)
  have estimates : AmplitudePartialEstimates G := by
    choose M b using chartOrderBound _ F est
    intro α β ν
    let N := α.length + β.length + ν.length
    let L := (Finset.range (N+1)).sup M
    let C : ℝ≥0 := ⟨cost p N * (cost q N * L),mul_nonneg (cost_nonneg _ _)
      (mul_nonneg (cost_nonneg _ _) L.coe_nonneg)⟩
    suffices budget : AmplitudePartialBudget G N C from ⟨C,budget α β ν le_rfl⟩
    apply amplitude_partial_budget_of_scaled_jets G smooth
    intro k hk x y ξ
    change ‖iteratedFDeriv ℝ k (scaledAmplitude G x y ξ) 0‖ ≤ _
    by_cases pair : x ∈ U ∧ y ∈ U
    · have jet (j : ℕ) (hj : j ≤ N) :
          ‖iteratedFDeriv ℝ j (scaledAmplitude F x y ξ) 0‖ ≤ (L : ℝ) * (1+‖ξ‖) := by
        apply (b j x pair.1 y pair.2 ξ).trans
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast
          (Finset.le_sup (f := M) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))) (by positivity)
      apply (local_jet U op p q F sm x y ξ pair.1 pair.2 N jet k hk).trans_eq
      change _ = cost p N * (cost q N * (L : ℝ)) * (1+‖ξ‖)
      simp only [mul_assoc]
    · rw [scaledAmplitude_iteratedFDeriv]
      change ‖(iteratedFDeriv ℝ k g (x,y,ξ)).compContinuousLinearMap _‖ ≤ _
      rw [((outside x y ξ pair).iteratedFDeriv ℝ k).self_of_nhds,iteratedFDeriv_fun_zero,
        Pi.zero_apply]
      change ‖(0 : ContinuousMultilinearMap ℝ (fun _ : Fin k => E × E × E) ℂ)‖ ≤ _
      rw [norm_zero]
      positivity
  exact ⟨smooth,estimates,chartOrderOne_of_estimates G smooth estimates⟩

/-- High-frequency smoothness survives multiplication and extension even
when the tail is not a function of any regularity outside U. -/
theorem windowTailSmooth (U : Set E) (op : IsOpen U) (p : SchwartzMap E ℂ)
    (cp : HasCompactSupport (p : E → ℂ)) (hp : tsupport (p : E → ℂ) ⊆ U)
    (H : ℝ) (s : E → E → ℂ)
    (sm : ContDiffOn ℝ ∞ (uncurry s) (U ×ˢ {ξ | H < ‖ξ‖})) :
    ContDiffOn ℝ ∞ (uncurry (fun x ξ => p x * s x ξ)) (univ ×ˢ {ξ | H < ‖ξ‖}) := by
  rintro ⟨x,ξ⟩ ⟨_,high⟩
  by_cases hx : x ∈ U
  · have hs : ContDiffAt ℝ ∞ (uncurry s) (x,ξ) :=
      sm.contDiffAt ((op.prod (isOpen_lt continuous_const continuous_norm)).mem_nhds ⟨hx,high⟩)
    exact (((p.smooth'.comp contDiff_fst).contDiffAt).mul hs).contDiffWithinAt
  · have outside : x ∉ tsupport (p : E → ℂ) := fun h => hx (hp h)
    have zero : uncurry (fun x ξ => p x * s x ξ) =ᶠ[𝓝 (x,ξ)] (fun _ => 0) := by
      filter_upwards [(continuous_fst.tendsto (x,ξ)).eventually
        (cp.isClosed.isOpen_compl.mem_nhds outside)] with z hz
      exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hz) _
    exact (contDiffAt_const.congr_of_eventuallyEq zero).contDiffWithinAt

private theorem sliceAt {s : E → E → ℂ} {p : E × E}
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

/-- A single complex spatial window extends the given high-frequency
remainder by zero. All derivatives and all bounds are local to the open set. -/
theorem windowTail (U : Set E) (op : IsOpen U) (p : SchwartzMap E ℂ)
    (cp : HasCompactSupport (p : E → ℂ)) (hp : tsupport (p : E → ℂ) ⊆ U)
    (H : ℝ) (s : E → E → ℂ)
    (sm : ContDiffOn ℝ ∞ (uncurry s) (U ×ˢ {ξ | H < ‖ξ‖})) (tail : ChartTail U H s) :
    ChartTail univ H (fun x ξ => p x * s x ξ) := by
  intro n m
  choose D d using tail n
  let L (i : ℕ) := (m.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i p * D (m-i)
  have pos (i) : 0 ≤ L i :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) (D _).coe_nonneg
  have nonneg := Finset.sum_nonneg (s := Finset.range (m+1)) (fun i _ => pos i)
  refine ⟨⟨∑ i ∈ Finset.range (m+1), L i,nonneg⟩,fun x _ ξ high => ?_⟩
  let J (y : E) := iteratedFDeriv ℝ n (s y) ξ
  have h (y : E) (hy : y ∈ U) : ContDiffAt ℝ ∞ (uncurry s) (y,ξ) :=
    sm.contDiffAt ((op.prod (isOpen_lt continuous_const continuous_norm)).mem_nhds ⟨hy,high⟩)
  have smooth : ContDiffOn ℝ ∞ J U := fun y hy =>
    ((sliceAt (h y hy) n).comp y (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  have pull : (fun y => iteratedFDeriv ℝ n (fun η => p y * s y η) ξ) =
      fun y => p y • J y := by
    funext y
    by_cases hy : y ∈ U
    · have hs : ContDiffAt ℝ n (s y) ξ :=
        ((h y hy).comp ξ (contDiffAt_const.prodMk contDiffAt_id)).of_le (by exact_mod_cast le_top)
      exact iteratedFDeriv_const_smul_apply' (a := p y) hs
    · have hz : p y = 0 := image_eq_zero_of_notMem_tsupport (fun h' => hy (hp h'))
      simp [hz]
  rw [pull]
  by_cases hx : x ∈ U
  · have estimate := norm_iteratedFDerivWithin_smul_le p.smooth'.contDiffOn smooth
      op.uniqueDiffOn hx (n := m) (by exact_mod_cast le_top)
    simp_rw [iteratedFDerivWithin_of_isOpen _ op hx] at estimate
    apply (mul_le_mul_of_nonneg_left estimate (by positivity : 0 ≤ (1+‖ξ‖)^n)).trans
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have wj := p.norm_iteratedFDeriv_le_seminorm ℝ i x
    have jj : (1+‖ξ‖)^n * ‖iteratedFDeriv ℝ (m-i) J x‖ ≤ D (m-i) := d (m-i) x hx ξ high
    rw [mul_left_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left wj (Nat.cast_nonneg _)) jj
      (by positivity) (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
  · have outside : x ∉ tsupport (p : E → ℂ) := fun h' => hx (hp h')
    have z : (fun y => p y • J y) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [cp.isClosed.isOpen_compl.mem_nhds outside] with y hy
      exact (congrArg (· • J y) (image_eq_zero_of_notMem_tsupport hy)).trans (zero_smul _ _)
    rw [(z.iteratedFDeriv ℝ m).self_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    exact nonneg

end AnalysisFormalization.QuantitativeFreezing.Localization

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
namespace AnalysisFormalization.QuantitativeFreezing.Localization
open AnalysisFormalization.QuantitativeFreezing.ChartModel
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open scoped ContDiff NNReal ENNReal Topology ComplexConjugate

variable {I : Type} {D : Set E}

theorem aggregateOrder (s : Finset I) (F : I → E → E → E → ℂ)
    (sm : ∀ i ∈ s, ContDiff ℝ ∞ (fun z : E × E × E => F i z.1 z.2.1 z.2.2))
    (bounds : ∀ i ∈ s, ChartOrderOne univ (F i)) :
    ChartOrderOne D (fun x y ξ => ∑ i ∈ s, F i x y ξ) := by
  classical
  intro k
  choose! C hC using fun i hi => bounds i hi k
  refine ⟨∑ i ∈ s, C i,?_⟩
  intro x _ y _ ξ e
  let f (i : I) (z : E × E × E) := F i z.1 z.2.1 z.2.2
  let J i := iteratedFDeriv ℝ k (f i) (x,y,ξ)
  let w := ∏ j : Fin k, if (e j).1 = 2 then (1 + ‖ξ‖) else 1
  let v := fun j => amplitudeAxisVector (e j)
  have wp : 0 ≤ w := Finset.prod_nonneg fun j _ => by split <;> positivity
  have each (i) (hi : i ∈ s) : ContDiffAt ℝ k (f i) (x,y,ξ) :=
    ((sm i hi).of_le (by simp)).contDiffAt
  have eq : (∑ i ∈ s, J i) v = ∑ i ∈ s, J i v :=
    map_sum (ContinuousMultilinearMap.applyAddHom v) J s
  change w * ‖iteratedFDeriv ℝ k (fun z => ∑ i ∈ s, f i z) (x,y,ξ) v‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply each]
  change w * ‖(∑ i ∈ s, J i) v‖ ≤ _
  rw [eq, NNReal.coe_sum, Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le s (fun i => J i v)) wp).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => hC i hi x (mem_univ _) y (mem_univ _) ξ e

private theorem sumSliceAt {s : E → E → ℂ} {p : E × E}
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

/-- The comparison need only hold as a germ in the base variable.
This keeps mixed derivatives at boundary points of D. -/
theorem aggregateTail (s : Finset I) (H : ℝ) (f : I → E → E → ℂ)
    (sm : ∀ i ∈ s, ContDiffOn ℝ ∞ (uncurry (f i)) (univ ×ˢ {ξ | H < ‖ξ‖}))
    (bounds : ∀ i ∈ s, ChartTail univ H (f i))
    (g : E → E → ℂ)
    (agree : ∀ x ∈ D, g =ᶠ[𝓝 x] fun y ξ => ∑ i ∈ s, f i y ξ) :
    ChartTail D H g := by
  classical
  intro n m
  choose! C hC using fun i hi => bounds i hi n m
  refine ⟨∑ i ∈ s, C i,?_⟩
  intro x hx ξ hξ
  have op : IsOpen ((univ : Set E) ×ˢ {ξ : E | H < ‖ξ‖}) :=
    isOpen_univ.prod (isOpen_lt continuous_const continuous_norm)
  have diff (i) (hi : i ∈ s) (y : E) : ContDiffAt ℝ ∞ (uncurry (f i)) (y,ξ) :=
    (sm i hi).contDiffAt (op.mem_nhds ⟨mem_univ _,hξ⟩)
  let J (i : I) (y : E) := iteratedFDeriv ℝ n (f i y) ξ
  have jets (i) (hi : i ∈ s) : ContDiffAt ℝ m (J i) x :=
    ((sumSliceAt (diff i hi x) n).comp (f := fun y => (y,ξ)) x
      (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)
  have ev : (fun y => iteratedFDeriv ℝ n (g y) ξ) =ᶠ[𝓝 x] fun y => ∑ i ∈ s, J i y := by
    filter_upwards [agree x hx] with y hy
    change g y = fun η => ∑ i ∈ s, f i y η at hy
    rw [hy]
    apply iteratedFDeriv_fun_sum_apply
    intro i hi
    exact ((diff i hi y).comp (f := fun η => (y,η)) ξ
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  rw [(ev.iteratedFDeriv ℝ m).self_of_nhds, iteratedFDeriv_fun_sum_apply jets,
    NNReal.coe_sum]
  apply (mul_le_mul_of_nonneg_left
    (norm_sum_le s (fun i => iteratedFDeriv ℝ m (J i) x)) (by positivity)).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => hC i hi x (mem_univ _) ξ hξ

end AnalysisFormalization.QuantitativeFreezing.Localization

end
