module

public import AnalysisFormalization.Analysis.AllScaleTransfer.WeightedJets
public import AnalysisFormalization.Analysis.FrozenTransport.Ward.Rates.WardAllScaleNearLowCyclicTest
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.HomogeneousMultiplier

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3800
set_option maxHeartbeats 2400000
namespace AnalysisFormalization.Analysis.CapProfileJets
open AnalysisFormalization.QuantitativeFreezing.ChartModel (sphereJetWeight le_sphereJetWeight)

open Set Filter Metric
open scoped ContDiff Topology
open AnalysisFormalization.A02.FrequencySplit (E symbol_sphere_jet_to_annulus)
open AnalysisFormalization.P01 (gaugeProjectionInfrared gaugeProjectionInfrared_contDiff
  gaugeProjectionInfrared_zero)

theorem sphereJetWeight_nonneg (N : ℕ) (f : E → ℝ) : 0 ≤ sphereJetWeight N f := by
  apply Real.sSup_nonneg
  intro y hy
  obtain ⟨n, _, x, _, rfl⟩ := mem_iUnion₂.mp hy
  exact norm_nonneg _

private theorem infraredLocallyZero {d : ℝ} (hd : 0 < d) {x : E} (hx : ‖x‖ < d/4) :
    (fun y : E => gaugeProjectionInfrared ((4/d)*‖y‖)) =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [(continuous_norm.tendsto x).eventually (Iio_mem_nhds hx)] with y hy
  change ‖y‖ < d/4 at hy
  apply gaugeProjectionInfrared_zero
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  linarith only [hy]

private theorem infraredSmooth {d : ℝ} (hd : 0 < d) :
    ContDiff ℝ ∞ (fun x : E => gaugeProjectionInfrared ((4/d)*‖x‖)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    exact infraredLocallyZero hd (by rw [hx, norm_zero]; positivity)
  · exact gaugeProjectionInfrared_contDiff.contDiffAt.comp x
      (contDiffAt_const.mul (contDiffAt_norm ℝ hx))

/-- A common cutoff produces compact jet bounds linear in the individual
sphere weights, including indices whose weight vanishes. -/
theorem sphereCutJets {I : Type} {w : I → ℝ} {N : ℕ}
    (a : I → E → ℝ) (hw : ∀ i, 0 ≤ w i)
    (sm : ∀ i, ContDiffOn ℝ ∞ (a i) {ξ | ξ ≠ 0})
    (hom : ∀ i, ∀ t : ℝ, 0 < t → ∀ ξ, a i (t • ξ) = t * a i ξ)
    (unit : ∀ i n, n ≤ N → ∀ ξ ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ n (a i) ξ‖ ≤ w i)
    (d : ℝ) (hd : 0 < d) :
    Jets w N (fun i ξ => gaugeProjectionInfrared ((4/d)*‖ξ‖) * a i ξ) := by
  let χ (x : E) := gaugeProjectionInfrared ((4/d)*‖x‖)
  have hχ : ContDiff ℝ ∞ χ := infraredSmooth hd
  have hU : IsOpen {x : E | x ≠ 0} := isOpen_ne
  have he (i : I) (x : E) (hx : ‖x‖ < d/4) :
      (fun y => χ y * a i y) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [infraredLocallyZero hd hx] with y hy
    change χ y = 0 at hy
    exact (congrArg (· * a i y) hy).trans (zero_mul _)
  constructor
  · intro i
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      exact he i x (by rw [hx, norm_zero]; positivity)
    · exact hχ.contDiffAt.mul ((sm i).contDiffAt (hU.mem_nhds hx))
  intro K hK
  obtain ⟨R, hR, hr⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨L, hL, ann⟩ := symbol_sphere_jet_to_annulus (X := E) 1 N (d/4) R
    (by positivity) hR.le
  obtain ⟨B, hb, hB⟩ := AnalysisFormalization.A05.BoxFourier.exists_compact_contDiffOn_jet_bound
    hK isOpen_univ (subset_univ K) hχ.contDiffOn N
  refine ⟨(2 : ℝ)^N * B * L, by positivity, ?_⟩
  intro i x hx n hn
  change ‖iteratedFDeriv ℝ n (fun y => χ y * a i y) x‖ ≤ _
  have hi := hw i
  by_cases hx' : ‖x‖ < d/4
  · rw [((he i x hx').iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_zero,
      Pi.zero_apply, norm_zero]
    positivity
  have hdx := le_of_not_gt hx'
  have hx0 : x ∈ {y : E | y ≠ 0} :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0 < d/4) hdx)
  have hprod := norm_iteratedFDerivWithin_mul_le hχ.contDiffOn (sm i)
    hU.uniqueDiffOn hx0 (WithTop.coe_le_coe.mpr le_top : (n : WithTop ℕ∞) ≤ ∞)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hx0] at hprod
  refine hprod.trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * B * (L * w i) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hn
      have hχj : ‖iteratedFDeriv ℝ j χ x‖ ≤ B :=
        hB j hj' x hx
      have ha := ann (a i) (sm i) (fun t ht y => by simpa only [pow_one] using hom i t ht y)
        (w i) hi (unit i) (n-j) ((Nat.sub_le n j).trans hn) x hdx (hr x hx)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hχj (by positivity)) ha
        (norm_nonneg _) (by positivity)
    _ = (2 : ℝ)^n * B * (L * w i) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      norm_cast
      rw [Nat.sum_range_choose]
    _ ≤ (2 : ℝ)^N * B * (L * w i) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hb) (mul_nonneg hL hi)
    _ = _ := (mul_assoc _ _ _).symm

theorem sphereCutJets_weight {I : Type} (N : ℕ) (a : I → E → ℝ)
    (sm : ∀ i, ContDiffOn ℝ ∞ (a i) {ξ | ξ ≠ 0})
    (hom : ∀ i, ∀ t : ℝ, 0 < t → ∀ ξ, a i (t • ξ) = t * a i ξ)
    (d : ℝ) (hd : 0 < d) :
    Jets (fun i => sphereJetWeight N (a i)) N
      (fun i ξ => gaugeProjectionInfrared ((4/d)*‖ξ‖) * a i ξ) :=
  sphereCutJets a (fun i => sphereJetWeight_nonneg N (a i)) sm hom
    (fun i => le_sphereJetWeight (sm i)) d hd

end AnalysisFormalization.Analysis.CapProfileJets

end

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3800
set_option maxHeartbeats 2400000
namespace AnalysisFormalization.Analysis.CapProfileJets

open Set Filter Metric
open scoped ContDiff Topology
open AnalysisFormalization.A02.FrequencySplit (E)
open AnalysisFormalization.P01 (gaugeProjectionInfrared gaugeProjectionInfrared_one)

/-- The degree-one extension depends only on the values on the sphere.
The formula assigns zero at the origin. -/
def sphereExtension (b : E → ℝ) (ξ : E) : ℝ :=
  ‖ξ‖ * b (‖ξ‖⁻¹ • ξ)

private theorem sphereDirection_mem {ξ : E} (h : ξ ≠ 0) :
    ‖ξ‖⁻¹ • ξ ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem sphereExtension_on (b : E → ℝ) :
    EqOn (sphereExtension b) b (sphere (0 : E) 1) := by
  intro ξ hξ
  rw [sphereExtension, mem_sphere_zero_iff_norm.mp hξ, inv_one, one_smul, one_mul]

theorem sphereExtension_hom (b : E → ℝ) (t : ℝ) (ht : 0 < t) (ξ : E) :
    sphereExtension b (t • ξ) = t * sphereExtension b ξ := by
  rw [sphereExtension, sphereExtension, norm_smul, Real.norm_of_nonneg ht.le,
    smul_smul, mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

theorem sphereExtension_eq_of_hom {f : E → ℝ}
    (h : ∀ t : ℝ, 0 < t → ∀ ξ, f (t • ξ) = t * f ξ) :
    sphereExtension f = f := by
  funext ξ
  by_cases hξ : ξ = 0
  · subst ξ
    have he := h 2 (by norm_num) 0
    rw [smul_zero] at he
    rw [sphereExtension, norm_zero, zero_mul]
    linarith
  · rw [sphereExtension, h _ (inv_pos.mpr (norm_pos_iff.mpr hξ)), ← mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ), one_mul]

theorem sphereExtension_smooth {b : E → ℝ}
    (sm : ContDiffOn ℝ ∞ b (sphere (0 : E) 1)) :
    ContDiffOn ℝ ∞ (sphereExtension b) {ξ | ξ ≠ 0} := by
  have hn : ContDiffOn ℝ ∞ (fun ξ : E => ‖ξ‖) {ξ | ξ ≠ 0} :=
    contDiffOn_id.norm ℝ (fun _ h => h)
  have hdir : ContDiffOn ℝ ∞ (fun ξ : E => ‖ξ‖⁻¹ • ξ) {ξ | ξ ≠ 0} :=
    (hn.inv (fun _ h => norm_ne_zero_iff.mpr h)).smul contDiffOn_id
  exact hn.mul (sm.comp hdir (fun _ h => sphereDirection_mem h))

end AnalysisFormalization.Analysis.CapProfileJets

end

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7800
set_option maxHeartbeats 6500000
namespace AnalysisFormalization.Analysis.CapProfileJets
open AnalysisFormalization.QuantitativeFreezing.ChartModel (sphereJetWeight)
open Set Filter MeasureTheory AnalysisFormalization.Analysis.ProjectiveNullCaps AnalysisFormalization.V03
open AnalysisFormalization.C02
open AnalysisFormalization.P01 (gaugeProjectionInfrared gaugeProjectionInfrared_one)
open AnalysisFormalization.A02.FrequencySplit (E Joint)
open scoped ContDiff Interval Topology

variable {I : Type} {w : I → ℝ} {N : ℕ}

private def stepVector (p : WardParabolicTestPoint) : E :=
  p.2.1 (parabolicRemainder p.2.2.1 p.2.2.2)

private def stepPoint (p : WardParabolicTestPoint) (t : ℝ) : E :=
  p.2.2.2.1 • p.2.1 nullAxis + t • (p.2.2.1 • stepVector p)

private theorem stepVector_smooth : ContDiff ℝ ∞ stepVector := by
  let F (p : WardParabolicTestPoint) := p.2.1
  let δ (p : WardParabolicTestPoint) := p.2.2.1
  let u (p : WardParabolicTestPoint) := p.2.2.2
  have hF : ContDiff ℝ ∞ F := contDiff_fst.comp contDiff_snd
  have hδ : ContDiff ℝ ∞ δ := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hu : ContDiff ℝ ∞ u := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hv : ContDiff ℝ ∞ (fun p : WardParabolicTestPoint => parabolicRemainder (δ p) (u p)) :=
    contDiff_const.prodMk ((hδ.mul hu.snd.fst).prodMk hu.snd.snd)
  exact hF.clm_apply hv

private theorem stepPoint_smooth :
    ContDiff ℝ ∞ (fun q : WardParabolicTestPoint × ℝ => stepPoint q.1 q.2) := by
  let F (p : WardParabolicTestPoint) := p.2.1
  let δ (p : WardParabolicTestPoint) := p.2.2.1
  let s (p : WardParabolicTestPoint) := p.2.2.2.1
  have hF : ContDiff ℝ ∞ F := contDiff_fst.comp contDiff_snd
  have hδ : ContDiff ℝ ∞ δ := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hs : ContDiff ℝ ∞ s := contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact ((hs.smul (hF.clm_apply contDiff_const)).comp contDiff_fst).add
    (contDiff_snd.smul ((hδ.smul stepVector_smooth).comp contDiff_fst))

/-- Taylor integral for a single frequency slice, independent of the base point. -/
def taylor (b : E → ℝ) (p : WardParabolicTestPoint) : ℝ :=
  wardParabolicTestRemainder b p.2.1 p.2.2.1 p.2.2.2

theorem taylorJets (b : I → E → ℝ) (h : Jets w (N+2) b) :
    Jets w N (fun i => taylor (b i)) := by
  let v (p : WardParabolicTestPoint × ℝ) := stepVector p.1
  let s (p : WardParabolicTestPoint × ℝ) := stepPoint p.1 p.2
  have hv : ContDiff ℝ ∞ v := stepVector_smooth.comp contDiff_fst
  have hs : ContDiff ℝ ∞ s := stepPoint_smooth
  have hd : Jets w N (fun i => secondFDeriv (b i)) := h.deriv.deriv
  have core := ((hd.pre s hs).applyTo v hv).applyTo v hv
  have scaled := core.times (fun p => 1-p.2) (contDiff_const.sub contDiff_snd)
  have eq : (fun i (p : WardParabolicTestPoint × ℝ) =>
      secondFDeriv (b i) (s p) (v p) (v p) * (1-p.2)) =
      (fun i (p : WardParabolicTestPoint × ℝ) =>
        (1-p.2) * secondFDeriv (b i) (s p) (v p) (v p)) := by
    funext i p
    exact mul_comm _ _
  rw [eq] at scaled
  exact scaled.integral

/-- One additional derivative controls the entire low-ratio trace,
including the endpoint. The integration path itself need not avoid zero. -/
theorem cyclicJets (M : I → WardParabolicTestPoint → ℝ) (h : Jets w (N+1) M) :
    Jets w N (fun i => wardParabolicLowCyclicTest (M i)) := by
  let X := WardParabolicLowTestPoint
  let chartInput (p : X) (u : NullFrequencyCoordinates) : WardParabolicTestPoint :=
    (p.1.1,p.1.2.1,p.1.2.2,u)
  let L : NullFrequencyCoordinates →L[ℝ] WardParabolicTestPoint :=
    (0 : NullFrequencyCoordinates →L[ℝ] E).prod
      ((0 : NullFrequencyCoordinates →L[ℝ] NullCoordinateMap).prod
        ((0 : NullFrequencyCoordinates →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ NullFrequencyCoordinates)))
  let u₀ (p : X) := p.2.1
  let θ (p : X) := p.2.2.1
  let ρ (p : X) := p.2.2.2
  have hu₀ : ContDiff ℝ ∞ u₀ := contDiff_fst.comp contDiff_snd
  have hθ : ContDiff ℝ ∞ θ := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hρ : ContDiff ℝ ∞ ρ := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hp (u : X → NullFrequencyCoordinates) (hu : ContDiff ℝ ∞ u) :
      ContDiff ℝ ∞ (fun p => chartInput p (u p)) :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk (contDiff_fst.snd.snd.prodMk hu))
  let Y (p : X × ℝ) : WardParabolicTestPoint := chartInput p.1 (θ p.1 + p.2 • (ρ p.1 • u₀ p.1))
  have hY : ContDiff ℝ ∞ Y :=
    ((contDiff_fst.fst.fst).prodMk ((contDiff_fst.fst.snd.fst).prodMk ((contDiff_fst.fst.snd.snd).prodMk
      ((hθ.comp contDiff_fst).add (contDiff_snd.smul ((hρ.smul hu₀).comp contDiff_fst))))))
  have hSlice (i : I) (p : X) (u : NullFrequencyCoordinates) :
      fderiv ℝ (wardParabolicTestSlice (M i) p.1) u =
        (fderiv ℝ (M i) (chartInput p u)).comp L := by
    have hF : HasFDerivAt (chartInput p) L u :=
      (hasFDerivAt_const p.1.1 u).prodMk ((hasFDerivAt_const p.1.2.1 u).prodMk
        ((hasFDerivAt_const p.1.2.2 u).prodMk (hasFDerivAt_id u)))
    exact (((h.smooth i).differentiable (by simp) (chartInput p u)).hasFDerivAt.comp u hF).fderiv
  let v (p : X × ℝ) := L (u₀ p.1)
  have hv : ContDiff ℝ ∞ v := L.contDiff.comp (hu₀.comp contDiff_fst)
  have a := (h.truncate (Nat.le_succ N)).pre (fun p => chartInput p (u₀ p)) (hp u₀ hu₀)
  have b := ((h.deriv.pre Y hY).applyTo v hv).integral
  have eq : (fun i p => M i (chartInput p (u₀ p)) - ∫ t in (0:ℝ)..1,
        fderiv ℝ (M i) (Y (p,t)) (v (p,t))) =
      (fun i => wardParabolicLowCyclicTest (M i)) := by
    funext i p
    unfold wardParabolicLowCyclicTest
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    change fderiv ℝ (M i) (Y (p,t)) (v (p,t)) =
      fderiv ℝ (wardParabolicTestSlice (M i) p.1) (θ p + t • (ρ p • u₀ p)) (u₀ p)
    rw [hSlice]
    rfl
  rw [← eq]
  exact a.sub b

/-- Every smooth positively homogeneous test, with no bound on derivatives in
a center variable and no compactness restriction on the collection of tests. -/
abbrev Test := {a : E → ℝ // ContDiffOn ℝ ∞ a {ξ | ξ ≠ 0} ∧
  (∀ t : ℝ, 0 < t → ∀ ξ, a (t • ξ) = t * a ξ) ∧ (∀ ξ, a (-ξ) = -a ξ)}

def cost (a : Test) := sphereJetWeight 103 a.val

def normalizedTest (d : ℝ) (a : Test) : WardParabolicTestPoint → ℝ :=
  taylor (fun ξ => gaugeProjectionInfrared ((4/d)*‖ξ‖) * a.val ξ)

theorem normalizedJets (d : ℝ) (hd : 0 < d) :
    Jets cost 101 (normalizedTest d) :=
  taylorJets (N := 101) _
    (sphereCutJets_weight 103 (fun a : Test => a.val) (fun i => i.property.1)
      (fun i => i.property.2.1) d hd)

theorem cyclic100 (d : ℝ) (hd : 0 < d) :
    Jets cost 100 (fun a => wardParabolicLowCyclicTest (normalizedTest d a)) :=
  cyclicJets _ (normalizedJets d hd)

theorem normalizedExact (d : ℝ) (hd : 0 < d) (a : Test) :
    EqOn (wardJointParabolicTestRemainder (fun p => a.val p.2)) (normalizedTest d a)
      (wardParabolicTestDomain d) := by
  let b (ξ : E) := gaugeProjectionInfrared ((4/d)*‖ξ‖) * a.val ξ
  have germ (y : E) (hy : d < ‖y‖) : b =ᶠ[𝓝 y] a.val := by
    filter_upwards [(isOpen_lt (f := fun _ : E => d) continuous_const continuous_norm).mem_nhds hy] with ξ hξ
    change d < ‖ξ‖ at hξ
    have h : 2 ≤ (4/d) * ‖ξ‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      linarith only [hξ,hd]
    simp only [b,gaugeProjectionInfrared_one h,one_mul]
  intro p hp
  unfold wardJointParabolicTestRemainder normalizedTest taylor wardParabolicTestRemainder
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have he : secondFDeriv b (stepPoint p t) = secondFDeriv a.val (stepPoint p t) :=
    ((germ _ (hp t ht)).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  change (1-t) * secondFDeriv a.val (stepPoint p t) (stepVector p) (stepVector p) =
    (1-t) * secondFDeriv b (stepPoint p t) (stepVector p) (stepVector p)
  rw [he]

end AnalysisFormalization.Analysis.CapProfileJets

end
