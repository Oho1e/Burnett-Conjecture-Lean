module

public import AnalysisFormalization.Analysis.AllScaleTransfer.ActualNearCapDecomposition
public import AnalysisFormalization.Analysis.AllScaleTransfer.WeightedJets
public import AnalysisFormalization.Analysis.FrozenTransport.Ward.Rates.WardAllScaleNearEndpointBudgets

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 12000000
namespace AnalysisFormalization.Analysis.CapProfileJets

open Set Metric Filter AnalysisFormalization.C02 AnalysisFormalization.A05
open AnalysisFormalization.A05.BoxFourier AnalysisFormalization.Analysis.CapFourier
open AnalysisFormalization.Analysis.LowRatio (Point)
open AnalysisFormalization.A02.FrequencySplit (E)
open AnalysisFormalization.Analysis.ProjectiveNullCaps (descendingProfile descendingProfile_range
  descendingProfile_eq_one descendingProfile_contDiff parabolicDilation parabolicDilation_contDiffOn)
open scoped ContDiff Topology

variable {I : Type} {N : ℕ} {w : I → ℝ}

/-- The one-sided bound includes the zero-ratio trace in each signed chart. -/
def EndpointBound (F : WardNearProfileInput N → ℂ) (K : Set (WardNearProfileParameters N))
    (R b e A : ℝ) : Prop :=
  ∀ p ∈ K,
    (∀ s : CapSigns, ContDiffOn ℝ 100 (signedEndpointProfile (wardNearEndpointProfile F e p) s)
      (capCorrectionAngles R ×ˢ Ico (0 : ℝ) b)) ∧
    ∀ (s : CapSigns) n, n ≤ 100 → ∀ z ∈ capCorrectionAngles R ×ˢ Ico (0 : ℝ) b,
      ‖iteratedFDerivWithin ℝ n (signedEndpointProfile (wardNearEndpointProfile F e p) s)
        (capCorrectionAngles R ×ˢ Ico (0 : ℝ) b) z‖ ≤ A

/-- All derivatives through order 100 on every shifted comparable box. -/
def ComparableBound (F : WardNearProfileInput N → ℂ) (K : Set (WardNearProfileParameters N))
    (shifts : Finset ℤ) (A : ℝ) : Prop :=
  ∀ p ∈ K,
    (∀ k ∈ shifts, ContDiffOn ℝ 100 (wardNearComparableBoxProfile F p k) (ball (0 : BoxSpace) 5)) ∧
    ∀ k ∈ shifts, ∀ n ≤ 100, ∀ z ∈ ball (0 : BoxSpace) 5,
      ‖iteratedFDeriv ℝ n (wardNearComparableBoxProfile F p k) z‖ ≤ A

private theorem slice_le {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f : P × X → ℂ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (p : P) (x : X) :
    ‖iteratedFDeriv ℝ n (fun y => f (p,y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (p,x)‖ := by
  let L : X →ₗᵢ[ℝ] P × X := ⟨(ContinuousLinearMap.inr ℝ P X).toLinearMap, by
    intro y
    simp [Prod.norm_def]⟩
  let g : P × X → ℂ := fun z => f (z + (p,0))
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  have base := L.toContinuousLinearMap.iteratedFDeriv_comp_right hg x
    (show (n : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)
  have hL : g ∘ L.toContinuousLinearMap = fun y => f (p,y) := by
    funext y
    change f ((0, y) + (p, 0)) = f (p,y)
    simp
  rw [hL] at base
  have shift : iteratedFDeriv ℝ n g (L x) = iteratedFDeriv ℝ n f (p,x) := by
    change iteratedFDeriv ℝ n (fun z => f (z + (p,0))) (0,x) = _
    rw [iteratedFDeriv_comp_add_right]
    simp
  change iteratedFDeriv ℝ n (fun y => f (p,y)) x =
    (iteratedFDeriv ℝ n g (L x)).compContinuousLinearMap (fun _ => L.toContinuousLinearMap) at base
  rw [base, shift]
  exact ContinuousMultilinearMap.norm_compContinuous_linearIsometry_le _ _

/-- One constant works simultaneously for all shifts, all compact parameters
and all test indices. -/
theorem comparableJets {F : I → WardNearProfileInput N → ℂ} (hw : ∀ i, 0 ≤ w i)
    (hF : Jets w 100 F) {K : Set (WardNearProfileParameters N)} (hK : IsCompact K)
    (shifts : Finset ℤ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ComparableBound (F i) K shifts (A * w i) := by
  let P := WardNearProfileParameters N
  let V := K ×ˢ closedBall (0 : BoxSpace) 5
  have hV : IsCompact V := hK.prod (isCompact_closedBall _ _)
  let g (k : ℤ) (x : P × BoxSpace) : WardNearProfileInput N :=
    (x.1,frequencyCoordinates ((2:ℝ)^k • firstInput x.2),frequencyCoordinates (secondInput x.2),1)
  have hFirst : ContDiff ℝ ∞ (firstInput : BoxSpace → E) := boxToPair.contDiff.fst
  have hSecond : ContDiff ℝ ∞ (secondInput : BoxSpace → E) := boxToPair.contDiff.snd
  have hg (k : ℤ) : ContDiff ℝ ∞ (g k) :=
    contDiff_fst.prodMk ((frequencyCoordinates.contDiff.comp
      ((contDiff_const (c := (2:ℝ)^k)).smul (hFirst.comp contDiff_snd))).prodMk
      ((frequencyCoordinates.contDiff.comp (hSecond.comp contDiff_snd)).prodMk
        (contDiff_const (c := (1:ℝ)))))
  have J (k : ℤ) := hF.pre (g k) (hg k)
  choose A hA hB using fun k : ↑shifts => (J k).bound V hV
  classical
  refine ⟨∑ k, A k, Finset.sum_nonneg (fun k _ => hA k), ?_⟩
  intro i p hp
  constructor
  · intro k _
    have hs : ContDiff ℝ ∞ (wardNearComparableBoxProfile (F i) p k) :=
      ((J k).smooth i).comp ((contDiff_const (c := p)).prodMk contDiff_id)
    exact (hs.of_le (by decide : (100 : WithTop ℕ∞) ≤ ∞)).contDiffOn
  · intro k hk n hn z hz
    let j : ↑shifts := ⟨k,hk⟩
    exact (slice_le ((J k).smooth i) n p z).trans
      ((hB j i (p,z) ⟨hp,ball_subset_closedBall hz⟩ n hn).trans
        (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun l _ => hA l) (Finset.mem_univ j)) (hw i)))

private theorem radial_pos {e : ℝ} (he : 0 < e) (x : E) :
    0 < ‖x‖^2+e^2*descendingProfile (e^2/4) (e^2) (‖x‖^2) := by
  by_cases hx : x = 0
  · have hs : e^2/4 < e^2 := by nlinarith only [sq_pos_of_pos he]
    have h : descendingProfile (e^2/4) (e^2) 0 = 1 := descendingProfile_eq_one hs (by positivity)
    simpa only [hx,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),h,mul_one,zero_add]
      using sq_pos_of_pos he
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hx))
      (mul_nonneg (sq_nonneg e) (descendingProfile_range _ _ _).1)

private theorem endpointInput_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {e : ℝ} (he : 0 < e) (p : X → WardNearProfileParameters N) (u v : X → E) (ρ : X → ℝ)
    (hp : ContDiff ℝ ∞ p) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (fun x => wardNearEndpointInput e (p x) (u x) (v x) (ρ x)) := by
  have hNorm : ContDiff ℝ ∞ (fun x : E => ‖x‖^2) := contDiff_id.norm_sq ℝ
  have hrad : ContDiff ℝ ∞ (wardNearProfileRadialLength e) :=
    (hNorm.add (contDiff_const.mul ((descendingProfile_contDiff _ _).comp hNorm))).sqrt
      (fun x => (radial_pos he x).ne')
  let A (x : X) (y : E) := (p x).1.2.1 (parabolicDilation (p x).1.2.2 (frequencyCoordinates y))
  have rad (s : X → E) (hs : ContDiff ℝ ∞ s) :
      ContDiff ℝ ∞ (fun x => wardNearProfileRadialLength e (A x (s x))) := by
    have h : ContDiff ℝ ∞ (fun x => A x (s x)) :=
      hp.fst.snd.fst.clm_apply (contDiffOn_univ.mp
        (parabolicDilation_contDiffOn hp.fst.snd.snd.contDiffOn
          (frequencyCoordinates.contDiff.comp hs).contDiffOn))
    exact hrad.comp h
  have pos : ∀ x, wardNearProfileRadialLength e (A x (u x)) ≠ 0 :=
    fun x => (Real.sqrt_pos.2 (radial_pos he (A x (u x)))).ne'
  exact hp.prodMk ((frequencyCoordinates.contDiff.comp hu).prodMk
    ((frequencyCoordinates.contDiff.comp hv).prodMk ((hρ.mul (rad v hv)).div (rad u hu) pos)))

private theorem lift_extension (s : Bool) {R : ℝ} (hR : R < 1) :
    ∃ g : EndpointAngle → E, ContDiff ℝ ∞ g ∧ EqOn (signedChartLift s) g (ball 0 R) := by
  let U := ball (0 : EndpointAngle) 1
  let Q := closedBall (0 : EndpointAngle) R
  have hU : IsOpen U := isOpen_ball
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have huv : Q ⊆ U := closedBall_subset_ball hR
  have lift : ContDiffOn ℝ ∞ (signedChartLift s) U := by
    have hd : ContDiffOn ℝ ∞ (fun u : EndpointAngle => 1-‖u‖^2) U :=
      contDiffOn_const.sub (contDiffOn_id.norm_sq ℝ)
    have root := hd.sqrt (fun u hu => by
      have hn := mem_ball_zero_iff.mp hu
      have hs := (sq_lt_sq₀ (norm_nonneg u) zero_le_one).mpr hn
      exact ne_of_gt (by linarith only [hs]))
    apply contDiffOn_euclidean.mpr
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · cases s
      · exact root.neg
      · exact root
    · exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn
  obtain ⟨χ,hχ,_,supp,one,_,_⟩ := exists_wardCompactProfile_extension hU hQ huv
    (fun _ => (0:ℂ)) contDiffOn_const
  refine ⟨fun x => χ x • signedChartLift s x,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (lift.contDiffAt (hU.mem_nhds hx))
    · have outside : x ∉ tsupport χ := fun h => hx (supp h)
      apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp outside] with y hy
      change χ y = 0 at hy
      rw [hy,zero_smul]
  · intro x hx
    simp only [one x (ball_subset_closedBall hx),one_smul]

/-- Uniform bounds for all signed endpoint charts. The common coordinate
extension acts before the weighted test is applied. -/
theorem endpointJets {F : I → WardNearProfileInput N → ℂ} (hw : ∀ i, 0 ≤ w i)
    (hF : Jets w 100 F) {K : Set (WardNearProfileParameters N)} (hK : IsCompact K)
    (R b e : ℝ) (hR : R < 1) (he : 0 < e) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i, EndpointBound (F i) K R b e (A * w i) := by
  let P := WardNearProfileParameters N
  let Q : Set (P × Point) := K ×ˢ
    ((closedBall (0 : EndpointAngle) R ×ˢ closedBall (0 : EndpointAngle) R) ×ˢ Icc (0 : ℝ) b)
  let D := capCorrectionAngles R ×ˢ Ico (0 : ℝ) b
  have hDiff : UniqueDiffOn ℝ D :=
    (isOpen_ball.prod isOpen_ball).uniqueDiffOn.prod (uniqueDiffOn_Ico 0 b)
  have hQ : IsCompact Q :=
    hK.prod (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod isCompact_Icc)
  have hD (p : P) (hp : p ∈ K) (z : Point) (hz : z ∈ D) : (p,z) ∈ Q :=
    ⟨hp,⟨ball_subset_closedBall hz.1.1,ball_subset_closedBall hz.1.2⟩,⟨hz.2.1,hz.2.2.le⟩⟩
  have hBounds (s : CapSigns) : ∃ A : ℝ, 0 ≤ A ∧ ∀ i p, p ∈ K →
      ContDiffOn ℝ 100 (signedEndpointProfile (wardNearEndpointProfile (F i) e p) s) D ∧
      ∀ n ≤ 100, ∀ z ∈ D,
        ‖iteratedFDerivWithin ℝ n (signedEndpointProfile (wardNearEndpointProfile (F i) e p) s)
          D z‖ ≤ A * w i := by
    obtain ⟨u,hu,huEq⟩ := lift_extension s.1 hR
    obtain ⟨v,hv,hvEq⟩ := lift_extension s.2 hR
    let g (x : P × Point) := wardNearEndpointInput e x.1 (u x.2.1.1) (v x.2.1.2) x.2.2
    have hg : ContDiff ℝ ∞ g :=
      endpointInput_smooth (X := P × Point) (N := N) he Prod.fst
        (fun x => u x.2.1.1) (fun x => v x.2.1.2)
        (fun x => x.2.2) contDiff_fst (hu.comp contDiff_snd.fst.fst)
          (hv.comp contDiff_snd.fst.snd) contDiff_snd.snd
    have J := hF.pre g hg
    obtain ⟨A,hA,hJets⟩ := J.bound Q hQ
    refine ⟨A,hA,?_⟩
    intro i p hp
    have hs : ContDiff ℝ ∞ (fun z => F i (g (p,z))) :=
      (J.smooth i).comp ((contDiff_const (c := p)).prodMk contDiff_id)
    have hEqual : EqOn (signedEndpointProfile (wardNearEndpointProfile (F i) e p) s)
        (fun z => F i (g (p,z))) D := by
      intro z hz
      simp only [signedEndpointProfile, wardNearEndpointProfile, g, huEq hz.1.1, hvEq hz.1.2]
    refine ⟨(hs.of_le (by decide : (100 : WithTop ℕ∞) ≤ ∞)).contDiffOn.congr hEqual,?_⟩
    intro n hn z hz
    rw [iteratedFDerivWithin_congr hEqual hz n,iteratedFDerivWithin_eq_iteratedFDeriv hDiff
      (hs.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hz]
    exact (slice_le (J.smooth i) n p z).trans (hJets i (p,z) (hD p hp z hz) n hn)
  classical
  choose A hA hJets using hBounds
  refine ⟨∑ s, A s, Finset.sum_nonneg (fun s _ => hA s), ?_⟩
  intro i p hp
  refine ⟨fun s => (hJets s i p hp).1,?_⟩
  intro s n hn z hz
  exact ((hJets s i p hp).2 n hn z hz).trans
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun t _ => hA t) (Finset.mem_univ s)) (hw i))

end AnalysisFormalization.Analysis.CapProfileJets

end

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
namespace AnalysisFormalization.Analysis.CapProfileJets

open Set AnalysisFormalization.C02 AnalysisFormalization.Analysis.CapFourier
open AnalysisFormalization.A02.FrequencySplit (Joint)
open scoped ContDiff

variable {I : Type} {N : ℕ} {w : I → ℝ}

/-- At ratio zero, the radial coordinate of the endpoint input vanishes.
This avoids any need for a compactness assumption on the two raw directions. -/
private theorem endpointTrace_smooth {F : WardNearProfileInput N → ℂ} (hF : ContDiff ℝ ∞ F)
    (e : ℝ) (p : WardNearProfileParameters N) :
    ContDiff ℝ ∞ (fun x : Joint => wardNearEndpointProfile F e p x.1 x.2 0) := by
  have hg : ContDiff ℝ ∞ (fun x : Joint =>
      (p, frequencyCoordinates x.1, frequencyCoordinates x.2, (0 : ℝ))) :=
    contDiff_const.prodMk ((frequencyCoordinates.contDiff.comp contDiff_fst).prodMk
      ((frequencyCoordinates.contDiff.comp contDiff_snd).prodMk contDiff_const))
  simpa only [wardNearEndpointProfile, wardNearEndpointInput, zero_mul, zero_div, Function.comp_def]
    using hF.comp hg

/-- The common support gives a global bound for the actual zero-ratio trace.
The positive length parameter is retained to match the other endpoint estimates. -/
theorem endpointTrace {F : I → WardNearProfileInput N → ℂ}
    (hw : ∀ i, 0 ≤ w i) (hF : Jets w 100 F)
    (hc : ∃ T, IsCompact T ∧ ∀ i, tsupport (F i) ⊆ T) (e : ℝ) (_he : 0 < e) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i (p : WardNearProfileParameters N),
      Measurable (fun x : Joint => wardNearEndpointProfile (F i) e p x.1 x.2 0) ∧
      ∀ x : Joint, ‖wardNearEndpointProfile (F i) e p x.1 x.2 0‖ ≤ B * w i := by
  obtain ⟨T,hT,hsupp⟩ := hc
  obtain ⟨B,hB,hbound⟩ := hF.bound T hT
  refine ⟨B,hB,?_⟩
  intro i p
  refine ⟨(endpointTrace_smooth (hF.smooth i) e p).continuous.measurable,?_⟩
  intro x
  let z := wardNearEndpointInput e p x.1 x.2 0
  change ‖F i z‖ ≤ B * w i
  by_cases hz : z ∈ T
  · simpa only [norm_iteratedFDeriv_zero] using hbound i z hz 0 (by decide)
  · have hzero : z ∉ tsupport (F i) := fun h => hz (hsupp i h)
    rw [image_eq_zero_of_notMem_tsupport hzero, norm_zero]
    exact mul_nonneg hB (hw i)

end AnalysisFormalization.Analysis.CapProfileJets

end

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 3000000
namespace AnalysisFormalization.Analysis.CapProfileJets

open Set Metric MeasureTheory
open AnalysisFormalization.RicciSymbol AnalysisFormalization.Analysis.TransportWardSymbol
open AnalysisFormalization.A05 AnalysisFormalization.A05.BoxFourier AnalysisFormalization.C02
open AnalysisFormalization.Analysis.ProjectiveNullCaps hiding Index
open AnalysisFormalization.Analysis.CapFourier
open AnalysisFormalization.A02.FrequencySplit (E Joint)
open scoped ContDiff ENNReal

/-- The endpoint and comparable profiles both carry the same budget through order 100. -/
def Profiles100 {m : Form} {δ η inn out enlarged D : ℝ} (hδ : δ ≠ 0)
    (S : SmoothThinConeCaps m δ η inn out enlarged D)
    (chart : ∀ γ : ↑S.centers, NullCapChart m γ)
    (ϑ : ℝ → ℝ) (κ R b A : ℝ) (N : ℕ) (sym : WardNearEntries → Joint → ℂ) : Prop :=
  ∀ (γ : ↑S.centers) (j : WardNearEntries),
    let a := capFrequencyEquiv (chart γ) hδ
    let K := tsupport (enlargedCapMultiplier m δ η out enlarged γ)
    let μ := ((δ^2)⁻¹ • capLocalizedNearSymbol S (sym j) γ : Joint → ℂ)
    let bases : Fin 3 → Joint → ℂ := ![μ,μ ∘ radianCycle.symm,μ ∘ radianCycle]
    let low (i : Fin 3) := radianFourBranchSymbol ϑ κ (bases i) 0 ∘ pairedFrequencyEquiv a
    let comparable := radianFourBranchSymbol ϑ κ μ 3 ∘ pairedFrequencyEquiv a
    let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
    (∃ (M : Fin 3 → E → E → ℝ → ℂ) (B₀ : ℝ),
      (∀ i, Measurable (fun p : Joint => M i p.1 p.2 0)) ∧
      (∀ i (p : Joint), ‖M i p.1 p.2 0‖ ≤ B₀) ∧
      (∀ i s, ContDiffOn ℝ 100 (signedEndpointProfile (M i) s) (capCorrectionAngles R ×ˢ Ico (0 : ℝ) b)) ∧
      (∀ i s n, n ≤ 100 → ∀ z ∈ capCorrectionAngles R ×ˢ Ico (0 : ℝ) b,
        ‖iteratedFDerivWithin ℝ n (signedEndpointProfile (M i) s)
          (capCorrectionAngles R ×ˢ Ico (0 : ℝ) b) z‖ ≤ A) ∧
      ∀ (i : Fin 3) (p : Joint), a p.1 ∈ K → a p.2 ∈ K → a (-(p.1+p.2)) ∈ K →
        ‖a p.1‖/‖a p.2‖ ∈ Ioo (0 : ℝ) b →
        low i p = M i (endpointDirection p.1) (endpointDirection p.2) (‖a p.1‖/‖a p.2‖)) ∧
    (∃ F : ℤ → BoxSpace → ℂ,
      (∀ k ∈ I, ContDiffOn ℝ 100 (F k) (ball (0 : BoxSpace) 5)) ∧
      (∀ k ∈ I, ∀ n ≤ 100, ∀ z ∈ ball (0 : BoxSpace) 5, ‖iteratedFDeriv ℝ n (F k) z‖ ≤ A) ∧
      ∀ k ∈ I, ∀ ζ υ : E, endpointHighProfile ζ ≠ 0 → endpointHighProfile υ ≠ 0 →
        F k (joinedInputs ζ υ) = comparable ((2 : ℝ)^k • ζ,υ))

end AnalysisFormalization.Analysis.CapProfileJets

end
