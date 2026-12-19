module

public import AnalysisFormalization.Analysis.AllScaleTransfer.ParabolicChartBounds
public import AnalysisFormalization.Analysis.AllScaleTransfer.SphereCutoffJets
public import AnalysisFormalization.Analysis.FrozenTransport.Ward.Rates.WardAllScaleNearComparableProfileBinding
public import AnalysisFormalization.Analysis.FrozenTransport.Ward.Rates.WardAllScaleNearLowProfileBinding

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8600
set_option maxHeartbeats 600000
namespace AnalysisFormalization.Analysis.CapProfileJets
open AnalysisFormalization.C02

open Set Metric AnalysisFormalization.RicciSymbol AnalysisFormalization.Analysis.ProjectiveNullCaps
open AnalysisFormalization.Analysis.TransportWardSymbol
open AnalysisFormalization.A02.FrequencySplit (E Joint)
open AnalysisFormalization.Microlocal.PhysicalDensity (OrderedPair)
open scoped ContDiff Matrix.Norms.Elementwise

private theorem oneCyclic (p : WardParabolicLowTestPoint) :
    wardParabolicLowCyclicTest (fun _ => 1) p = 1 := by
  have eq : wardParabolicTestSlice (fun _ => 1) p.1 = fun _ => 1 := rfl
  simp [wardParabolicLowCyclicTest, eq]

private theorem coreFactor (G : E → Mat) (W : E → E → OrderedPair → OrderedPair → ℝ)
    (M : WardParabolicTestPoint → ℝ) (tube inn out : ℝ) (k j l : OrderedPair)
    (p : WardParabolicLowTestPoint) :
    wardParabolicLowScreenedCore G W M tube inn out k j l p =
      (wardParabolicLowCyclicTest M p : ℂ) *
      wardParabolicLowScreenedCore G W (fun _ => 1) tube inn out k j l p := by
  simp only [wardParabolicLowScreenedCore, oneCyclic, Complex.ofReal_one, one_mul, mul_assoc]

private theorem pivot (a b c d : ℂ) : a * (b * c) * d = b * (a * c * d) := by
  rw [mul_left_comm a b, mul_assoc b]

private theorem profileFactor {N : ℕ} (G : E → Mat)
    (W : E → E → OrderedPair → OrderedPair → ℝ) (M : WardParabolicTestPoint → ℝ)
    (ϑ : ℝ → ℝ) (κ tube thinIn thinOut capIn capOut : ℝ) (comparable : Bool) (s : Fin 3)
    (j : WardNearEntries) (x : WardNearProfileInput N) :
    wardParabolicNearProfile G W M ϑ κ tube thinIn thinOut capIn capOut comparable s j x =
      (wardParabolicLowCyclicTest M (wardNearProfileCorePoint x) : ℂ) *
      wardParabolicNearProfile G W (fun _ => 1) ϑ κ tube thinIn thinOut capIn capOut comparable s j x := by
  simp only [wardParabolicNearProfile, coreFactor G W M]
  exact pivot _ _ _ _

/-- One common smooth compact window, independent of the angular test. -/
theorem compactJets {N : ℕ} (K V : Set E)
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (G : E → Mat) (hG : ContDiffOn ℝ ∞ G V) (hND : ∀ x ∈ V, Matrix.det (G x) ≠ 0)
    (W : E → E → OrderedPair → OrderedPair → ℝ)
    (hW : ∀ k j, ContDiffOn ℝ ∞ (fun p : Joint => W p.1 p.2 k j) (V ×ˢ {u : E | u ≠ 0}))
    (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ)
    (κ tube thinIn thinOut capIn capOut B Rv R ρMax s₀ b : ℝ)
    (hκ : κ ≠ 0) (hTube : tube ≠ 0) (hB : 0 ≤ B) (hs₀ : 0 < s₀) (hb : B*b < s₀) (hb' : 0 < b)
    (comparable : Bool) (s : Fin 3) (j : WardNearEntries) :
    let T := wardNearProfileCompact N K B Rv R ρMax s₀
    let U := wardParabolicNearProfileDomain N V tube b s
    let f (a : Test) := wardParabolicNearProfile G W (normalizedTest b a) ϑ κ tube thinIn thinOut capIn capOut comparable s j
    ∃ F : Test → WardNearProfileInput N → ℂ,
      Jets cost 100 F ∧ (∃ P, IsCompact P ∧ ∀ a, tsupport (F a) ⊆ P) ∧
      ∀ a (x : WardNearProfileInput N) (g : ℂ), (g ≠ 0 → x ∈ T) → (x ∈ U → f a x = g) → F a x = g := by
  intro T U f
  have hT : IsCompact T := wardNearProfileCompact_isCompact N hK B Rv R ρMax s₀
  have hU : IsOpen U := wardParabolicNearProfileDomain_open hV N tube b s
  have hTU : T ⊆ U := wardNearProfileCompact_subset_domain N hKV B Rv R ρMax s₀ tube b hB hs₀ hTube hb s
  let base : WardNearProfileInput N → ℂ :=
    wardParabolicNearProfile G W (fun _ => 1) ϑ κ tube thinIn thinOut capIn capOut comparable s j
  have hf : ContDiffOn ℝ ∞ base U := wardParabolicNearProfile_contDiffOn V G hG hND W hW
    (fun _ => 1) contDiff_const ϑ hϑ κ tube thinIn thinOut capIn capOut b hκ hTube comparable s j
  obtain ⟨χ,_,_,hSupp,hχ,hSmooth,hCompact⟩ := exists_wardCompactProfile_extension hU hT hTU base hf
  let w₀ (x : WardNearProfileInput N) := (χ x : ℂ)*base x
  let F (a : Test) (x : WardNearProfileInput N) :=
    (wardParabolicLowCyclicTest (normalizedTest b a) (wardNearProfileCorePoint x) : ℂ) * w₀ x
  have pull : ContDiff ℝ ∞ (wardNearProfileCorePoint (N:=N)) :=
    contDiff_fst.fst.prodMk contDiff_snd
  have hj : Jets cost 100 F :=
    (((cyclic100 b hb').pre _ pull).post Complex.ofRealCLM).times w₀ hSmooth
  refine ⟨F, hj, ⟨tsupport w₀, hCompact, fun a => tsupport_mul_subset_right⟩, ?_⟩
  intro a x g hg hLocal
  have val : F a x = (χ x : ℂ) * f a x := by
    dsimp only [F, w₀, f, base]
    rw [profileFactor G W (normalizedTest b a)]
    exact mul_left_comm _ _ _
  rw [val]
  by_cases hn : g = 0
  · by_cases hx : x ∈ U
    · rw [hLocal hx,hn,mul_zero]
    · have hχ₀ : χ x = 0 := by
        by_contra he
        exact hx (hSupp (subset_tsupport _ he))
      rw [hχ₀,Complex.ofReal_zero,zero_mul,hn]
  · have hx := hg hn
    rw [hχ x hx,Complex.ofReal_one,one_mul,hLocal (hTU hx)]

end AnalysisFormalization.Analysis.CapProfileJets

end

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10200
set_option maxHeartbeats 18000000
namespace AnalysisFormalization.Analysis.CapProfileJets
open AnalysisFormalization.C02

open Set Metric MeasureTheory
open AnalysisFormalization.RicciSymbol AnalysisFormalization.Analysis.TransportWardSymbol AnalysisFormalization.A05 AnalysisFormalization.A05.BoxFourier
open AnalysisFormalization.A02.FrequencySplit (E Joint)
open AnalysisFormalization.Analysis.ProjectiveNullCaps hiding Index
open AnalysisFormalization.Analysis.CapFourier
open AnalysisFormalization.Microlocal.PhysicalDensity (OrderedPair)
open scoped ContDiff Matrix.Norms.Elementwise

/-- The endpoint trace on the whole ambient space also satisfies the same bound. -/
def TraceProfiles100 {m : Form} {δ η inn out enlarged D : ℝ} (hδ : δ ≠ 0)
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
    (∃ (M : Fin 3 → E → E → ℝ → ℂ),
      (∀ i, Measurable (fun p : Joint => M i p.1 p.2 0)) ∧
      (∀ i (p : Joint), ‖M i p.1 p.2 0‖ ≤ A) ∧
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

variable {m : Form} {δ η inn out enlarged D : ℝ} {hδ : δ ≠ 0}
    {S : SmoothThinConeCaps m δ η inn out enlarged D}
    {chart : ∀ γ : ↑S.centers, NullCapChart m γ}
    {ϑ : ℝ → ℝ} {κ R b A A' : ℝ} {N : ℕ} {sym : WardNearEntries → Joint → ℂ}

theorem TraceProfiles100.profiles (h : TraceProfiles100 hδ S chart ϑ κ R b A N sym) :
    Profiles100 hδ S chart ϑ κ R b A N sym := by
  intro γ j
  obtain ⟨⟨M, proof⟩, other⟩ := h γ j
  exact ⟨⟨M, A, proof⟩, other⟩

/-- One bound, chosen before the test, center, aperture, cap chart and entry.
Both the endpoint including ratio zero and every finite comparable shift
carry 100 derivatives, with linear dependence on the spherical jet supremum. -/
theorem nearAngular103 (K V : Set E) (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (G : E → Mat) (hG : ContDiffOn ℝ ∞ G V) (hND : ∀ c ∈ V, Matrix.det (G c) ≠ 0)
    (wi wo : ℝ) (hm : ∀ c ∈ K, WideScreenFrequencySmooth wi wo (inverseMatrix (G c)))
    (W : E → E → OrderedPair → OrderedPair → ℝ)
    (hW : ∀ k j, ContDiffOn ℝ ∞ (fun p : Joint => W p.1 p.2 k j) (V ×ˢ {u : E | u ≠ 0}))
    (hWide : ∀ c (hc : c ∈ K) ξ k j, W c ξ k j =
      (wideScreenAngular wi wo (inverseMatrix (G c)) (hm c hc)).matrix ξ k j)
    (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ)
    (hCut : ∀ t : ℝ, 1 ≤ t → ϑ t = 0) (hFlat : ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → ϑ t = 1)
    (B tube κ ti thinOut ci co ce R b : ℝ)
    (hB : 0 < B) (hTube : 0 < tube) (hκ : 0 < κ) (hκsmall : κ < 1/16)
    (hti : 0 ≤ ti) (hThin : ti < thinOut) (hCo : 0 ≤ co) (hCe : co < ce) (hR : R < 1) (N : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ τ : Test, ∀ c (hc : c ∈ K) δ (hδ : δ ∈ Ioc (0 : ℝ) 1), 4*B*(5*δ) ≤ 1 →
      ∀ (D : ℝ) (S : SmoothThinConeCaps (inverseMatrix (G c)) δ (tube*δ^2) ci co ce D)
        (chart : ∀ γ : ↑S.centers, NullCapChart (inverseMatrix (G c)) γ),
      (∀ γ, ‖(chart γ).toFrequency.toContinuousLinearMap‖ ≤ B) →
      (∀ γ, ‖(chart γ).toFrequency.symm.toContinuousLinearMap‖ ≤ B) →
      let hη : 0 < tube*δ^2 := mul_pos hTube (pow_pos hδ.1 _)
      let sym := wardNearGradientSymbol (G c) τ.val ϑ κ δ wi wo (hm c hc) hη ti thinOut
      (∀ (j : WardNearEntries) (y : Joint), sym j y ≠ 0 →
        ∀ γ : ↑S.centers, capMultiplier S.centers (inverseMatrix (G c)) δ (tube*δ^2) ci co γ y.1 ≠ 0 →
          enlargedCapMultiplier (inverseMatrix (G c)) δ (tube*δ^2) co ce γ y.1 = 1 ∧
          enlargedCapMultiplier (inverseMatrix (G c)) δ (tube*δ^2) co ce γ y.2 = 1 ∧
          enlargedCapMultiplier (inverseMatrix (G c)) δ (tube*δ^2) co ce γ (-(y.1+y.2)) = 1) →
      TraceProfiles100 hδ.1.ne' S chart ϑ κ R b (A * cost τ) N sym := by
  classical
  obtain ⟨α,hα,_,hAxis⟩ := exists_enlarged_cap_support_axial_margin B tube co ce hB hTube hCo hCe
  let L := α/B
  let U := B*(‖frequencyCoordinates.toContinuousLinearMap‖+1)
  have hL : 0 < L := div_pos hα hB
  have hU : 0 < U := by dsimp [U]; positivity
  let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let T : ℝ := 2+(∑ k ∈ I, 2*(2 : ℝ)^k)
  have hT : 1 ≤ T := by
    have h : 0 ≤ ∑ k ∈ I, 2*(2 : ℝ)^k := Finset.sum_nonneg (fun _ _ => by positivity)
    dsimp only [T]
    linarith only [h]
  let Rbig := ‖frequencyCoordinates.toContinuousLinearMap‖*T
  have hRbig : ‖frequencyCoordinates.toContinuousLinearMap‖ ≤ Rbig :=
    le_mul_of_one_le_right (norm_nonneg _) hT
  let ρMax := max 1 (b*U/L)
  let s₀ := min (min α (α*(L/(2*U)))) (min (α/2) (α*(κ*L/(4*U))))
  have hs₀ : 0 < s₀ := lt_min (lt_min hα (by positivity))
    (lt_min (half_pos hα) (by positivity))
  have hs₀α : s₀ ≤ α := (min_le_left _ _).trans (min_le_left _ _)
  have hs₀L : s₀ ≤ α*(L/(2*U)) := (min_le_left _ _).trans (min_le_right _ _)
  have hs₀C : s₀ ≤ min (α/2) (α*(κ*L/(4*U))) := min_le_right _ _
  let d₀ := s₀/(2*(B+1))
  have hd₀ : 0 < d₀ := div_pos hs₀ (by positivity)
  have hD₀ : B*d₀ < s₀ := by
    dsimp only [d₀]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < 2*(B+1))).mpr
    nlinarith only [mul_pos hB hs₀,hs₀]
  have nonneg : ∀ τ : Test, 0 ≤ cost τ := fun τ => sphereJetWeight_nonneg 103 τ.val
  let Ncap : ℕ := 33^4
  let Rv := max 1 (max B (max (16*B^2) ((16*B)^2*B)))
  let P := wardNearParameterCompact Ncap K B Rv
  have hP : IsCompact P := wardNearParameterCompact_isCompact Ncap hK B Rv
  choose Flo hLo hLoSupp hLoExact using (fun k : Fin 3 × WardNearEntries =>
    compactJets (N := Ncap) K V hK hV hKV G hG hND W hW ϑ hϑ
      κ tube ti thinOut ci co B Rv Rbig ρMax s₀ d₀ hκ.ne' hTube.ne' hB.le hs₀ hD₀ hd₀ false
      (wardNearRotateCap k.1) (wardNearRotateEntries k.1 k.2))
  choose Fco hCoSmooth _hCoSupp hCoExact using (fun j : WardNearEntries =>
    compactJets (N := Ncap) K V hK hV hKV G hG hND W hW ϑ hϑ
      κ tube ti thinOut ci co B Rv Rbig ρMax s₀ d₀ hκ.ne' hTube.ne' hB.le hs₀ hD₀ hd₀ true 0 j)
  choose Ao hAo hLoJets using (fun k : Fin 3 × WardNearEntries =>
    endpointJets nonneg (hLo k) hP R b L hR hL)
  choose Blo hBlo hTrace using (fun k : Fin 3 × WardNearEntries =>
    endpointTrace nonneg (hLo k) (hLoSupp k) L hL)
  choose Aco hAco hCoJets using (fun j : WardNearEntries =>
    comparableJets nonneg (hCoSmooth j) hP I)
  let Alo (k : Fin 3 × WardNearEntries) := Ao k + Blo k
  have hAlo (k) : 0 ≤ Alo k := add_nonneg (hAo k) (hBlo k)
  let A := (∑ k, Alo k)+(∑ j, Aco j)
  have hAs₁ : 0 ≤ ∑ k, Alo k := Finset.sum_nonneg (fun k _ => hAlo k)
  have hAs₂ : 0 ≤ ∑ j, Aco j := Finset.sum_nonneg (fun j _ => hAco j)
  have leA₁ (k : Fin 3 × WardNearEntries) : Alo k ≤ A :=
    (Finset.single_le_sum (fun j _ => hAlo j) (Finset.mem_univ k)).trans (le_add_of_nonneg_right hAs₂)
  have leA₂ (j : WardNearEntries) : Aco j ≤ A :=
    (Finset.single_le_sum (fun j' _ => hAco j') (Finset.mem_univ j)).trans (le_add_of_nonneg_left hAs₁)
  refine ⟨A,add_nonneg hAs₁ hAs₂,?_⟩
  intro τ
  have hwτ := nonneg τ
  let a : Joint → ℝ := fun p => τ.val p.2
  have ha : ContDiffOn ℝ ∞ a {p : Joint | p.2 ≠ 0} :=
    τ.property.1.comp contDiff_snd.contDiffOn (fun _ h => h)
  let M := normalizedTest d₀ τ
  have hM : ContDiff ℝ ∞ M := (normalizedJets d₀ hd₀).smooth τ
  have hMExact := normalizedExact d₀ hd₀ τ
  intro c hc δ hδ hSmall D S chart hF hI hη sym hSupport γ j aCap Kcap μ bases low comparable I'
  let F := chart γ
  have hw : ‖(γ : E)‖ = 1 := (S.centers_null γ.property).1
  have hSmall' : 4*B*(4*δ) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (by linarith only [hδ.1] : 4*δ ≤ 5*δ) (by positivity)).trans hSmall
  obtain ⟨vCap,hvCap,hEncoded⟩ := exists_wardBaseCapProfile_exact F S.centers S.centers_null B tube ci co δ
    hB (hI γ) hw hδ.1 hSmall' S.centers_separated
  let p₀ : WardNearProfileParameters Ncap := ((c,F.toFrequency.toContinuousLinearMap,δ),vCap)
  have hParam : p₀ ∈ P := ⟨⟨hc,chart_mem_boundedNullCoordinateMaps F (hF γ) (hI γ),hδ.1.le,hδ.2⟩,hvCap⟩
  have hAx (x : E) (hx : aCap x ∈ Kcap) : α*‖x‖ ≤ |x 0| :=
    hAxis (inverseMatrix (G c)) γ F hw (hI γ) δ hδ.1 hSmall x hx
  have hLower (x : E) (hx : α*‖x‖ ≤ |(frequencyCoordinates x).1|) : L*‖x‖ ≤ ‖aCap x‖ :=
    capFrequencyEquiv_lower_on_axial_cone F hδ.1.ne' hB (hI γ) hx
  have hUpper (x : E) : ‖aCap x‖ ≤ U*‖x‖ := by
    have hb := (aCap.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (capFrequencyEquiv_opNorm_le F hδ.1 hδ.2 hB.le (hF γ)) (norm_nonneg x))
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hB.le) (norm_nonneg x))
  let Lo (k : Fin 3) := wardNearEndpointProfile (Flo (k,j) τ) L p₀
  refine ⟨⟨Lo,?_,?_,?_,?_,?_⟩,⟨wardNearComparableBoxProfile (Fco j τ) p₀,?_,?_,?_⟩⟩
  · exact fun k => (hTrace (k,j) τ p₀).1
  · exact fun k p => ((hTrace (k,j) τ p₀).2 p).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (hAo (k,j))).trans (leA₁ (k,j))) hwτ)
  · exact fun k s => (hLoJets (k,j) τ p₀ hParam).1 s
  · exact fun k s n hn z hz => ((hLoJets (k,j) τ p₀ hParam).2 s n hn z hz).trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (hBlo (k,j))).trans (leA₁ (k,j))) hwτ)
  · intro k p hp hq hr hr'
    exact wardNearLowProfileBinding K V G c (hND c (hKV hc)) a ha τ.property.2.2 τ.property.2.1 W M hM d₀ hMExact
      ϑ hCut κ hκ hκsmall tube δ ti thinOut ci co ce D wi wo hδ.1.ne' hη (hm c hc) (hWide c hc) S γ F vCap
      B Rv Rbig ρMax s₀ L α L U b hParam hEncoded hL le_rfl hα.le hU hRbig (le_max_right _ _) hs₀α hs₀L
      j k (Flo (k,j) τ) (hLoExact (k,j) τ) hAx hUpper hLower p hp hq hr hr'
  · exact (hCoJets j τ p₀ hParam).1
  · exact fun k hk n hn z hz => ((hCoJets j τ p₀ hParam).2 k hk n hn z hz).trans (mul_le_mul_of_nonneg_right (leA₂ j) hwτ)
  · intro k hk ζ υ hζ hυ
    have hζN := (endpointHighProfile_properties.2.2 ζ hζ).2.le
    have hυN := (endpointHighProfile_properties.2.2 υ hυ).2.le
    have hZpow : 0 ≤ (2:ℝ)^k := by positivity
    have hc₁ : 2*(2:ℝ)^k ≤ T := by
      have hNonneg : ∀ i ∈ I, 0 ≤ 2*(2:ℝ)^i := fun _ _ => by positivity
      have e := Finset.single_le_sum hNonneg hk
      dsimp only [T]
      linarith only [e]
    have hc₂ : 2 ≤ T := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
    have hζB : ‖frequencyCoordinates ((2:ℝ)^k • ζ)‖ ≤ Rbig := by
      apply (frequencyCoordinates.toContinuousLinearMap.le_opNorm _).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [norm_smul,Real.norm_of_nonneg hZpow]
      exact ((mul_le_mul_of_nonneg_left hζN hZpow).trans_eq (mul_comm _ _)).trans hc₁
    have hυB : ‖frequencyCoordinates υ‖ ≤ Rbig :=
      (frequencyCoordinates.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hυN.trans hc₂) (norm_nonneg _))
    have hAx' (x : E) (hx : x ∈ Kcap) :
        α*‖aCap.symm x‖ ≤ |(frequencyCoordinates (aCap.symm x)).1| := by
      rw [frequencyCoordinates_axis]
      apply hAx
      rwa [aCap.apply_symm_apply]
    exact wardNearComparableProfileBinding K V G c (hND c (hKV hc)) a ha τ.property.2.2 τ.property.2.1
      W M hM d₀ hMExact ϑ hCut hFlat κ hκ hκsmall tube δ ti thinOut ci co ce D wi wo hδ.1.ne' hη hti hThin
      (hm c hc) (hWide c hc) S γ F vCap B Rv Rbig ρMax s₀ α L U hParam hEncoded
      (le_max_left _ _) hα hL hU hs₀C j (Fco j τ) k ζ υ hυ hζB hυB (hCoExact j τ) hAx' hUpper hLower
      (fun y hy hp => hSupport j y hy γ hp)

end AnalysisFormalization.Analysis.CapProfileJets

end

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 20000000
namespace AnalysisFormalization.Analysis.CapProfileJets
open AnalysisFormalization.QuantitativeFreezing.ChartModel (sphereJetWeight)
open AnalysisFormalization.C02

open Set Metric MeasureTheory AnalysisFormalization.RicciSymbol AnalysisFormalization.Analysis.TransportWardSymbol
open AnalysisFormalization.A02.FrequencySplit (E Joint)
open AnalysisFormalization.Analysis.ProjectiveNullCaps hiding Index
open AnalysisFormalization.Analysis.CapFourier AnalysisFormalization.A05
open AnalysisFormalization.Microlocal.PhysicalDensity (OrderedPair)
open scoped ContDiff ENNReal Matrix.Norms.Elementwise

/-- Norm convention for sphere data. Only the values on the unit sphere enter. -/
def angularNorm (b : E → ℝ) := sphereJetWeight 103 (sphereExtension b)

theorem angularNorm_eq_cost (a : Test) : angularNorm a.val = cost a := by
  unfold angularNorm cost
  rw [sphereExtension_eq_of_hom a.property.2.1]

def testFromSphere (b : E → ℝ) (sm : ContDiffOn ℝ ∞ b (sphere (0:E) 1))
    (odd : ∀ ξ ∈ sphere (0:E) 1, b (-ξ) = -b ξ) : Test := by
  refine ⟨sphereExtension b, sphereExtension_smooth sm, sphereExtension_hom b, ?_⟩
  intro ξ
  by_cases h : ξ = 0
  · simp [h, sphereExtension]
  have hu : ‖ξ‖⁻¹ • ξ ∈ sphere (0:E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  simp only [sphereExtension, norm_neg, smul_neg, odd _ hu, mul_neg]

end AnalysisFormalization.Analysis.CapProfileJets

end
