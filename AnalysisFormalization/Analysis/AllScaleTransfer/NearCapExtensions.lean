module

public import AnalysisFormalization.Analysis.AllScaleTransfer.OriginalAnalyticNearLp3
public import AnalysisFormalization.Analysis.AllScaleTransfer.SphereAtlasNorms

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 1600000
namespace AnalysisFormalization.Analysis.CapProfileAtlas
open AnalysisFormalization.Analysis.CapProfileJets AnalysisFormalization.A05.BoxFourier
open AnalysisFormalization.C02

open Set Metric MeasureTheory AnalysisFormalization.RicciSymbol AnalysisFormalization.Analysis.TransportWardSymbol
open AnalysisFormalization.A02.FrequencySplit (E Joint)
open AnalysisFormalization.Analysis.ProjectiveNullCaps hiding Index
open AnalysisFormalization.Analysis.CapFourier AnalysisFormalization.A05
open AnalysisFormalization.Microlocal.PhysicalDensity (OrderedPair)
open scoped ContDiff ENNReal Matrix.Norms.Elementwise

variable {m : Form} {δ η inn out enlarged D : ℝ} {hδ : δ ≠ 0}
    {S : SmoothThinConeCaps m δ η inn out enlarged D}
    {chart : ∀ γ : ↑S.centers, NullCapChart m γ}
    {ϑ : ℝ → ℝ} {κ R b A A' : ℝ} {N : ℕ} {sym : WardNearEntries → Joint → ℂ}

theorem traceRaise (h : TraceProfiles100 hδ S chart ϑ κ R b A N sym) (le : A ≤ A') :
    TraceProfiles100 hδ S chart ϑ κ R b A' N sym := by
  intro γ j
  obtain ⟨⟨M,meas,bd,sm,bound,eq⟩,F,diff,jets,exactBox⟩ := h γ j
  exact ⟨⟨M,meas,fun i x => (bd i x).trans le,sm,
    fun i sign n hn z hz => (bound i sign n hn z hz).trans le,eq⟩,
    F,diff,fun k hk n hn z hz => (jets k hk n hn z hz).trans le,exactBox⟩

/-- Control the actual 100-jet profiles and the complete zero-ratio trace
by the ordinary eight-chart norm, with a constant chosen before the test. -/
theorem nearAtlas103 (K V : Set E) (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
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
      TraceProfiles100 hδ.1.ne' S chart ϑ κ R b (A * atlasNorm τ.val) N sym := by
  obtain ⟨A,hA,low⟩ := nearAngular103 K V hK hV hKV G hG hND wi wo hm W hW hWide
    ϑ hϑ hCut hFlat B tube κ ti thinOut ci co ce R b hB hTube hκ hκsmall hti hThin hCo hCe hR N
  obtain ⟨J,hJ,norms⟩ := atlasNorm_equiv
  refine ⟨A*J,mul_nonneg hA (zero_le_one.trans hJ),?_⟩
  intro τ c hc δ hδ small D S chart hf hi hη sym supp
  apply traceRaise (low τ c hc δ hδ small D S chart hf hi supp)
  rw [← angularNorm_eq_cost, mul_assoc A J]
  apply mul_le_mul_of_nonneg_left _ hA
  have incl : sphere (0:E) 1 ⊆ {ξ : E | ξ ≠ 0} := by
    intro x hx e
    simpa [e] using mem_sphere_zero_iff_norm.mp hx
  exact (norms τ.val (τ.property.1.mono incl)).1

end AnalysisFormalization.Analysis.CapProfileAtlas

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 10500
namespace AnalysisFormalization.Analysis.NearCapEstimates

open Set Metric MeasureTheory
open AnalysisFormalization.A05 AnalysisFormalization.C02
open AnalysisFormalization.Analysis.CapProfileJets AnalysisFormalization.Analysis.CapProfileAtlas
open AnalysisFormalization.Analysis.ProjectiveNullCaps AnalysisFormalization.Analysis.CapFourier
open AnalysisFormalization.RicciSymbol AnalysisFormalization.Analysis.TransportWardSymbol
open AnalysisFormalization.RicciSymbol.TensorFrame (LorentzFrame)
open AnalysisFormalization.A02.FrequencySplit (E Joint)
open AnalysisFormalization.Geometry.InverseField (continuousOn_matrixInverse)
open AnalysisFormalization.Microlocal.PhysicalDensity (OrderedPair)
open scoped ContDiff ENNReal Matrix.Norms.Elementwise

section Conversion

variable {m : Form} {δ η inn out enlarged D : ℝ} {hδ : δ ≠ 0}
    {S : SmoothThinConeCaps m δ η inn out enlarged D}
    {chart : ∀ γ : ↑S.centers, NullCapChart m γ}
    {ϑ : ℝ → ℝ} {κ R b A : ℝ} {N : ℕ} {sym : WardNearEntries → Joint → ℂ}

/-- Preserve all 100 orders, the three exact cyclic views and the same
physical ratio. The signed-chart estimate needs no trace budget. -/
theorem profiles100_signed (h : Profiles100 hδ S chart ϑ κ R b A N sym) (j : WardNearEntries) :
    AnalyticNearSignedCapProfiles ϑ κ b R A N hδ S chart (sym j) := by
  intro γ
  obtain ⟨⟨M,_,_,_,sm,jets,agree⟩,box⟩ := h γ j
  exact ⟨⟨M,sm,jets,agree⟩,box⟩

end Conversion

/-- The scalar estimate applied entrywise to the order-100 data.
It covers independent complex finite truncations and the full L³ form. -/
theorem capProfiles_Lp3
    (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (hRange : ∀ t ≥ 0, ‖ϑ t‖ ≤ 1)
    (hCut : ∀ t : ℝ, 1 ≤ t → ϑ t = 0) (hFlat : ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → ϑ t = 1)
    (κ b : ℝ) (hκ : 0 < κ) (hκsmall : κ < 1/16) (hb : 7*κ/4 < b)
    (windows : Fin 3 → Option AnalyticNearInfraredWindow)
    {K : Set Form} (hK : IsCompact K) (hFrame : ∀ metric ∈ K, Nonempty (LorentzFrame metric))
    (hND : ∀ metric ∈ K, Nondegenerate metric)
    (inner outer enlarged : ℝ) (hIn : 0 ≤ inner) (hIO : inner < outer) (hOE : outer < enlarged) :
    ∃ B D c₀ δ₀ : ℝ, 0 < B ∧ 0 < D ∧ 0 < c₀ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ c : ℝ, 0 < c → c ≤ c₀ →
        ∃ (R : ℝ) (N : ℕ) (Cnear : {q : ℝ // 3 < q} → ℝ),
          0 < R ∧ R < 1 ∧ (∀ q, 0 ≤ Cnear q) ∧
          ∀ metric ∈ K, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
            ∃ (hδ : δ ∈ Ioc (0 : ℝ) 1)
              (S : SmoothThinConeCaps metric δ (c*κ*δ^2) inner outer enlarged D)
              (chart : ∀ γ : ↑S.centers, NullCapChart metric γ),
              (∀ γ, ‖(chart γ).toFrequency.toContinuousLinearMap‖ ≤ B) ∧
              (∀ γ, ‖(chart γ).toFrequency.symm.toContinuousLinearMap‖ ≤ B) ∧
              ∀ (pStar : {q : ℝ // 3 < q}) (sym : WardNearEntries → Joint → ℂ) (A : ℝ),
                0 ≤ A → Profiles100 hδ.1.ne' S chart ϑ κ R b A N sym →
                ∀ j, (∀ t : ℝ, 0 < t → ∀ p ∈ nonzeroSignedTriads, sym j (t • p) = sym j p) →
                AnalyticNearAdjacentSupport metric δ (c*κ*δ^2) inner (sym j) →
                AnalyticNearFormLp3Extensions windows (sym j)
                  (Cnear pStar*A*δ^(2*(pStar.val-3)/(pStar.val-2))) := by
  obtain ⟨_,_,B,D,c₀,δ₀,_,hB,hD,hc,hδ,h1,_,near⟩ :=
    exists_analyticNear_original_allScale_Lp3_of_atlases ϑ hϑ hRange hCut hFlat
      κ b hκ hκsmall hb windows hK hFrame hND inner outer enlarged hIn hIO hOE
  refine ⟨B,D,c₀,δ₀,hB,hD,hc,hδ,h1,?_⟩
  intro c pos small
  obtain ⟨R,N,_,_,C,hR,hR1,_,_,hC,applyNear⟩ := near c pos small
  refine ⟨R,N,C,hR,hR1,hC,?_⟩
  intro m hm δ hd
  obtain ⟨δmem,S,_,chart,hf,hi,_,estimate⟩ := applyNear m hm δ hd
  refine ⟨δmem,S,chart,hf,hi,?_⟩
  intro q sym A hA profiles j hom supp
  exact estimate q (sym j) hom supp A hA (profiles100_signed profiles j)

/-- Use the actual Ward coefficients, retaining 100 orders for both branches.
The constant and aperture are independent of the sphere test, center and entry. -/
theorem actualCapLp3 (K V : Set E) (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (G : E → Mat) (hG : ContDiffOn ℝ ∞ G V) (hND : ∀ c ∈ V, Matrix.det (G c) ≠ 0)
    (hFrame : ∀ c ∈ K, Nonempty (LorentzFrame (inverseMatrix (G c))))
    (hGeoND : ∀ c ∈ K, Nondegenerate (inverseMatrix (G c)))
    (wi wo : ℝ) (hm : ∀ c ∈ K, WideScreenFrequencySmooth wi wo (inverseMatrix (G c)))
    (W : E → E → OrderedPair → OrderedPair → ℝ)
    (hW : ∀ k j, ContDiffOn ℝ ∞ (fun p : Joint => W p.1 p.2 k j) (V ×ˢ {u : E | u ≠ 0}))
    (hWide : ∀ c (hc : c ∈ K) ξ k j, W c ξ k j =
      (wideScreenAngular wi wo (inverseMatrix (G c)) (hm c hc)).matrix ξ k j)
    (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (hRange : ∀ t ≥ 0, ‖ϑ t‖ ≤ 1)
    (hCut : ∀ t : ℝ, 1 ≤ t → ϑ t = 0) (hFlat : ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 → ϑ t = 1)
    (κ ti thinOut : ℝ) (hκ : 0 < κ) (hκsmall : κ < 1/16) (hti : 0 ≤ ti) (hThin : ti < thinOut)
    (windows : Fin 3 → Option AnalyticNearInfraredWindow) :
    ∃ c₀ δ₀ : ℝ, 0 < c₀ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
    ∀ (t : ℝ) (ht : 0 < t), t ≤ c₀ →
    ∃ C : {q : ℝ // 3 < q} → ℝ, (∀ q, 0 ≤ C q) ∧
    ∀ (q : {q : ℝ // 3 < q}) (b : E → ℝ), ContDiffOn ℝ ∞ b (sphere (0:E) 1) →
      (∀ ξ ∈ sphere (0:E) 1, b (-ξ) = -b ξ) → ∀ c (hc : c ∈ K) δ (hδ : δ ∈ Ioc (0 : ℝ) δ₀),
      let hη : 0 < t*κ*δ^2 := mul_pos (mul_pos ht hκ) (pow_pos hδ.1 _)
      ∀ j : WardNearEntries, AnalyticNearFormLp3Extensions windows
        (wardNearGradientSymbol (G c) (sphereExtension b) ϑ κ δ wi wo (hm c hc) hη ti thinOut j)
        (C q * atlasNorm b * δ^(2*(q.val-3)/(q.val-2))) := by
  let g (c : E) := inverseMatrix (G c)
  let metrics := g '' K
  have continuous : ContinuousOn g K := continuousOn_matrixInverse G K (hG.continuousOn.mono hKV)
    (fun x hx => hND x (hKV hx))
  have compact : IsCompact metrics := hK.image_of_continuousOn continuous
  have frames : ∀ m ∈ metrics, Nonempty (LorentzFrame m) := by
    rintro m ⟨x,hx,rfl⟩
    exact hFrame x hx
  have nd : ∀ m ∈ metrics, Nondegenerate m := by
    rintro m ⟨x,hx,rfl⟩
    exact hGeoND x hx
  let co := thinOut + 1
  let ce := thinOut + 2
  have hto := hti.trans hThin.le
  have hio : thinOut < co := by dsimp [co]; linarith
  have hoe : co < ce := by dsimp [co,ce]; linarith
  obtain ⟨B,D,c1,d1,hB,_,hc1,hd1,hd1',caps⟩ :=
    capProfiles_Lp3 ϑ hϑ hRange hCut hFlat κ 1 hκ hκsmall (by linarith only [hκsmall])
      windows compact frames nd thinOut co ce hto hio hoe
  obtain ⟨c2,hc2,edges⟩ := exists_wardPurePhysicalNearWeight_all_edges compact frames thinOut hto
  let d := min d1 (1/(20*B))
  have hd : 0 < d := lt_min hd1 (one_div_pos.mpr (by positivity))
  refine ⟨min c1 c2,d,lt_min hc1 hc2,hd,(min_le_left _ _).trans hd1',?_⟩
  intro t ht st
  obtain ⟨R,N,C,_,hR,hC,localBounds⟩ := caps t ht (st.trans (min_le_left _ _))
  obtain ⟨A,hA,profile⟩ := nearAtlas103 K V hK hV hKV G hG hND wi wo hm W hW hWide
    ϑ hϑ hCut hFlat B (t*κ) κ ti thinOut thinOut co ce R 1 hB (mul_pos ht hκ)
    hκ hκsmall hti hThin (hto.trans hio.le) hoe hR N
  refine ⟨fun q => C q * A,fun q => mul_nonneg (hC q) hA,?_⟩
  intro q b sm odd c hc δ hδ hη j
  have met : g c ∈ metrics := mem_image_of_mem g hc
  obtain ⟨hδ',S,chart,hf,hi,estimate⟩ := localBounds (g c) met δ ⟨hδ.1,hδ.2.trans (min_le_left _ _)⟩
  have small : 4*B*(5*δ) ≤ 1 := by
    have bound : δ ≤ 1/(20*B) := hδ.2.trans (min_le_right _ _)
    have e := (le_div_iff₀ (show 0 < 20*B by positivity)).mp bound
    nlinarith only [e]
  let τ := testFromSphere b sm odd
  let sym := wardNearGradientSymbol (G c) τ.val ϑ κ δ wi wo (hm c hc) hη ti thinOut
  have same : atlasNorm τ.val = atlasNorm b := atlasNorm_congr (sphereExtension_on b)
  have support (k : WardNearEntries) (x : Joint) (hx : sym k x ≠ 0) :
      (∀ γ : ↑S.centers, capMultiplier S.centers (g c) δ (t*κ*δ^2) thinOut co γ x.1 ≠ 0 →
        enlargedCapMultiplier (g c) δ (t*κ*δ^2) co ce γ x.1 = 1 ∧
        enlargedCapMultiplier (g c) δ (t*κ*δ^2) co ce γ x.2 = 1 ∧
        enlargedCapMultiplier (g c) δ (t*κ*δ^2) co ce γ (-(x.1+x.2)) = 1) ∧
      InRelativeCone (g c) (thinOut*(t*κ*δ^2)) x.1 ∧ InRelativeCone (g c) (thinOut*(t*κ*δ^2)) x.2 ∧
      InRelativeCone (g c) (thinOut*(t*κ*δ^2)) (-(x.1+x.2)) ∧
      projectiveWedgeSq x.1 x.2 ≤ δ^2 ∧ projectiveWedgeSq x.1 (-(x.1+x.2)) ≤ δ^2 := by
    obtain ⟨hp,hq,hr,hNear,hP,hQ,hR⟩ := wardNearGradientSymbol_support (G c) (hND c (hKV hc))
      τ.val ϑ κ δ wi wo (hm c hc) hη ti thinOut hti hThin k x hx
    have e := edges (g c) met hCut hFlat hκ hκsmall hδ.1 ht (st.trans (min_le_right _ _))
      x hp hq hr hP hQ hR hNear
    refine ⟨?_,hP,hQ,hR,e.1,?_⟩
    · intro γ hCap
      exact (wardNear_capPlateaux S hη le_rfl hio.le γ hp hq hr hP hQ hR e.1 e.2.2 hCap).2
    · rw [WardAllScaleNearActualSupportSupport.wardWedge_comm]
      exact e.2.2
  have profiles : Profiles100 hδ'.1.ne' S chart ϑ κ R 1 (A * atlasNorm b) N sym := by
    rw [← same]
    exact (profile τ c hc δ hδ' small D S chart hf hi (fun k x hx => (support k x hx).1)).profiles
  rw [mul_assoc (C q) A]
  apply estimate q sym _ (mul_nonneg hA (atlasNorm_nonneg b)) profiles j
  · intro a ha p _
    exact wardNearGradientSymbol_homogeneous (G c) (hND c (hKV hc)) τ.val τ.property.2.1
      ϑ κ δ wi wo (hm c hc) hη ti thinOut j a ha p
  · exact fun x hx _ _ _ => (support j x hx).2

end AnalysisFormalization.Analysis.NearCapEstimates

end
