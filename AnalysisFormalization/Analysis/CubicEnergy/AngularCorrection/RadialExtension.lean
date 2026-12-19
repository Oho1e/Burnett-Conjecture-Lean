module

public import AnalysisFormalization.Analysis.AllScaleTransfer.OriginalAtlasRepresentatives
public import AnalysisFormalization.Analysis.CubicEnergy.AngularCorrection.LipschitzGradientCorrectionBounds

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
namespace AnalysisFormalization.Analysis.AngularCorrectionProfiles

open Set Filter Metric
open AnalysisFormalization.A02.FrequencySplit (E Joint)
open AnalysisFormalization.A05.BoxFourier (exists_compact_contDiffOn_jet_bound)
open AnalysisFormalization.A06 AnalysisFormalization.A07
open scoped ContDiff Topology

/-- The two angles vary independently of the Cartesian low variable z. -/
def angularDomain (R : ℝ) : Set (Joint × E) :=
  (ball (0:E) R ×ˢ sphere (0:E) 1) ×ˢ sphere (0:E) 1

def angularBlock (ρ : ℝ) : Set (Joint × E) :=
  (closedBall (0:E) ρ ×ˢ sphere (0:E) 1) ×ˢ sphere (0:E) 1

def angularNeighborhood (R : ℝ) : Set (Joint × E) :=
  (ball (0:E) R ×ˢ {v : E | v ≠ 0}) ×ˢ {v : E | v ≠ 0}

def angularProjection (x : Joint × E) : Joint × E :=
  ((x.1.1, roundSphereRadialNormalize x.1.2), roundSphereRadialNormalize x.2)

def angularExtension (M : Joint × E → ℂ) : Joint × E → ℂ := M ∘ angularProjection

theorem angularNeighborhood_open (R : ℝ) : IsOpen (angularNeighborhood R) :=
  (isOpen_ball.prod isOpen_ne).prod isOpen_ne

theorem angularBlock_subset {ρ R : ℝ} (h : ρ < R) :
    angularBlock ρ ⊆ angularNeighborhood R := by
  intro x hx
  exact ⟨⟨closedBall_subset_ball h hx.1.1, ne_of_mem_sphere hx.1.2 (by norm_num)⟩,
    ne_of_mem_sphere hx.2 (by norm_num)⟩

theorem angularProjection_maps (R : ℝ) :
    MapsTo angularProjection (angularNeighborhood R) (angularDomain R) := by
  intro x hx
  exact ⟨⟨hx.1.1,mem_sphere_zero_iff_norm.mpr (roundSphereRadialNormalize_norm hx.1.2)⟩,
    mem_sphere_zero_iff_norm.mpr (roundSphereRadialNormalize_norm hx.2)⟩

theorem angularExtension_smooth {R : ℝ} {M : Joint × E → ℂ}
    (sm : ContDiffOn ℝ ∞ M (angularDomain R)) :
    ContDiffOn ℝ ∞ (angularExtension M) (angularNeighborhood R) := by
  refine sm.comp (f := angularProjection) ?_ (angularProjection_maps R)
  intro x hx
  have ht : ContDiffAt ℝ ∞ (fun y : Joint × E => y.1.2) x :=
    contDiffAt_snd.comp x contDiffAt_fst
  have hw : ContDiffAt ℝ ∞ (fun y : Joint × E => y.2) x := contDiffAt_snd
  have hz : ContDiffAt ℝ ∞ (fun y : Joint × E => y.1.1) x :=
    contDiffAt_fst.comp x contDiffAt_fst
  have t := (roundSphereRadialNormalize_contDiffAt (n := ∞) (x := x.1.2) hx.1.2).comp x ht
  have w := (roundSphereRadialNormalize_contDiffAt (n := ∞) (x := x.2) hx.2).comp x hw
  exact ((hz.prodMk t).prodMk w).contDiffWithinAt

private theorem normalize_twice (v : E) :
    roundSphereRadialNormalize (roundSphereRadialNormalize v) = roundSphereRadialNormalize v := by
  by_cases hv : v = 0
  · simp [hv, roundSphereRadialNormalize]
  · exact roundSphereRadialNormalize_self
      ⟨_,mem_sphere_zero_iff_norm.mpr (roundSphereRadialNormalize_norm hv)⟩

/-- The pullback to the physical frequencies is unchanged, including the
chosen zero values of both directions. The Cartesian variable stays fixed. -/
theorem angularExtension_symbol (η χ : ℝ → ℝ) (M : Joint × E → ℂ) :
    originalRegularizedAngularSymbol η χ (angularExtension M) =
      originalRegularizedAngularSymbol η χ M := by
  funext x
  have fixed : angularProjection (normalizedHighPair x, roundSphereRadialNormalize x.1) =
      (normalizedHighPair x, roundSphereRadialNormalize x.1) := by
    change ((_,roundSphereRadialNormalize (roundSphereRadialNormalize x.2)),
      roundSphereRadialNormalize (roundSphereRadialNormalize x.1)) = _
    rw [normalize_twice,normalize_twice]
    rfl
  simp only [originalRegularizedAngularSymbol,regularizedLowCartesianSymbol,lowCartesianSymbol,
    angularExtension,Function.comp_apply,fixed]

def RadialExtensionAux.angularJetValues (ρ : ℝ) (K : ℕ) (M : Joint × E → ℂ) : Set ℝ :=
  insert 0 {r | ∃ n ≤ K, ∃ x ∈ angularBlock ρ, r = ‖iteratedFDeriv ℝ n (angularExtension M) x‖}

open RadialExtensionAux

/-- A finite-order seminorm using radial coordinates for both spheres. -/
def angularJetNorm (ρ : ℝ) (K : ℕ) (M : Joint × E → ℂ) : ℝ :=
  sSup (angularJetValues ρ K M)

theorem angularJetBounds {ρ R : ℝ} (h : ρ < R) {M : Joint × E → ℂ}
    (sm : ContDiffOn ℝ ∞ M (angularDomain R)) (K : ℕ) :
    0 ≤ angularJetNorm ρ K M ∧ ∀ n ≤ K, ∀ x ∈ angularBlock ρ,
      ‖iteratedFDeriv ℝ n (angularExtension M) x‖ ≤ angularJetNorm ρ K M := by
  have hc : IsCompact (angularBlock ρ) :=
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).prod (isCompact_sphere _ _)
  obtain ⟨C,hC,jets⟩ := exists_compact_contDiffOn_jet_bound hc (angularNeighborhood_open R)
    (angularBlock_subset h) (angularExtension_smooth sm) K
  have bd : BddAbove (angularJetValues ρ K M) := by
    refine ⟨C,?_⟩
    rintro r (rfl | ⟨n,hn,x,hx,rfl⟩)
    · exact hC
    · exact jets n hn x hx
  exact ⟨le_csSup bd (Or.inl rfl),fun n hn x hx =>
    le_csSup bd (Or.inr ⟨n,hn,x,hx,rfl⟩)⟩

/-- The seminorm is determined by sphere data alone. -/
theorem angularJetNorm_congr {ρ R : ℝ} (h : ρ < R) {M P : Joint × E → ℂ}
    (eq : EqOn M P (angularDomain R)) (K : ℕ) :
    angularJetNorm ρ K M = angularJetNorm ρ K P := by
  have jet (n : ℕ) (x : Joint × E) (hx : x ∈ angularBlock ρ) :
      iteratedFDeriv ℝ n (angularExtension M) x = iteratedFDeriv ℝ n (angularExtension P) x := by
    have ee : angularExtension M =ᶠ[𝓝 x] angularExtension P := by
      filter_upwards [(angularNeighborhood_open R).mem_nhds (angularBlock_subset h hx)]
        with y hy using eq (angularProjection_maps R hy)
    exact (ee.iteratedFDeriv ℝ n).self_of_nhds
  have values : angularJetValues ρ K M = angularJetValues ρ K P := by
    unfold angularJetValues
    congr 1
    ext r
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨n,hn,x,hx,rfl⟩
      exact ⟨n,hn,x,hx,congrArg norm (jet n x hx)⟩
    · rintro ⟨n,hn,x,hx,rfl⟩
      exact ⟨n,hn,x,hx,congrArg norm (jet n x hx).symm⟩
  exact congrArg sSup values

end AnalysisFormalization.Analysis.AngularCorrectionProfiles

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
namespace AnalysisFormalization.Analysis.AngularCorrectionProfiles

open Set Metric Filter MeasureTheory
open AnalysisFormalization.A02.FrequencySplit (E Joint)
open AnalysisFormalization.A05 (ae_nonzeroSignedTriads)
open AnalysisFormalization.A05.BoxFourier (exists_fixed_annular_cutoff)
open AnalysisFormalization.A06 AnalysisFormalization.A07 AnalysisFormalization.A08
open AnalysisFormalization.Analysis.ProjectiveNullCaps
open scoped ContDiff Topology NNReal ENNReal ComplexConjugate

/-- One derivative threshold and one constant work for every profile on
the two independent spheres. No ambient extension is an input. -/
theorem angularCorrectionBounds
    (η χ : ℝ → ℝ) {r ρ R : ℝ}
    (hr : 0 < r) (hρ : 0 ≤ ρ) (hsmall : ρ < 1/2) (hR : 1 ≤ R)
    (hη : ContDiff ℝ ∞ η) (hzero : ∀ x ≤ r, η x = 0) (hone : ∀ x ≥ R, η x = 1)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x ≥ ρ ^ 2, χ x = 0) :
    ∃ (K : ℕ) (C : ℝ), 27 ≤ K ∧ 0 ≤ C ∧
      ∀ (Rz : ℝ), ρ < Rz → ∀ (M : Joint × E → ℂ), ContDiffOn ℝ ∞ M (angularDomain Rz) →
      Nonempty (LipschitzGradientCorrectionBounds (originalRegularizedAngularSymbol η χ M)
        (C * angularJetNorm ρ K M)) := by
  obtain ⟨K,C,hK,hC,applyBound⟩ := exists_lipschitzGradientCorrectionBounds
    η χ hr hρ hsmall hR hη hzero hone hχ hcut
  refine ⟨K,C,hK,hC,?_⟩
  intro Rz hRz M sm
  obtain ⟨hn,jets⟩ := angularJetBounds hRz sm K
  have p := applyBound (angularNeighborhood_open Rz) (angularBlock_subset hRz)
    (angularExtension_smooth sm) _ hn (fun n h p hp w => jets n h (p,(w:E)) ⟨hp,w.property⟩)
  rw [angularExtension_symbol] at p
  exact p

/-- Negligible changes to the symbol preserve both operators, their
duality and all the estimates with exactly the same constant. -/
theorem angularCorrectionBounds_congr {b c : Joint → ℂ} {C : ℝ}
    (h : b =ᵐ[volume] c) (w : Nonempty (LipschitzGradientCorrectionBounds b C)) :
    Nonempty (LipschitzGradientCorrectionBounds c C) := by
  obtain ⟨P⟩ := w
  have e : highAdjointSymbol b =ᵐ[volume] highAdjointSymbol c := by
    filter_upwards [measurePreserving_highAdjointFrequencies.quasiMeasurePreserving.ae h] with x hx
    exact congrArg (fun z : ℂ => conj z) hx
  let B : OriginalAnalyticCorrectionBounds c C := {
    forward := P.forward
    adjoint := P.adjoint
    forward_pair := fun H u w => (P.forward_pair H u w).trans (radianHighPair_congr_ae_symbol h _ _ _)
    adjoint_pair := fun H u w => (P.adjoint_pair H u w).trans (radianHighPair_congr_ae_symbol e _ _ _)
    adjoint_duality := P.adjoint_duality
    first_order := P.first_order
    coordinate_commutator := P.coordinate_commutator
    derivative_first_order := P.derivative_first_order
    lipschitz_commutator := by
      intro d L hd H v
      obtain ⟨U,V,hU,hV,pair⟩ := P.lipschitz_commutator d L hd H v
      refine ⟨U,V,hU,hV,fun test => ?_⟩
      simpa only [radianHighCommutatorPair_congr_ae_symbol h,
        radianHighCommutatorPair_congr_ae_symbol e] using pair test }
  exact ⟨⟨B, fun d {L} hd H v => B.lipschitz_commutator_gradientLInfty d (L := L) hd H v⟩⟩

def angularPatch (V : Set Joint) : Set (Joint × E) :=
  (V ∩ ((univ : Set E) ×ˢ sphere (0:E) 1)) ×ˢ sphere (0:E) 1

def localizedAngular (β : Joint → ℝ) (M : Joint × E → ℂ) (x : Joint × E) : ℂ :=
  β x.1 • M x

/-- Smooth localization on a general open patch in the (z,θ) variables. -/
theorem localizedAngular_smooth {V : Set Joint} {β : Joint → ℝ} {M : Joint × E → ℂ}
    (hV : IsOpen V) (hβ : ContDiff ℝ ∞ β) (supp : tsupport β ⊆ V)
    (sm : ContDiffOn ℝ ∞ M (angularPatch V)) (R : ℝ) :
    ContDiffOn ℝ ∞ (localizedAngular β M) (angularDomain R) := by
  intro x hx
  by_cases inp : x.1 ∈ V
  · have hs : ContDiffWithinAt ℝ ∞ M (angularDomain R) x := by
      apply (sm x ⟨⟨inp,mem_univ _,hx.1.2⟩,hx.2⟩).mono_of_mem_nhdsWithin
      have v : ∀ᶠ y : Joint × E in 𝓝 x, y.1 ∈ V :=
        (continuous_fst.tendsto x).eventually (hV.mem_nhds inp)
      filter_upwards [self_mem_nhdsWithin, v.filter_mono nhdsWithin_le_nhds] with y hy hv
      exact ⟨⟨hv,mem_univ _,hy.1.2⟩,hy.2⟩
    exact (hβ.comp contDiff_fst).contDiffAt.contDiffWithinAt.smul hs
  · have out : x.1 ∉ tsupport β := fun t => inp (supp t)
    have zero : localizedAngular β M =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
      have far : ∀ᶠ y : Joint × E in 𝓝 x, y.1 ∉ tsupport β :=
        (continuous_fst.tendsto x).eventually ((isClosed_tsupport β).isOpen_compl.mem_nhds out)
      filter_upwards [far] with y hy
      exact (congrArg (· • M y) (image_eq_zero_of_notMem_tsupport hy)).trans (zero_smul _ _)
    exact (contDiffAt_const.congr_of_eventuallyEq zero).contDiffWithinAt

/-- The profile here already incorporates the given smooth low/high cutoff.
The only separate factor is the high-frequency infrared regularization. -/
def angularTrace (η : ℝ → ℝ) (M : Joint × E → ℂ) (x : Joint) : ℂ :=
  η ‖x.2‖ • (‖x.2‖ • M (normalizedHighPair x,roundSphereRadialNormalize x.1))

theorem localizedAngular_eq_ae {D V : Set Joint} {ρ : ℝ}
    {η χ : ℝ → ℝ} {β : Joint → ℝ} {M : Joint × E → ℂ} {t : Joint → ℂ}
    (sub : D ⊆ V) (supp : tsupport β ⊆ V) (one : ∀ z ∈ D, β z = 1)
    (flat : ∀ s ≤ ρ^2, χ s = 1)
    (active : ∀ x : Joint, x.1 ≠ 0 → x.2 ≠ 0 → t x ≠ 0 →
      normalizedHighPair x ∈ D ∧ ‖x.1‖ ≤ ρ * ‖x.2‖)
    (physical : ∀ x : Joint, x.1 ≠ 0 → x.2 ≠ 0 → normalizedHighPair x ∈ V →
      t x = angularTrace η M x) :
    originalRegularizedAngularSymbol η χ (localizedAngular β M) =ᵐ[volume] t := by
  filter_upwards [ae_nonzeroSignedTriads] with x hx
  have pull : originalRegularizedAngularSymbol η χ (localizedAngular β M) x =
      χ (‖(normalizedHighPair x).1‖^2) • (β (normalizedHighPair x) • angularTrace η M x) := by
    simp only [originalRegularizedAngularSymbol,regularizedLowCartesianSymbol,lowCartesianSymbol,
      localizedAngular,angularTrace,smul_smul]
    congr 1
    ring
  rw [pull]
  by_cases ht : t x = 0
  · by_cases hv : normalizedHighPair x ∈ V
    · rw [← physical x hx.1 hx.2.1 hv, ht,smul_zero,smul_zero]
    · have van : β (normalizedHighPair x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hv (supp h))
      rw [van,zero_smul,smul_zero,ht]
  · obtain ⟨ins,hz⟩ := active x hx.1 hx.2.1 ht
    have bound : ‖(normalizedHighPair x).1‖ ≤ ρ := by
      change ‖‖x.2‖⁻¹ • x.1‖ ≤ ρ
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr hx.2.1)).mpr hz
    rw [one _ ins, one_smul, flat _ (pow_le_pow_left₀ (norm_nonneg _) bound 2),
      one_smul, ← physical x hx.1 hx.2.1 (sub ins)]

/-- A smooth profile on a neighborhood of a fixed compact set of active
(z,θ) coordinates suffices. The trace identity is required on the smooth
patch, including its zero values. All auxiliary cutoffs precede M and t. -/
theorem compactAngularCorrectionBounds {D V : Set Joint}
    (hD : IsCompact D) (hV : IsOpen V) (sub : D ⊆ V)
    (η : ℝ → ℝ) {r ρ R : ℝ}
    (hr : 0 < r) (hρ : 0 ≤ ρ) (hsmall : ρ < 1/2) (hR : 1 ≤ R)
    (hη : ContDiff ℝ ∞ η) (hzero : ∀ x ≤ r, η x = 0) (hone : ∀ x ≥ R, η x = 1) :
    ∃ (β : Joint → ℝ) (σ : ℝ) (K : ℕ) (C : ℝ),
      ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ V ∧ (∀ z ∈ D, β z = 1) ∧
      ρ < σ ∧ σ < 1/2 ∧ 27 ≤ K ∧ 0 ≤ C ∧
      ∀ (M : Joint × E → ℂ), ContDiffOn ℝ ∞ M (angularPatch V) → ∀ t : Joint → ℂ,
      (∀ x : Joint, x.1 ≠ 0 → x.2 ≠ 0 → t x ≠ 0 →
        normalizedHighPair x ∈ D ∧ ‖x.1‖ ≤ ρ * ‖x.2‖) →
      (∀ x : Joint, x.1 ≠ 0 → x.2 ≠ 0 → normalizedHighPair x ∈ V →
        t x = angularTrace η M x) →
      Nonempty (LipschitzGradientCorrectionBounds t
        (C * angularJetNorm σ K (localizedAngular β M))) := by
  obtain ⟨β,hβ,compact,supp,one⟩ := exists_fixed_annular_cutoff hD hV sub
  obtain ⟨σ,hσ,hσsmall⟩ := exists_between hsmall
  have hsq : ρ^2 < σ^2 := by nlinarith
  let χ := descendingProfile (ρ^2) (σ^2)
  obtain ⟨K,C,hK,hC,bounds⟩ := angularCorrectionBounds η χ hr (hρ.trans hσ.le)
    hσsmall hR hη hzero hone (descendingProfile_contDiff _ _)
    (fun _ h => descendingProfile_eq_zero hsq h)
  refine ⟨β,σ,K,C,hβ,compact,supp,one,hσ,hσsmall,hK,hC,?_⟩
  intro M sm t active physical
  have eq := localizedAngular_eq_ae (χ := χ) sub supp one
    (fun _ h => descendingProfile_eq_one hsq h) active physical
  exact angularCorrectionBounds_congr eq
    (bounds 1 (by linarith) _ (localizedAngular_smooth hV hβ supp sm 1))

/-- Only values on the independent-angle patch can affect the localized
seminorm. The profile outside this patch need not be smooth. -/
theorem localizedAngular_jet_congr {V : Set Joint} {β : Joint → ℝ} {M P : Joint × E → ℂ}
    (supp : tsupport β ⊆ V) (agree : EqOn M P (angularPatch V)) (ρ : ℝ) (K : ℕ) :
    angularJetNorm ρ K (localizedAngular β M) = angularJetNorm ρ K (localizedAngular β P) := by
  apply angularJetNorm_congr (show ρ < ρ+1 by linarith)
  intro x hx
  unfold localizedAngular
  by_cases hv : x.1 ∈ V
  · rw [agree (show x ∈ angularPatch V from ⟨⟨hv,mem_univ _,hx.1.2⟩,hx.2⟩)]
  · have hb : β x.1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => hv (supp h))
    rw [hb,zero_smul,zero_smul]

/-- In the separate-window convention the trace is required only where
the low/high window is active. Outside the window the symbol vanishes.
No agreement on the rest of the open neighborhood is imposed. -/
theorem windowAngularCorrectionBounds {D V : Set Joint}
    (hD : IsCompact D) (hV : IsOpen V) (sub : D ⊆ V)
    (η χ : ℝ → ℝ) {r ρ R : ℝ}
    (hr : 0 < r) (hρ : 0 ≤ ρ) (hsmall : ρ < 1/2) (hR : 1 ≤ R)
    (hη : ContDiff ℝ ∞ η) (hzero : ∀ x ≤ r, η x = 0) (hone : ∀ x ≥ R, η x = 1)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x ≥ ρ ^ 2, χ x = 0)
    (cover : ∀ z ∈ closedBall (0:E) ρ ×ˢ sphere (0:E) 1, χ (‖z.1‖^2) ≠ 0 → z ∈ D) :
    ∃ (β : Joint → ℝ) (K : ℕ) (C : ℝ),
      ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ V ∧ (∀ z ∈ D, β z = 1) ∧
      27 ≤ K ∧ 0 ≤ C ∧
      ∀ (M : Joint × E → ℂ), ContDiffOn ℝ ∞ M (angularPatch V) → ∀ t : Joint → ℂ,
      (∀ x : Joint, x.1 ≠ 0 → x.2 ≠ 0 →
        (χ (‖(normalizedHighPair x).1‖^2) = 0 → t x = 0) ∧
        (χ (‖(normalizedHighPair x).1‖^2) ≠ 0 →
          t x = χ (‖(normalizedHighPair x).1‖^2) • angularTrace η M x)) →
      Nonempty (LipschitzGradientCorrectionBounds t
        (C * angularJetNorm ρ K (localizedAngular β M))) := by
  obtain ⟨β,hβ,compact,supp,one⟩ := exists_fixed_annular_cutoff hD hV sub
  obtain ⟨K,C,hK,hC,bounds⟩ := angularCorrectionBounds η χ hr hρ hsmall hR hη hzero hone hχ hcut
  refine ⟨β,K,C,hβ,compact,supp,one,hK,hC,?_⟩
  intro M sm t physical
  apply angularCorrectionBounds_congr _
    (bounds 1 (by linarith) _ (localizedAngular_smooth hV hβ supp sm 1))
  filter_upwards [ae_nonzeroSignedTriads] with x hx
  obtain ⟨off,onWindow⟩ := physical x hx.1 hx.2.1
  by_cases h : χ (‖(normalizedHighPair x).1‖^2) = 0
  · simp only [originalRegularizedAngularSymbol,regularizedLowCartesianSymbol,lowCartesianSymbol,
      h,zero_smul,smul_zero,off h]
  · have hz : ‖(normalizedHighPair x).1‖ ≤ ρ := by
      by_contra! gt
      exact h (hcut _ (pow_le_pow_left₀ hρ gt.le 2))
    have hd := cover (normalizedHighPair x) ⟨mem_closedBall_zero_iff.mpr hz,
      mem_sphere_zero_iff_norm.mpr (roundSphereRadialNormalize_norm hx.2.1)⟩ h
    rw [onWindow h]
    simp only [originalRegularizedAngularSymbol,regularizedLowCartesianSymbol,lowCartesianSymbol,
      localizedAngular,one _ hd,one_smul,angularTrace,smul_smul]
    congr 1
    ring

end AnalysisFormalization.Analysis.AngularCorrectionProfiles

end
