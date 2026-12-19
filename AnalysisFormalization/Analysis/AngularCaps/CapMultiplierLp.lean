module

public import AnalysisFormalization.Analysis.AngularCaps.CapSphereJets
public import AnalysisFormalization.Analysis.AngularCaps.LinearLpPullback
public import AnalysisFormalization.Analysis.CubicEnergy.CompleteEnergy.QuantitativeMikhlinApplications

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1250000

noncomputable section

namespace AnalysisFormalization.Analysis.CapFourier

open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff
open AnalysisFormalization.Fourier AnalysisFormalization.Analysis.ProjectiveNullCaps
open AnalysisFormalization.A02.FrequencySplit
  (radianAction mikhlin_bounded_symbol mikhlin_action_test homogeneous_multiplier_all_Lp_sphere_bound)

/-- The bounded action and its Fourier representations on the two test domains. -/
structure CapLpRealization (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : Space → ℝ) (C : ℝ) where
  symbol : BoundedSymbol Space
  symbol_eq : ∀ ξ, symbol ξ = (b ξ : ℂ)
  action : ComplexLp p →L[ℂ] ComplexLp p
  norm_le : ∀ f, ‖action f‖ ≤ C * ‖f‖
  intersection_eq : ∀ (f : Space → ℂ) (h₂ : MemLp f 2 volume) (hp : MemLp f p volume),
    (action (hp.toLp f) : Space → ℂ) =ᵐ[volume]
      (fourierMultiplier symbol (h₂.toLp f) : Space → ℂ)
  schwartz_eq : ∀ f : SchwartzMap Space ℂ,
    (action (f.toLp p volume) : Space → ℂ) =ᵐ[volume] radianAction b f

def CapMultiplierLpAux.conjugateLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (D : Space ≃L[ℝ] Space)
    (T : ComplexLp p →L[ℂ] ComplexLp p) : ComplexLp p →L[ℂ] ComplexLp p :=
  (linearLpPullback hp D).comp (T.comp (linearLpPullback hp D.symm))

open CapMultiplierLpAux

private theorem conjugateLp_schwartz {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (A : Space ≃L[ℝ] Space) (b : Space → ℝ) (T : ComplexLp p →L[ℂ] ComplexLp p)
    (hT : ∀ f : SchwartzMap Space ℂ,
      (T (f.toLp p volume) : Space → ℂ) =ᵐ[volume] radianAction (b ∘ A) f)
    (f : SchwartzMap Space ℂ) :
    (conjugateLp hp (physicalDualEquiv A) T (f.toLp p volume) : Space → ℂ) =ᵐ[volume]
      radianAction b f := by
  let D := physicalDualEquiv A
  let g := pullbackSchwartz D.symm f
  have pulled : linearLpPullback hp D.symm (f.toLp p volume) = g.toLp p volume :=
    linearLpPullback_toLp hp D.symm (f.memLp p volume)
  change (linearLpPullback hp D (T (linearLpPullback hp D.symm (f.toLp p volume))) : Space → ℂ)
    =ᵐ[volume] radianAction b f
  rw [pulled]
  exact (linearLpPullback_ae hp D _).trans
    (((quasiMeasurePreserving_linear D).ae_eq_comp (hT g)).trans
      (Eventually.of_forall (radianAction_linear_conjugation A b f)))

private theorem conjugateLp_norm_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (D : Space ≃L[ℝ] Space) (T : ComplexLp p →L[ℂ] ComplexLp p)
    {C : ℝ} (hT : ∀ f, ‖T f‖ ≤ C * ‖f‖) (f : ComplexLp p) :
    ‖conjugateLp hp D T f‖ ≤ C * ‖f‖ := by
  let g := linearLpPullback hp D.symm f
  change ‖linearLpPullback hp D (T g)‖ ≤ _
  calc
    _ = (pullbackNormFactor D p).toReal * ‖T g‖ := linearLpPullback_norm hp D (T g)
    _ ≤ (pullbackNormFactor D p).toReal * (C * ‖g‖) :=
      mul_le_mul_of_nonneg_left (hT g) ENNReal.toReal_nonneg
    _ = C * ((pullbackNormFactor D p).toReal * (pullbackNormFactor D.symm p).toReal) * ‖f‖ := by
      rw [show ‖g‖ = (pullbackNormFactor D.symm p).toReal * ‖f‖ from
        linearLpPullback_norm hp D.symm f]
      ring
    _ = _ := by rw [pullbackNormFactor_symm_mul, mul_one]

private theorem conjugateLp_intersection {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (D : Space ≃L[ℝ] Space) (T : ComplexLp p →L[ℂ] ComplexLp p)
    (U : ComplexLp 2 →L[ℂ] ComplexLp 2)
    (hT : ∀ (f : Space → ℂ) (h₂ : MemLp f 2 volume) (hp' : MemLp f p volume),
      (T (hp'.toLp f) : Space → ℂ) =ᵐ[volume] (U (h₂.toLp f) : Space → ℂ))
    (f : Space → ℂ) (h₂ : MemLp f 2 volume) (hp' : MemLp f p volume) :
    (conjugateLp hp D T (hp'.toLp f) : Space → ℂ) =ᵐ[volume]
      (conjugateLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) D U (h₂.toLp f) : Space → ℂ) := by
  let two_finite : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  change (linearLpPullback hp D (T (linearLpPullback hp D.symm (hp'.toLp f))) : Space → ℂ)
    =ᵐ[volume] (linearLpPullback two_finite D (U (linearLpPullback two_finite D.symm (h₂.toLp f))) : Space → ℂ)
  rw [linearLpPullback_toLp hp D.symm hp', linearLpPullback_toLp two_finite D.symm h₂]
  have agrees := hT (f ∘ D.symm) (memLp_comp_linearEquiv D.symm h₂) (memLp_comp_linearEquiv D.symm hp')
  exact (linearLpPullback_ae hp D _).trans
    (((quasiMeasurePreserving_linear D).ae_eq_comp agrees).trans
      (linearLpPullback_ae two_finite D _).symm)

theorem conjugate_fourierMultiplier (A : Space ≃L[ℝ] Space) (b : Space → ℝ)
    (hom : ∀ t : ℝ, 0 < t → ∀ ξ, b (t • ξ) = b ξ)
    (homA : ∀ t : ℝ, 0 < t → ∀ ξ, (b ∘ A) (t • ξ) = (b ∘ A) ξ)
    (M N : BoundedSymbol Space)
    (hM : ∀ ξ, M ξ = (b ξ : ℂ)) (hN : ∀ ξ, N ξ = ((b ∘ A) ξ : ℂ)) :
    conjugateLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (physicalDualEquiv A) (fourierMultiplier N) =
      fourierMultiplier M := by
  let two_finite : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  let T := conjugateLp two_finite (physicalDualEquiv A) (fourierMultiplier N)
  ext u : 1
  change T u = fourierMultiplier M u
  refine (schwartz_toLp_denseRange (V := Space)).induction_on
    (p := fun v => T v = fourierMultiplier M v) u
    (isClosed_eq T.continuous (fourierMultiplier M).continuous) ?_
  intro f
  apply Lp.ext
  exact (conjugateLp_schwartz two_finite A b (fourierMultiplier N)
    (mikhlin_action_test (b ∘ A) N hN homA) f).trans (mikhlin_action_test b M hM hom f).symm

/-- Conjugate the normalized (L^p) bound back with cancelling norm factors. -/
theorem quantitative_mikhlin_linear_conjugation (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Space ≃L[ℝ] Space) (b : Space → ℝ),
      ContDiffOn ℝ ∞ b puncturedFrequency →
      (∀ t : ℝ, 0 < t → ∀ ξ, b (t • ξ) = b ξ) →
      ∀ J : ℝ, 0 ≤ J →
      (∀ j : ℕ, j ≤ 6 → ∀ ξ ∈ sphere (0 : Space) 1, ‖iteratedFDeriv ℝ j (b ∘ A) ξ‖ ≤ J) →
      let P := ENNReal.ofReal p
      letI : Fact (1 ≤ P) :=
        ⟨by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le⟩
      Nonempty (CapLpRealization P b (C * J)) := by
  obtain ⟨C, C_nonneg, normalized_bound⟩ := homogeneous_multiplier_all_Lp_sphere_bound p hp
  refine ⟨C, C_nonneg, ?_⟩
  intro A b smooth degree_zero J J_nonneg jets P
  let : Fact (1 ≤ P) :=
    ⟨by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le⟩
  have smoothA : ContDiffOn ℝ ∞ (b ∘ A) puncturedFrequency := by
    apply smooth.comp A.toContinuousLinearMap.contDiff.contDiffOn
    intro x hx zero
    exact hx (A.injective (zero.trans A.map_zero.symm))
  have degree_zeroA (t : ℝ) (ht : 0 < t) (ξ : Space) : (b ∘ A) (t • ξ) = (b ∘ A) ξ := by
    simpa only [Function.comp_apply, A.map_smul] using degree_zero t ht (A ξ)
  obtain ⟨N, T, hN, norm_T, intersection, tests⟩ :=
    normalized_bound (b ∘ A) smoothA degree_zeroA J J_nonneg jets
  obtain ⟨M, hM⟩ := mikhlin_bounded_symbol b smooth degree_zero
  let finite : P ≠ ⊤ := ENNReal.ofReal_ne_top
  let D := physicalDualEquiv A
  refine ⟨⟨M, hM, conjugateLp finite D T, conjugateLp_norm_le finite D T norm_T, ?_,
    conjugateLp_schwartz finite A b T tests⟩⟩
  intro f h₂ hf
  have agrees := conjugateLp_intersection finite D T (fourierMultiplier N) intersection f h₂ hf
  rw [conjugate_fourierMultiplier A b degree_zero degree_zeroA M N hM hN] at agrees
  exact agrees

theorem exists_uniform_actual_capMultiplier_Lp {K : Set Form} (hK : IsCompact K)
    (hFrame : ∀ m ∈ K, Nonempty (AnalysisFormalization.RicciSymbol.TensorFrame.LorentzFrame m))
    (hND : ∀ m ∈ K, Nondegenerate m)
    {inner outer enlarged : ℝ} (hIn : 0 ≤ inner) (hIO : inner < outer) (hOE : outer < enlarged) :
    ∃ D c₀ δ₀ : ℝ, 0 < D ∧ 0 < c₀ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ κ : ℝ, 0 < κ → κ < 1/16 → ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∃ C : {p : ℝ // 1 < p} → ℝ, (∀ p, 0 ≤ C p) ∧
        ∀ m ∈ K, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
          ∃ S : SmoothThinConeCaps m δ (c*κ*δ^2) inner outer enlarged D,
            ∀ w ∈ S.centers, ∀ p : {p : ℝ // 1 < p},
              let P := ENNReal.ofReal p.val
              letI : Fact (1 ≤ P) :=
                ⟨by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal p.property.le⟩
              Nonempty (CapLpRealization P
                (capMultiplier S.centers m δ (c*κ*δ^2) inner outer w) (C p)) ∧
              Nonempty (CapLpRealization P
                (enlargedCapMultiplier m δ (c*κ*δ^2) outer enlarged w) (C p)) := by
  obtain ⟨D, c₀, δ₀, D_pos, c₀_pos, δ₀_pos, δ₀_le, jets⟩ :=
    exists_uniform_capMultiplier_sphere_jets hK hFrame hND hIn hIO hOE
  choose Cp Cp_nonneg multiplier using fun p : {p : ℝ // 1 < p} =>
    quantitative_mikhlin_linear_conjugation p.val p.property
  refine ⟨D, c₀, δ₀, D_pos, c₀_pos, δ₀_pos, δ₀_le, ?_⟩
  intro κ κ_pos κ_small c c_pos c_small
  obtain ⟨J, J_nonneg, family⟩ := jets κ κ_pos κ_small c c_pos c_small
  refine ⟨fun p => Cp p * J, fun p => mul_nonneg (Cp_nonneg p) J_nonneg, ?_⟩
  intro m hm δ δ_pos δ_small
  obtain ⟨S, chart_jets⟩ := family m hm δ δ_pos δ_small
  refine ⟨S, fun w hw p => ?_⟩
  obtain ⟨F, chart_bound⟩ := chart_jets w hw
  let A := capFrequencyEquiv F δ_pos.ne'
  have smooth := S.smoothness w hw
  have homogeneous := S.degree_zero w hw
  exact ⟨multiplier p A _ smooth.1 (fun t ht => homogeneous.1 t ht.ne') J J_nonneg
      (fun j hj ξ hξ => (chart_bound j hj ξ hξ).1),
    multiplier p A _ smooth.2 (fun t ht => homogeneous.2 t ht.ne') J J_nonneg
      (fun j hj ξ hξ => (chart_bound j hj ξ hξ).2)⟩

end AnalysisFormalization.Analysis.CapFourier
