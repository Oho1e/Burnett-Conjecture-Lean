module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.CompactTests
public import AnalysisFormalization.Analysis.PrincipalEnergy.Freezing.SmoothKernels

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
namespace AnalysisFormalization.QuantitativeFreezing.AmplitudeReduction
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open AnalysisFormalization.QuantitativeFreezing.ChartModel AnalysisFormalization.QuantitativeFreezing.Localization
open AnalysisFormalization.QuantitativeFreezing.TestSymbols
open scoped ContDiff ENNReal NNReal Topology FourierTransform ComplexConjugate BigOperators

open AnalysisFormalization.Analysis.CarlesonEmbedding

/-- Only the pairing equality is required here. Output regularity will
be obtained from the operator formula. -/
def TestPair (Ω : Set E) (B : ChartOp) : Prop :=
  ∀ u v : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) →
    tsupport (u : E → ℂ) ⊆ Ω → HasCompactSupport (v : E → ℂ) →
    tsupport (v : E → ℂ) ⊆ Ω →
      (∫ x, conj (v x) * B u x) = ∫ x, conj (B v x) * u x

variable {Ω : Set E} {a : E → E → ℝ} {B : ChartOp}

theorem symmetricOfPair (s : SmoothFormula Ω a B) (h : TestPair Ω B) : SymmetricTest Ω B := by
  refine ⟨?_,h⟩
  intro u cu su x hx
  obtain ⟨U,_,F,o,sub,_,_,sm,bd,_,act⟩ :=
    absorbKernel s _ (cu.isCompact.insert x) (insert_subset hx su)
  have hxU := sub (mem_insert x _)
  have suU : tsupport (u : E → ℂ) ⊆ U := fun y hy => sub (mem_insert_of_mem x hy)
  have equal : B u =ᶠ[𝓝 x] chartIntegral F u := by
    filter_upwards [o.eventually_mem hxU] with y hy
    exact act u cu suU y hy
  exact ((chartIntegral_continuousOn U o F sm bd u cu suU).continuousAt
    (o.mem_nhds hxU)).congr_of_eventuallyEq equal |>.continuousWithinAt

end AnalysisFormalization.QuantitativeFreezing.AmplitudeReduction

end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
namespace AnalysisFormalization.QuantitativeFreezing.AmplitudeReduction
open Filter Function MeasureTheory Metric Set
open AnalysisFormalization.A02.FrequencySplit AnalysisFormalization.A03 AnalysisFormalization.V03
open AnalysisFormalization.Analysis.FirstOrderDyadic
open AnalysisFormalization.QuantitativeFreezing.ChartModel AnalysisFormalization.QuantitativeFreezing.Localization
open AnalysisFormalization.QuantitativeFreezing.TestSymbols
open scoped ContDiff ENNReal NNReal Topology FourierTransform ComplexConjugate BigOperators

abbrev ChartL2 (Ω : Set E) := ↥(Lp ℂ 2 (volume.restrict Ω))

/-- A symmetric, possibly unbounded operator on the chart with all
compact tests in its domain. Agreement is only almost everywhere.
Neither closedness nor a choice of self-adjoint extension is required. -/
def RealizedOnTests (Ω : Set E) (B : ChartOp) : Prop :=
  ∃ (D : Submodule ℂ (ChartL2 Ω)) (T : D →ₗ[ℂ] ChartL2 Ω),
    (∀ f g : D, inner ℂ (f : ChartL2 Ω) (T g) = inner ℂ (T f) (g : ChartL2 Ω)) ∧
    ∀ u : SchwartzMap E ℂ, HasCompactSupport (u : E → ℂ) →
      tsupport (u : E → ℂ) ⊆ Ω → ∃ f : D,
        ((f : ChartL2 Ω) : E → ℂ) =ᵐ[volume.restrict Ω] (u : E → ℂ) ∧
        ((T f) : E → ℂ) =ᵐ[volume.restrict Ω] B u

variable {Ω : Set E} {a : E → E → ℝ} {B : ChartOp}

theorem pairOfRealization (h : RealizedOnTests Ω B) : TestPair Ω B := by
  obtain ⟨D,T,sym,acts⟩ := h
  intro u v cu su cv sv
  obtain ⟨f,hf,tf⟩ := acts u cu su
  obtain ⟨g,hg,tg⟩ := acts v cv sv
  calc
    _ = ∫ x in Ω, conj (v x) * B u x := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hv : v x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (sv h))
      simp [hv]
    _ = inner ℂ (g : ChartL2 Ω) (T f) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hg,tf] with x h1 h2
      rw [RCLike.inner_apply', h1, h2]
    _ = inner ℂ (T g) (f : ChartL2 Ω) := sym g f
    _ = ∫ x in Ω, conj (B v x) * u x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [tg,hf] with x h1 h2
      rw [RCLike.inner_apply', h1, h2]
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hu : u x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (su h))
      simp [hu]

end AnalysisFormalization.QuantitativeFreezing.AmplitudeReduction

end
