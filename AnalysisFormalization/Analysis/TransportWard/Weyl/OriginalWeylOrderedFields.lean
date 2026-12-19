module

public import AnalysisFormalization.Analysis.TransportWard.Weyl.NormalizedTestedVacuum
public import AnalysisFormalization.Analysis.PrincipalEnergy.Energy.CompactActualFourier

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2900000

noncomputable section

namespace AnalysisFormalization.V03.Palatini

open Set AnalysisFormalization.Geometry AnalysisFormalization.RicciSymbol
open ConnectionDifference ManifoldMetric ManifoldMetricTransition ManifoldBilinear MaximalChart
open AnalysisFormalization.Analysis.CarlesonEmbedding (firstOrderAction_finset_sum)
open AnalysisFormalization.Analysis.FirstOrderDyadic (firstOrderAction FrequencyOrderOne firstOrderAction_sub_smul)
open AnalysisFormalization.Microlocal.AtlasVolumeGradient (fixedComponent fixedPerturbation)
open AnalysisFormalization.X02.SobolevTestJet (D)
open scoped BigOperators ContDiff Manifold Matrix.Norms.Elementwise

local notation "E₀" => CoordinateSpace
local notation "I" => SymmetricMetricSlot

private theorem actualFirstOrderAction_smul {a : E₀ → E₀ → ℂ} (ha : FrequencyOrderOne a)
    (u : SchwartzMap E₀ ℂ) (c : ℂ) (x : E₀) :
    firstOrderAction a (c • u : SchwartzMap E₀ ℂ) x = c*firstOrderAction a u x := by
  have hZero : firstOrderAction a (0 : SchwartzMap E₀ ℂ) x = 0 := by
    simpa only [smul_zero, sub_self, one_mul] using firstOrderAction_sub_smul a ha x (0 : SchwartzMap E₀ ℂ) 0 1
  simpa only [neg_smul, sub_neg_eq_add, zero_add, neg_mul, hZero] using
    (firstOrderAction_sub_smul a ha x (0 : SchwartzMap E₀ ℂ) u (-c))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₀ M] [IsManifold Model ∞ M] [SecondCountableTopology M]

/-- The original cutoff perturbation in ordered lower indices is the exact
reassembly of the compact orthonormal input to the Weyl action. -/
theorem normalizedWeylPerturbation_reassemble_ordered
    (B : Field (M := M)) (g : ℕ → Field (M := M)) (hB : IsSmooth B) (hg : ∀ n, IsSmooth (g n))
    (hBs : IsSymmetric B) (hgs : ∀ n, IsSymmetric (g n))
    (c : M) (χ : D) (hχ : tsupport (χ : E₀ → ℝ) ⊆ (chartAt E₀ c).target) (n : ℕ) (a b : Index) :
    let d := AtlasChart.atPoint c
    let w (i : I) := (symmetricMetricScale i : ℂ) • fixedWeylPerturbationSchwartz B g hB hg d χ hχ n i.val
    (∑ i, (orthonormalMetricDirection i a b : ℂ) • w i) =
      fixedWeylPerturbationSchwartz B g hB hg d χ hχ n (a,b) := by
  intro d w
  let L := assembleMetricComponents orthonormalMetricDirection
  let h := normalizedChartPerturbation B (g n) c
  have hAssemble (x : E₀) (hx : x ∈ (chartAt E₀ c).target) : L (h x) = fixedPerturbation B (g n) d x := by
    change L (normalizedChartMetric (g n) c x - normalizedChartMetric B c x) = _
    rw [map_sub, fixedPerturbation, fixedForm_eq_preferred_components (g n) c hx,
      fixedForm_eq_preferred_components B c hx]
    exact congrArg₂ (· - ·)
      (congrFun (assembledCoordinateMetric_orthonormalMetricComponents (g n) (hgs n) c) x)
      (congrFun (assembledCoordinateMetric_orthonormalMetricComponents B hBs c) x)
  ext x
  let eval : SchwartzMap E₀ ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change eval (∑ i, (orthonormalMetricDirection i a b : ℂ) • w i : SchwartzMap E₀ ℂ) = _
  simp only [map_sum, map_smul]
  simp only [eval, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
  by_cases hx : x ∈ (chartAt E₀ c).target
  · have hEq (i : I) : w i x = ((χ : E₀ → ℝ) x * h x i : ℝ) := by
      change (symmetricMetricScale i : ℂ) * ((χ : E₀ → ℝ) x * fixedComponent B g d n i.val x : ℝ) = _
      unfold h
      rw [normalizedChartPerturbation_eq_fixedComponent B g c n x hx i]
      push_cast
      ring
    have hFin : (∑ i : I, h x i * orthonormalMetricDirection i a b) = fixedComponent B g d n (a,b) x := by
      have hSum := congrArg (fun v : Matrix Index Index ℝ => v a b) (hAssemble x hx)
      simp only [L, assembleMetricComponents_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hSum
      exact hSum
    simp only [hEq]
    change (∑ i, (orthonormalMetricDirection i a b : ℂ) * ((χ : E₀ → ℝ) x * h x i : ℝ)) =
      Complex.ofReal ((χ : E₀ → ℝ) x * fixedComponent B g d n (a,b) x)
    rw [← hFin, Finset.mul_sum, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  · have hz : (χ : E₀ → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport (fun hy => hx (hχ hy))
    have hwi (i : I) : w i x = 0 := by
      change (symmetricMetricScale i : ℂ) * ((χ : E₀ → ℝ) x * fixedComponent B g d n i.val x : ℝ) = 0
      simp only [hz, zero_mul, Complex.ofReal_zero, mul_zero]
    simp only [hwi, mul_zero, Finset.sum_const_zero]
    change (0 : ℂ) = Complex.ofReal ((χ : E₀ → ℝ) x * fixedComponent B g d n (a,b) x)
    simp only [hz, zero_mul, Complex.ofReal_zero]

/-- The same scalar Weyl operator and the factor `-I` commute with the exact
reassembly into the original lower indices used by the cubic projection. -/
theorem originalWeylRealTest_reassemble_ordered
    (B : Field (M := M)) (g : ℕ → Field (M := M)) (hB : IsSmooth B) (hg : ∀ n, IsSmooth (g n))
    (hBs : IsSymmetric B) (hgs : ∀ n, IsSymmetric (g n))
    (c : M) (χ : D) (hχ : tsupport (χ : E₀ → ℝ) ⊆ (chartAt E₀ c).target)
    (p : E₀ → E₀ → ℂ) (hp : FrequencyOrderOne p) (n : ℕ) (a b : Index) (x : E₀) :
    let d := AtlasChart.atPoint c
    let w (i : I) := (symmetricMetricScale i : ℂ) • fixedWeylPerturbationSchwartz B g hB hg d χ hχ n i.val
    (∑ i, (orthonormalMetricDirection i a b : ℂ) * ((-Complex.I) * firstOrderAction p (w i) x)) =
      (-Complex.I) * firstOrderAction p (fixedWeylPerturbationSchwartz B g hB hg d χ hχ n (a,b)) x := by
  intro d w
  rw [← normalizedWeylPerturbation_reassemble_ordered B g hB hg hBs hgs c χ hχ n a b,
    firstOrderAction_finset_sum hp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let cᵢ : ℂ := orthonormalMetricDirection i a b
  change cᵢ * ((-Complex.I) * firstOrderAction p (w i) x) =
    (-Complex.I) * firstOrderAction p (cᵢ • w i : SchwartzMap E₀ ℂ) x
  rw [actualFirstOrderAction_smul hp (w i) cᵢ x]
  ring

end AnalysisFormalization.V03.Palatini
