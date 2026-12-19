module

public import AnalysisFormalization.Analysis.Microlocal.Overlap.CompactAngularDensityPairing
public import AnalysisFormalization.Analysis.Microlocal.Overlap.LeftActionPairingBounds
public import AnalysisFormalization.Analysis.Microlocal.Overlap.MovingChartLowAction
public import AnalysisFormalization.Analysis.Microlocal.Overlap.NormalizedConjugationWeakLimit
public import AnalysisFormalization.Analysis.Microlocal.Overlap.TransportedHalfDensitySchwartz

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 6500000

noncomputable section

namespace AnalysisFormalization.Microlocal.Overlap

open Filter Function MeasureTheory Set AnalysisFormalization.Fourier
open AnalysisFormalization.Analysis.FirstOrderDyadic (firstOrderAction)
open AnalysisFormalization.Geometry ConnectionDifference ManifoldMetric ManifoldBilinear
open AnalysisFormalization.Geometry.ChartVolume (chartTransition)
open AnalysisFormalization.Microlocal.AngularCommutator (DegreeZero)
open AnalysisFormalization.Microlocal.AngularDyadicKernel (E normalizedAngularSymbol)
open AnalysisFormalization.Microlocal.CompactChartMatrixMeasure (Chart)
open AnalysisFormalization.Microlocal.CountableAuxiliaryCharts (RepresentsCompactJetPairings)
open AnalysisFormalization.Microlocal.CurlDensity (JetSlot)
open AnalysisFormalization.Microlocal.MatrixMeasureAssembly (traceMeasure)
open AnalysisFormalization.Microlocal.MatrixTraceDensity (density)
open AnalysisFormalization.Microlocal.OverlapGradient (overlapJacobianWeight overlapTransition)
open AnalysisFormalization.Microlocal.OverlapKernel
open AnalysisFormalization.Microlocal.SeparablePositive (conjugateSymbol)
open AnalysisFormalization.Microlocal.SmoothBaseTests (BallData)
open scoped ComplexConjugate ContDiff FourierTransform InnerProduct Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace CoordinateSpace M]

/-- The actual transported multiplier, pulled back with the half-density
weight and restricted to the same compact overlap window. -/
def localizedTransportedAngularAction (c d : M) (S : Set E) (m : BoundedSymbol E)
    (f : E → ℂ) (x : E) : ℂ :=
  S.indicator (fun y => overlapJacobianWeight c d y •
    (𝓕⁻ (fun ξ => normalizedAngularSymbol m ξ * (𝓕 (transportedHalfDensity c d S f)) ξ))
      (overlapTransition c d y)) x

variable [IsManifold Model ∞ M]

private theorem weighted_frozenAction_eq
    (c d : M) (a m : BoundedSymbol E) (x : E) (hx : x ∈ (chartTransition c d).source)
    (hp : Measurable (movingChartAngularSymbol c d a m))
    (hl : Measurable (uncurry (movingChartLowSymbol c d a m))) (f : SchwartzMap E ℂ) :
    a x * (𝓕⁻ (fun ξ => normalizedAngularSymbol m (frozenChartFrequency c d hx ξ) *
      (𝓕 (f : E → ℂ)) ξ)) x =
      firstOrderAction (fun y ξ => movingChartAngularSymbol c d a m (y,ξ)) f x -
        firstOrderAction (movingChartLowSymbol c d a m) f x := by
  let p (y ξ : E) := movingChartAngularSymbol c d a m (y,ξ)
  let l := movingChartLowSymbol c d a m
  have hP := bounded_leftAction_integrand_integrable p hp (a.bound * m.bound)
    (fun y ξ => movingChartAngularSymbol_norm_le c d a m (y,ξ)) f x
  have hL := bounded_leftAction_integrand_integrable l hl (a.bound * m.bound)
    (movingChartLowSymbol_norm_le c d a m) f x
  let q (ξ : E) := normalizedAngularSymbol m (frozenChartFrequency c d hx ξ)
  let F (ξ : E) := (𝓕 (f : E → ℂ)) ξ
  have hFrozen : (𝓕⁻ (fun ξ => q ξ * F ξ)) x =
      ∫ ξ, baseFourierPhase ξ x * (q ξ * F ξ) :=
    firstOrderAction_integrand_eq (fun _ => q) (f : E → ℂ) x
  change a x * (𝓕⁻ (fun ξ => q ξ * F ξ)) x = firstOrderAction p f x - firstOrderAction l f x
  have hPointwise (ξ : E) :
      a x * (baseFourierPhase ξ x * (q ξ * F ξ)) =
        baseFourierPhase ξ x * (p x ξ * F ξ) - baseFourierPhase ξ x * (l x ξ * F ξ) := by
    have hSymbol : a x * q ξ = p x ξ - l x ξ :=
      movingChart_normalizedAngular_eq_principal_sub_low c d a m hx ξ
    calc
      _ = baseFourierPhase ξ x * ((a x * q ξ) * F ξ) := by ac_rfl
      _ = _ := by rw [hSymbol, sub_mul, mul_sub]
  rw [hFrozen, firstOrderAction_integrand_eq, firstOrderAction_integrand_eq,
    ← integral_sub hP hL, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall hPointwise)

/-- The transported Fourier pairing reads the represented source-chart
matrix measure with precisely the moving inverse-adjoint angular symbol. -/
theorem tendsto_transportedAngularPairings_of_matrixDensity
    (B : Field (M := M)) (hB : IsSmooth B) (hnB : IsNondegenerate B)
    (c d : M) (K : BallData) (hKU : K.closedBall ⊆ (chartTransition c d).source)
    (a m : BoundedSymbol E) (ha : ContDiff ℝ ∞ (a : E → ℂ))
    (haS : tsupport (a : E → ℂ) ⊆ K.closedBall)
    (hm : ContDiffOn ℝ ∞ (m : E → ℂ) ({0}ᶜ : Set E)) (hd : DegreeZero (m : E → ℂ))
    (f : ℕ → JetSlot → SchwartzMap E ℂ) (hS : ∀ n i, tsupport (f n i : E → ℂ) ⊆ K.closedBall)
    (C : ℝ) (hC : ∀ n i, ‖(f n i).toLp 2 volume‖ ≤ C)
    (hw : ∀ i (w : ComplexL2 E),
      Tendsto (fun n => inner ℂ w ((f n i).toLp 2 volume)) atTop (𝓝 0))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (ν : (JetSlot → ℂ) → Measure (Chart K)) (hfin : ∀ v, IsFiniteMeasure (ν v))
    (hRep : RepresentsCompactJetPairings K (fun n i => (f n i).toLp 2 volume) σ ν hfin)
    (i j : JetSlot) :
    Tendsto (fun n => ∫ x, conj (f (σ n) i x) *
      (a x * localizedTransportedAngularAction c d K.closedBall m (f (σ n) j) x))
      atTop (𝓝 (∫ x : Chart K, movingChartAngularSymbol c d a m (x.1,x.2) *
        density ν hfin x i j ∂traceMeasure ν)) := by
  let S := K.closedBall
  have hK : IsCompact S := isCompact_closedBall _ _
  let u (n : ℕ) := f (σ n) i
  let v (n : ℕ) := f (σ n) j
  let p (x ξ : E) := movingChartAngularSymbol c d a m (x,ξ)
  let l := movingChartLowSymbol c d a m
  have hJoint : ContDiffOn ℝ ∞ (uncurry p) (univ ×ˢ ({0}ᶜ : Set E)) :=
    contDiffOn_movingChartAngularSymbol c d a m ha (haS.trans hKU) hm
  have hZero : ContDiff ℝ ∞ (fun x => p x 0) := by
    simp only [p, movingChartAngularSymbol, map_zero]
    exact ha.mul contDiff_const
  have hSupp (ξ : E) : tsupport (fun x => p x ξ) ⊆ S := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra ho
    have hax : a x = 0 :=
      image_eq_zero_of_notMem_tsupport (f := (a : E → ℂ)) (fun h => ho (haS h))
    exact hx (by simp only [p, movingChartAngularSymbol, hax, zero_mul])
  have hBase (ξ : E) : Continuous (fun x : E => p x ξ) :=
    (contDiff_baseAngularSection p hJoint hZero ξ).continuous
  have hAway (x : E) : ContinuousOn (p x) ({0}ᶜ : Set E) := by
    let sectionMap : E → E × E := fun ξ => (x, ξ)
    have hSection : Continuous sectionMap := by dsimp only [sectionMap]; fun_prop
    have hMaps : MapsTo sectionMap ({0}ᶜ : Set E) (univ ×ˢ ({0}ᶜ : Set E)) :=
      fun _ hξ => ⟨mem_univ x, hξ⟩
    have hEq : p x = uncurry p ∘ sectionMap := rfl
    rw [hEq]
    exact hJoint.continuousOn.comp hSection.continuousOn hMaps
  have hp : Measurable (uncurry p) := measurable_baseAngularSymbol hBase hAway
  have hl : Measurable (uncurry l) :=
    measurable_movingChartLowSymbol c d a m S hK hKU haS ha hm
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 i)
  have hPw := tendsto_compactAngularAction_pairings_of_matrixDensity K f σ ν hfin hRep p S hK hSupp
    hJoint hZero (movingChartAngularSymbol_degreeZero c d a m hd) i j (C * C)
    (fun n => mul_le_mul (hC (σ n) i) (hC (σ n) j) (norm_nonneg _) hC₀)
  have hInd (n : ℕ) : S.indicator (v n : E → ℂ) = v n := by
    funext x
    by_cases hx : x ∈ S
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      exact (image_eq_zero_of_notMem_tsupport (fun h => hx (hS (σ n) j h))).symm
  have hF (n : ℕ) : Integrable (𝓕 (S.indicator (v n : E → ℂ))) := by
    rw [hInd]
    exact (SchwartzMap.fourierTransformCLM ℂ (v n)).integrable
  have hTf (n : ℕ) : Integrable (𝓕 (transportedHalfDensity c d S (v n))) :=
    (SchwartzMap.fourierTransformCLM ℂ
      (transportedHalfDensitySchwartz c d S hK hKU (v n) (hS (σ n) j))).integrable
  have hWeak (w : ComplexL2 E) :
      Tendsto (fun n => inner ℂ w ((v n).toLp 2 volume)) atTop (𝓝 0) :=
    (hw j w).comp hσ.tendsto_atTop
  obtain ⟨L, hL, hLt⟩ := exists_movingChartLowAction_strongZero c d a m S hK hKU haS ha hm
    v C (fun n => hC (σ n) j) hWeak
  obtain ⟨D, hD, hDt⟩ := exists_localizedNormalizedAngularDifference_strongZero B hB hnB c d S
    hK hKU (convex_closedBall _ _) m hm hd v hF hTf C (fun n => hC (σ n) j) hWeak
  let V (n : ℕ) : ComplexL2 E := symbolL2 (conjugateSymbol a) ((u n).toLp 2 volume)
  let test (n : ℕ) (x : E) := conj (a x) * u n x
  let error (n : ℕ) := localizedNormalizedAngularDifference c d S hKU m (v n)
  have hV (n : ℕ) : V n =ᵐ[volume] test n := by
    filter_upwards [symbolL2_ae (conjugateSymbol a) ((u n).toLp 2 volume),
      (u n).coeFn_toLp 2 volume] with x hx hy
    rw [hx, hy]
    rfl
  have hVN (n : ℕ) : ‖V n‖ ≤ a.bound * C :=
    (symbolL2_norm_le (conjugateSymbol a) ((u n).toLp 2 volume)).trans
      (mul_le_mul_of_nonneg_left (hC (σ n) i) a.bound_nonneg)
  have hLD := tendsto_tested_strongZero (fun n => (u n : E → ℂ)) (fun n => (u n).toLp 2 volume)
    (fun n => (u n).coeFn_toLp 2 volume) C (fun n => hC (σ n) i)
    (fun n => firstOrderAction l (v n)) L hL hLt
  have hDD := tendsto_tested_strongZero test V hV (a.bound * C) hVN error D hD hDt
  have hEq (n : ℕ) (x : E) :
      conj (u n x) * (a x * localizedTransportedAngularAction c d S m (v n) x) =
      conj (u n x) * firstOrderAction p (v n) x -
        conj (u n x) * firstOrderAction l (v n) x + conj (test n x) * error n x := by
    by_cases hx : x ∈ S
    · simp only [test, map_mul, Complex.conj_conj, error, localizedNormalizedAngularDifference,
        dite_eq_left hx, hInd, localizedTransportedAngularAction, indicator_of_mem hx]
      have he : a x * (𝓕⁻ (fun ξ => normalizedAngularSymbol m (frozenChartFrequency c d (hKU hx) ξ) *
          (𝓕 (v n : E → ℂ)) ξ)) x =
          firstOrderAction p (v n) x - firstOrderAction l (v n) x :=
        weighted_frozenAction_eq c d a m x (hKU hx) hp hl (v n)
      rw [← mul_sub, ← he]
      have hRearrange (u a y z : ℂ) : u * (a * y) = u * (a * z) + a * u * (y - z) := by
        ring
      exact hRearrange _ _ _ _
    · have h0 : u n x = 0 :=
        image_eq_zero_of_notMem_tsupport (f := (u n : E → ℂ)) (fun h => hx (hS (σ n) i h))
      simp only [test, h0, mul_zero, map_zero, zero_mul, sub_zero, add_zero]
  have hIntegral (n : ℕ) :
      (∫ x, conj (u n x) * (a x * localizedTransportedAngularAction c d S m (v n) x)) =
      (∫ x, conj (u n x) * firstOrderAction p (v n) x) -
        (∫ x, conj (u n x) * firstOrderAction l (v n) x) + ∫ x, conj (test n x) * error n x := by
    have Ip := integrable_tested_bounded_leftAction p hp (a.bound * m.bound)
      (fun y ξ => movingChartAngularSymbol_norm_le c d a m (y,ξ)) (v n) (u n)
    have Il := integrable_testedL2_representatives (u n) (firstOrderAction l (v n))
      ((u n).toLp 2 volume) (L n) ((u n).coeFn_toLp 2 volume) (hL n)
    have Id := integrable_testedL2_representatives (test n) (error n) (V n) (D n) (hV n) (hD n)
    calc
      _ = ∫ x, (conj (u n x) * firstOrderAction p (v n) x -
          conj (u n x) * firstOrderAction l (v n) x) + conj (test n x) * error n x :=
        integral_congr_ae (Eventually.of_forall (hEq n))
      _ = _ := (integral_add (Ip.sub Il) Id).trans
        (congrArg (fun z => z + ∫ x, conj (test n x) * error n x) (integral_sub Ip Il))
  change Tendsto (fun n => ∫ x, conj (u n x) * (a x * localizedTransportedAngularAction c d S m (v n) x))
    atTop (𝓝 (∫ x : Chart K, p x.1 x.2 * density ν hfin x i j ∂traceMeasure ν))
  simp_rw [hIntegral]
  simpa only [sub_zero, add_zero] using (hPw.sub hLD).add hDD

end AnalysisFormalization.Microlocal.Overlap
