module

public import AnalysisFormalization.Counterexamples.RotatingNull.AngularHamilton
public import AnalysisFormalization.Counterexamples.RotatingNull.RotatingTensor
public import AnalysisFormalization.Counterexamples.RotatingNull.HamiltonIdentification
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-! # Tensor moments and transport on the interval unit phase -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section

namespace AnalysisFormalization.RotatingNullMoments.MeasureModel

open Set Metric MeasureTheory
open scoped BigOperators ContDiff Topology
open AnalysisFormalization.RicciSymbol
open CubicExplicit (D coord basis)

abbrev Base := CubicExplicit.Space
abbrev Phase := Base × Covector

def unitShell : Set Covector := {ξ | euclideanSquare ξ = 1}

def UnitPhase (I : Set ℝ) := {p : Phase | p.1 0 ∈ I ∧ euclideanSquare p.2 = 1}

instance instTopologicalSpaceUnitPhase (I : Set ℝ) : TopologicalSpace (UnitPhase I) :=
  inferInstanceAs (TopologicalSpace {p : Phase | p.1 0 ∈ I ∧ euclideanSquare p.2 = 1})

instance instMeasurableSpaceUnitPhase (I : Set ℝ) : MeasurableSpace (UnitPhase I) :=
  inferInstanceAs (MeasurableSpace {p : Phase | p.1 0 ∈ I ∧ euclideanSquare p.2 = 1})

instance instBorelSpaceUnitPhase (I : Set ℝ) : BorelSpace (UnitPhase I) :=
  inferInstanceAs (BorelSpace {p : Phase | p.1 0 ∈ I ∧ euclideanSquare p.2 = 1})

instance instT2SpaceUnitPhase (I : Set ℝ) : T2Space (UnitPhase I) :=
  inferInstanceAs (T2Space {p : Phase | p.1 0 ∈ I ∧ euclideanSquare p.2 = 1})

theorem continuous_euclideanSquare : Continuous euclideanSquare := by
  unfold euclideanSquare
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

theorem unitShell_norm_le (ξ : Covector) (hξ : ξ ∈ unitShell) : ‖ξ‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)]
  intro i
  rw [Real.norm_eq_abs]
  apply abs_le_of_sq_le_sq _ zero_le_one
  calc
    (ξ i)^2 ≤ euclideanSquare ξ :=
      Finset.single_le_sum (fun j _ => sq_nonneg (ξ j)) (Finset.mem_univ i)
    _ = (1 : ℝ)^2 := by
      change euclideanSquare ξ = 1 at hξ
      simpa only [one_pow] using hξ

theorem unitShell_compact : IsCompact unitShell := by
  have closed : IsClosed unitShell := isClosed_eq continuous_euclideanSquare continuous_const
  refine (isCompact_closedBall (0 : Covector) 1).of_isClosed_subset closed fun ξ hξ => ?_
  simpa only [mem_closedBall, dist_zero_right] using unitShell_norm_le ξ hξ

theorem unitPhase_covector_ne_zero (I : Set ℝ) (p : UnitPhase I) : p.val.2 ≠ 0 := by
  intro zero
  have unit := p.property.2
  simp [zero, euclideanSquare] at unit

/-- The full unit shell over a compact base subset of the time region is compact in the subtype. -/
theorem compact_phase_over_base (I : Set ℝ) (K : Set Base) (hK : IsCompact K)
    (hKI : K ⊆ {x | x 0 ∈ I}) : IsCompact {p : UnitPhase I | p.val.1 ∈ K} := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : CompactSpace unitShell := isCompact_iff_compactSpace.mp unitShell_compact
  let lift (q : K × unitShell) : UnitPhase I :=
    ⟨(q.1.val, q.2.val), hKI q.1.property, q.2.property⟩
  have continuousLift : Continuous lift :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have rangeLift : Set.range lift = {p : UnitPhase I | p.val.1 ∈ K} := by
    ext p
    constructor
    · rintro ⟨⟨x, ξ⟩, rfl⟩
      exact x.property
    · intro hp
      exact ⟨(⟨p.val.1, hp⟩, ⟨p.val.2, p.property.2⟩), rfl⟩
  simpa only [rangeLift] using isCompact_range continuousLift

theorem integrable_compact_base_weight (I : Set ℝ) (μ : Measure (UnitPhase I))
    [IsLocallyFiniteMeasure μ] (f : Base → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (ht : tsupport f ⊆ {x | x 0 ∈ I}) (w : UnitPhase I → ℝ) (hw : Continuous w) :
    Integrable (fun p : UnitPhase I => f p.val.1 * w p) μ := by
  have support : HasCompactSupport (fun p : UnitPhase I => f p.val.1 * w p) := by
    refine HasCompactSupport.intro (compact_phase_over_base I (tsupport f) hc ht) fun p outside => ?_
    rw [image_eq_zero_of_notMem_tsupport outside, zero_mul]
  have baseProjection : Continuous (fun p : UnitPhase I => p.val.1) :=
    continuous_fst.comp continuous_subtype_val
  exact ((hf.comp baseProjection).mul hw).integrable_of_hasCompactSupport (μ := μ) support

theorem integrable_component_test (I : Set ℝ) (μ : Measure (UnitPhase I))
    [IsLocallyFiniteMeasure μ] (f : Base → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (ht : tsupport f ⊆ {x | x 0 ∈ I}) (a b : Index) :
    Integrable (fun p : UnitPhase I => f p.val.1 * p.val.2 a * p.val.2 b) μ := by
  have component (i : Index) : Continuous (fun p : UnitPhase I => p.val.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
  simpa only [mul_assoc] using
    integrable_compact_base_weight I μ f hf hc ht (fun p => p.val.2 a * p.val.2 b)
      ((component a).mul (component b))

/-- Smooth compactly supported symmetric tensor tests within the time region. -/
def IsTensorTest (I : Set ℝ) (S : Base → Tensor2) : Prop :=
  ContDiff ℝ ∞ S ∧ HasCompactSupport S ∧ tsupport S ⊆ {x | x 0 ∈ I} ∧
    ∀ x a b, S x a b = S x b a

def baseContraction (c : ℝ) (S : Base → Tensor2) (x : Base) : ℝ :=
  ∑ a, ∑ b, tensor c (x 0) a b * S x a b

def phaseContraction (I : Set ℝ) (S : Base → Tensor2) (p : UnitPhase I) : ℝ :=
  ∑ a, ∑ b, S p.val.1 a b * p.val.2 a * p.val.2 b

def HasTensorMoments (I : Set ℝ) (c : ℝ) (μ : Measure (UnitPhase I)) : Prop :=
  ∀ S : Base → Tensor2, IsTensorTest I S →
    (∫ p, phaseContraction I S p ∂μ) = ∫ x, baseContraction c S x

def timeTest (f : Base → ℝ) (x : Base) : Tensor2 :=
  fun a b => if a = 0 ∧ b = 0 then f x else 0

def mixedTest (f : Base → ℝ) (x : Base) : Tensor2 :=
  fun a b => if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then f x / 2 else 0

theorem timeTest_smooth (f : Base → ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (timeTest f) := by
  refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => ?_
  by_cases h : a = 0 ∧ b = 0
  · simpa [timeTest, h] using hf
  · simpa [timeTest, h] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Base => (0 : ℝ)))

theorem mixedTest_smooth (f : Base → ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (mixedTest f) := by
  refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => ?_
  by_cases h : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
  · simpa [mixedTest, h] using hf.div_const 2
  · simpa [mixedTest, h] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Base => (0 : ℝ)))

theorem timeTest_support (f : Base → ℝ) : tsupport (timeTest f) ⊆ tsupport f := by
  refine closure_mono fun x hx => ?_
  by_contra outside
  have zero : f x = 0 := Function.notMem_support.mp outside
  apply hx
  funext a b
  simp [timeTest, zero]

theorem mixedTest_support (f : Base → ℝ) : tsupport (mixedTest f) ⊆ tsupport f := by
  refine closure_mono fun x hx => ?_
  by_contra outside
  have zero : f x = 0 := Function.notMem_support.mp outside
  apply hx
  funext a b
  simp [mixedTest, zero]

theorem timeTest_isTensorTest (I : Set ℝ) (f : Base → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (ht : tsupport f ⊆ {x | x 0 ∈ I}) : IsTensorTest I (timeTest f) := by
  have support := timeTest_support f
  refine ⟨timeTest_smooth f hf, hc.of_isClosed_subset (isClosed_tsupport _) support,
    support.trans ht, fun x a b => ?_⟩
  simp [timeTest, and_comm]

theorem mixedTest_isTensorTest (I : Set ℝ) (f : Base → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (ht : tsupport f ⊆ {x | x 0 ∈ I}) : IsTensorTest I (mixedTest f) := by
  have support := mixedTest_support f
  refine ⟨mixedTest_smooth f hf, hc.of_isClosed_subset (isClosed_tsupport _) support,
    support.trans ht, fun x a b => ?_⟩
  simp [mixedTest, and_comm, or_comm]

theorem timeTest_phase (I : Set ℝ) (f : Base → ℝ) (p : UnitPhase I) :
    phaseContraction I (timeTest f) p = f p.val.1 * (p.val.2 0)^2 := by
  simp [phaseContraction, timeTest, Fin.sum_univ_succ, pow_two, mul_assoc]

theorem mixedTest_phase (I : Set ℝ) (f : Base → ℝ) (p : UnitPhase I) :
    phaseContraction I (mixedTest f) p = f p.val.1 * p.val.2 1 * p.val.2 2 := by
  simp [phaseContraction, mixedTest, Fin.sum_univ_succ]
  ring

theorem timeTest_base (c : ℝ) (f : Base → ℝ) (x : Base) :
    baseContraction c (timeTest f) x = 2*c * f x := by
  simp [baseContraction, timeTest, Fin.sum_univ_succ, tensor_components]

theorem mixedTest_base (c : ℝ) (f : Base → ℝ) (x : Base) :
    baseContraction c (mixedTest f) x = 2*c * (Real.cos (x 0) * Real.sin (x 0)) * f x := by
  simp [baseContraction, mixedTest, Fin.sum_univ_succ, tensor_components, direction]
  ring

theorem moment00_of_tensor_moments (I : Set ℝ) (c : ℝ) (μ : Measure (UnitPhase I))
    (hm : HasTensorMoments I c μ) (f : Base → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (ht : tsupport f ⊆ {x | x 0 ∈ I}) :
    (∫ p : UnitPhase I, f p.val.1 * (p.val.2 0)^2 ∂μ) = ∫ x : Base, 2*c * f x := by
  simpa only [timeTest_phase, timeTest_base] using hm (timeTest f) (timeTest_isTensorTest I f hf hc ht)

theorem moment12_of_tensor_moments (I : Set ℝ) (c : ℝ) (μ : Measure (UnitPhase I))
    (hm : HasTensorMoments I c μ) (f : Base → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (ht : tsupport f ⊆ {x | x 0 ∈ I}) :
    (∫ p : UnitPhase I, f p.val.1 * p.val.2 1 * p.val.2 2 ∂μ) =
      ∫ x : Base, 2*c * (Real.cos (x 0) * Real.sin (x 0)) * f x := by
  simpa only [mixedTest_phase, mixedTest_base] using hm (mixedTest f) (mixedTest_isTensorTest I f hf hc ht)

theorem tensor_component_support (S : Base → Tensor2) (a b : Index) :
    tsupport (fun x => S x a b) ⊆ tsupport S := by
  refine closure_mono fun x hx => ?_
  by_contra outside
  have zero := Function.notMem_support.mp outside
  exact hx (by change S x a b = 0; rw [zero]; rfl)

private theorem continuous_component {S : Base → Tensor2} (h : Continuous S) (a b : Index) :
    Continuous (fun x => S x a b) :=
  (continuous_apply b).comp ((continuous_apply a).comp h)

theorem tensor_test_phase_integrable (I : Set ℝ) (μ : Measure (UnitPhase I))
    [IsLocallyFiniteMeasure μ] (S : Base → Tensor2) (hS : IsTensorTest I S) :
    Integrable (phaseContraction I S) μ := by
  unfold phaseContraction
  refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
  have support := tensor_component_support S a b
  exact integrable_component_test I μ (fun x => S x a b) (continuous_component hS.1.continuous a b)
    (hS.2.1.of_isClosed_subset (isClosed_tsupport _) support) (support.trans hS.2.2.1) a b

theorem tensor_test_base_integrable (I : Set ℝ) (c : ℝ) (S : Base → Tensor2) (hS : IsTensorTest I S) :
    Integrable (baseContraction c S) := by
  unfold baseContraction
  refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
  have tensorComponent := continuous_component (tensor_spacetime_smooth c).continuous a b
  have testComponent := continuous_component hS.1.continuous a b
  have support : HasCompactSupport (fun x : Base => S x a b) :=
    hS.2.1.of_isClosed_subset (isClosed_tsupport _) (tensor_component_support S a b)
  exact (tensorComponent.mul testComponent).integrable_of_hasCompactSupport support.mul_left

def ambientMeasure (I : Set ℝ) (μ : Measure (UnitPhase I)) : Measure Phase :=
  Measure.map (fun p : UnitPhase I => p.val) μ

theorem unitPhase_measurableSet (I : Set ℝ) (hI : IsOpen I) :
    MeasurableSet {p : Phase | p.1 0 ∈ I ∧ euclideanSquare p.2 = 1} := by
  have time : IsOpen ((fun p : Phase => coord 0 p.1) ⁻¹' I) :=
    hI.preimage ((coord 0).continuous.comp continuous_fst)
  have shell : IsClosed {p : Phase | euclideanSquare p.2 = 1} :=
    isClosed_eq (continuous_euclideanSquare.comp continuous_snd) continuous_const
  exact time.measurableSet.inter shell.measurableSet

theorem unitPhase_measurableEmbedding (I : Set ℝ) (hI : IsOpen I) :
    MeasurableEmbedding (fun p : UnitPhase I => p.val) :=
  MeasurableEmbedding.subtype_coe (unitPhase_measurableSet I hI)

theorem ambient_integral (I : Set ℝ) (hI : IsOpen I) (μ : Measure (UnitPhase I)) (f : Phase → ℝ) :
    (∫ p : Phase, f p ∂ambientMeasure I μ) = ∫ p : UnitPhase I, f p.val ∂μ :=
  (unitPhase_measurableEmbedding I hI).integral_map f

theorem ambient_unit_ae (I : Set ℝ) (hI : IsOpen I) (μ : Measure (UnitPhase I)) :
    ∀ᵐ p : Phase ∂ambientMeasure I μ, euclideanSquare p.2 = 1 :=
  (unitPhase_measurableEmbedding I hI).ae_map_iff.mpr (Filter.Eventually.of_forall fun p => p.property.2)

theorem ambient_nonzero_ae (I : Set ℝ) (hI : IsOpen I) (μ : Measure (UnitPhase I)) :
    ∀ᵐ p : Phase ∂ambientMeasure I μ, p.2 ≠ 0 :=
  (unitPhase_measurableEmbedding I hI).ae_map_iff.mpr
    (Filter.Eventually.of_forall (unitPhase_covector_ne_zero I))

def IsNullSupported (I : Set ℝ) (μ : Measure (UnitPhase I)) : Prop :=
  ∀ᵐ p : UnitPhase I ∂μ, symbolNorm NullScreen.minkowskiInverse p.val.2 = 0

theorem ambient_null_ae (I : Set ℝ) (hI : IsOpen I) (μ : Measure (UnitPhase I))
    (hn : IsNullSupported I μ) :
    ∀ᵐ p : Phase ∂ambientMeasure I μ, symbolNorm NullScreen.minkowskiInverse p.2 = 0 :=
  (unitPhase_measurableEmbedding I hI).ae_map_iff.mpr hn

theorem ambient_component_integrable (I : Set ℝ) (hI : IsOpen I) (μ : Measure (UnitPhase I))
    [IsLocallyFiniteMeasure μ] (f : Base → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (ht : tsupport f ⊆ {x | x 0 ∈ I}) (a b : Index) :
    Integrable (fun p : Phase => f p.1 * p.2 a * p.2 b) (ambientMeasure I μ) :=
  (unitPhase_measurableEmbedding I hI).integrable_map_iff.mpr
    (integrable_component_test I μ f hf hc ht a b)

theorem ambient_moment00 (I : Set ℝ) (hI : IsOpen I) (c : ℝ) (μ : Measure (UnitPhase I))
    (hm : HasTensorMoments I c μ) (f : Base → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (ht : tsupport f ⊆ {x | x 0 ∈ I}) :
    (∫ p : Phase, f p.1 * (p.2 0)^2 ∂ambientMeasure I μ) = ∫ x : Base, 2*c * f x := by
  rw [ambient_integral I hI]
  exact moment00_of_tensor_moments I c μ hm f hf hc ht

theorem ambient_moment12 (I : Set ℝ) (hI : IsOpen I) (c : ℝ) (μ : Measure (UnitPhase I))
    (hm : HasTensorMoments I c μ) (f : Base → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (ht : tsupport f ⊆ {x | x 0 ∈ I}) :
    (∫ p : Phase, f p.1 * p.2 1 * p.2 2 ∂ambientMeasure I μ) =
      ∫ x : Base, 2*c * (Real.cos (x 0) * Real.sin (x 0)) * f x := by
  rw [ambient_integral I hI]
  exact moment12_of_tensor_moments I c μ hm f hf hc ht

/-- Smoothness away from the zero covector, positive degree-one homogeneity, and compact base support. -/
def IsTransportTest (I : Set ℝ) (a : Base → Covector → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun p : Phase => a p.1 p.2) {p | p.2 ≠ 0} ∧
    (∀ x ξ, ξ ≠ 0 → ∀ r : ℝ, 0 < r → a x (r • ξ) = r * a x ξ) ∧
    ∃ K : Set Base, IsCompact K ∧ K ⊆ {x | x 0 ∈ I} ∧ ∀ x ∉ K, ∀ ξ : Covector, ξ ≠ 0 → a x ξ = 0

def HasHamiltonTransport (I : Set ℝ) (μ : Measure (UnitPhase I)) : Prop :=
  ∀ a : Base → Covector → ℝ, IsTransportTest I a →
    (∫ p : UnitPhase I, CanonicalHamilton.canonicalHamilton a p.val.1 p.val.2 ∂μ) = 0

theorem separatedTest_isTransportTest (I : Set ℝ) (f : Base → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (ht : tsupport f ⊆ {x | x 0 ∈ I}) :
    IsTransportTest I (separatedTest f) :=
  ⟨separatedTest_smooth f hf, fun x ξ _ r _ => separatedTest_homogeneous f x r ξ,
    tsupport f, hc, ht, fun x hx ξ _ => separatedTest_zero_outside_base_support f x hx ξ⟩

theorem ambient_transport (I : Set ℝ) (hI : IsOpen I) (μ : Measure (UnitPhase I))
    (ht : HasHamiltonTransport I μ) (a : Base → Covector → ℝ) (ha : IsTransportTest I a) :
    (∫ p : Phase, CanonicalHamilton.canonicalHamilton a p.1 p.2 ∂ambientMeasure I μ) = 0 := by
  rw [ambient_integral I hI]
  exact ht a ha

theorem continuous_oddAngular_on_unit (I : Set ℝ) :
    Continuous (fun p : UnitPhase I => oddAngular p.val.2) :=
  oddAngular_smooth.continuousOn.comp_continuous (continuous_snd.comp continuous_subtype_val)
    (fun p => unitPhase_covector_ne_zero I p)

theorem continuous_flatHamilton_separated_on_unit (I : Set ℝ) (f : Base → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fun p : UnitPhase I => flatHamilton (separatedTest f) p.val.1 p.val.2) := by
  have derivatives : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have derivative (i : Index) : Continuous (D i f) :=
    derivatives.clm_apply (continuous_const (y := basis i))
  have raised (i : Index) :
      Continuous (fun p : UnitPhase I => raiseCovector NullScreen.minkowskiInverse p.val.2 i) := by
    unfold raiseCovector
    exact continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val))
  have formula : (fun p : UnitPhase I => flatHamilton (separatedTest f) p.val.1 p.val.2) =
      fun p => oddAngular p.val.2 * ∑ i, raiseCovector NullScreen.minkowskiInverse p.val.2 i * D i f p.val.1 :=
    funext fun p => flatHamilton_separated f (hf.differentiable (by simp)) p.val.1 p.val.2
  rw [formula]
  exact (continuous_oddAngular_on_unit I).mul
    (continuous_finsetSum _ fun i _ => (raised i).mul ((derivative i).comp
      (continuous_fst.comp continuous_subtype_val)))

theorem separated_Hamilton_integrable (I : Set ℝ) (μ : Measure (UnitPhase I))
    [IsLocallyFiniteMeasure μ] (f : Base → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ht : tsupport f ⊆ {x | x 0 ∈ I}) :
    Integrable (fun p : UnitPhase I => CanonicalHamilton.canonicalHamilton (separatedTest f) p.val.1 p.val.2) μ := by
  have support : HasCompactSupport (fun p : UnitPhase I => flatHamilton (separatedTest f) p.val.1 p.val.2) := by
    refine HasCompactSupport.intro (compact_phase_over_base I (tsupport f) hc ht) fun p outside => ?_
    rw [flatHamilton_separated f (hf.differentiable (by simp))]
    have zero : fderiv ℝ f p.val.1 = 0 := fderiv_of_notMem_tsupport ℝ outside
    simp [D, zero]
  simpa only [CanonicalHamilton.canonicalHamilton_eq_flatHamilton] using
    (continuous_flatHamilton_separated_on_unit I f hf).integrable_of_hasCompactSupport (μ := μ) support

theorem ambient_separated_Hamilton_integrable (I : Set ℝ) (hI : IsOpen I) (μ : Measure (UnitPhase I))
    [IsLocallyFiniteMeasure μ] (f : Base → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ht : tsupport f ⊆ {x | x 0 ∈ I}) :
    Integrable (fun p : Phase => CanonicalHamilton.canonicalHamilton (separatedTest f) p.1 p.2) (ambientMeasure I μ) :=
  (unitPhase_measurableEmbedding I hI).integrable_map_iff.mpr (separated_Hamilton_integrable I μ f hf hc ht)

theorem ambient_moment00_integrable (I : Set ℝ) (hI : IsOpen I) (μ : Measure (UnitPhase I))
    [IsLocallyFiniteMeasure μ] (f : Base → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (ht : tsupport f ⊆ {x | x 0 ∈ I}) :
    Integrable (fun p : Phase => f p.1 * (p.2 0)^2) (ambientMeasure I μ) := by
  simpa only [pow_two, mul_assoc] using ambient_component_integrable I hI μ f hf hc ht 0 0

end AnalysisFormalization.RotatingNullMoments.MeasureModel
