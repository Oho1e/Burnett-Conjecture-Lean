module

public import AnalysisFormalization.Analysis.AllScaleTransfer.NearProfileBounds

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 3200000
namespace AnalysisFormalization.Analysis.CapProfileAtlas

open Set Metric Filter
open AnalysisFormalization.A02.FrequencySplit (E)
open AnalysisFormalization.A05 AnalysisFormalization.A05.BoxFourier
open AnalysisFormalization.C02 AnalysisFormalization.Analysis.CapProfileJets
open scoped ContDiff Topology

variable {X Y I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype I]

/-- Uniform composition and product bound, using only the derivatives of
the varying outer function at the image point. In particular, no global
extension or derivative of order N+1 is needed. -/
theorem atlasChainBound (N : ℕ) (f : I → X → Y) (p : X → ℝ)
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) (hp : ContDiffOn ℝ ∞ p U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ∈ K →
      ∀ (V : Set Y), IsOpen V → f i x ∈ V →
      ∀ (g : Y → ℝ), ContDiffOn ℝ ∞ g V → ∀ W : ℝ, 0 ≤ W →
      (∀ n ≤ N, ‖iteratedFDeriv ℝ n g (f i x)‖ ≤ W) →
      ∀ n ≤ N, ‖iteratedFDeriv ℝ n (fun y => p y * g (f i y)) x‖ ≤ C * W := by
  classical
  choose B hb bd using fun i =>
    exists_compact_contDiffOn_jet_bound hK hU hKU (hf i) N
  obtain ⟨P,hP,pd⟩ := exists_compact_contDiffOn_jet_bound hK hU hKU hp N
  let D := 1 + ∑ i, B i
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hb i)
  have d0 : 0 ≤ D := zero_le_one.trans hD
  let A := (N.factorial : ℝ) * D^N
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨(2:ℝ)^N * P * A,by positivity,?_⟩
  intro i x hx V hV hv g hg W hW w n hn
  let S := U ∩ f i ⁻¹' V
  have openS : IsOpen S := (hf i).continuousOn.isOpen_inter_preimage hU hV
  have xS : x ∈ S := ⟨hKU hx,hv⟩
  have sub : S ⊆ U := inter_subset_left
  have maps : MapsTo (f i) S V := fun _ h => h.2
  have inner : ContDiffOn ℝ ∞ (f i) S := (hf i).mono sub
  have bi : B i ≤ D := (Finset.single_le_sum (f := B) (fun j _ => hb j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have compose (r : ℕ) (hr : r ≤ N) :
      ‖iteratedFDeriv ℝ r (g ∘ f i) x‖ ≤ A * W := by
    have outerJet (k : ℕ) (hk : k ≤ r) :
        ‖iteratedFDerivWithin ℝ k g V (f i x)‖ ≤ W := by
      rw [iteratedFDerivWithin_of_isOpen k hV hv]
      exact w k (hk.trans hr)
    have innerJet (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ r) :
        ‖iteratedFDerivWithin ℝ k (f i) S x‖ ≤ D^k := by
      rw [iteratedFDerivWithin_of_isOpen k openS xS]
      exact (bd i k (hk'.trans hr) x hx).trans (bi.trans (le_self_pow₀ hD (by omega)))
    rw [← iteratedFDerivWithin_of_isOpen r openS xS]
    refine (norm_iteratedFDerivWithin_comp_le hg inner (n:=r)
      (WithTop.coe_le_coe.mpr le_top) hV.uniqueDiffOn openS.uniqueDiffOn maps xS
      outerJet innerJet).trans ?_
    calc
      _ ≤ (N.factorial:ℝ) * W * D^N :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hr) hW)
          (pow_le_pow_right₀ hD hr) (by positivity) (by positivity)
      _ = _ := by unfold A; ring
  have prod := norm_iteratedFDerivWithin_mul_le (hp.mono sub) (hg.comp inner maps)
    openS.uniqueDiffOn xS (WithTop.coe_le_coe.mpr le_top : (n : WithTop ℕ∞) ≤ ∞)
  simp only [iteratedFDerivWithin_of_isOpen _ openS xS] at prod
  refine prod.trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * P * (A * W) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have le : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pd j (le.trans hn) x hx) (by positivity))
        (compose (n-j) ((Nat.sub_le n j).trans hn)) (norm_nonneg _) (by positivity)
    _ = (2:ℝ)^n * P * (A*W) := by
      rw [← Finset.sum_mul,← Finset.sum_mul]
      have e : (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)) = 2^n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [e]
    _ ≤ (2:ℝ)^N * P * (A*W) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hP) (mul_nonneg hA hW)
    _ = _ := (mul_assoc _ _ _).symm

end AnalysisFormalization.Analysis.CapProfileAtlas

end

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 3200000
namespace AnalysisFormalization.Analysis.CapProfileAtlas

open Set Metric Filter
open AnalysisFormalization.A02.FrequencySplit (E)
open AnalysisFormalization.A05 AnalysisFormalization.A05.BoxFourier
open AnalysisFormalization.C02 AnalysisFormalization.Analysis.CapProfileJets
open scoped ContDiff Topology

/-- Interchange the chosen coordinate with the head before applying the
standard positive or negative square-root lift. -/
def atlasSwap (j : Fin 4) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 4) j)

theorem atlasSwap_head (j : Fin 4) (x : E) : atlasSwap j x 0 = x j := by
  change x ((Equiv.swap (0 : Fin 4) j).symm 0) = _
  rw [Equiv.symm_swap, Equiv.swap_apply_left]

/-- The eight previously constructed lifts have three genuine coordinates. -/
theorem atlasLift_formula (s : WardSphereChart) (u : EndpointAngle) :
    wardSphereChartLift s u = (atlasSwap s.1).symm (signedChartLift s.2 u) := rfl

def atlasProjection (s : WardSphereChart) : E →L[ℝ] EndpointAngle :=
  endpointTail.comp (atlasSwap s.1).toContinuousLinearEquiv.toContinuousLinearMap

theorem atlasLift_sphere (s : WardSphereChart) :
    MapsTo (wardSphereChartLift s) (ball (0 : EndpointAngle) 1) (sphere (0:E) 1) :=
  fun u hu => mem_sphere_zero_iff_norm.mpr
    (wardSphereChartLift_norm_eq_one s u (mem_ball_zero_iff.mp hu))

/-- Radial projection followed by deletion of the distinguished coordinate. -/
def atlasCoordinates (s : WardSphereChart) (ξ : E) : EndpointAngle :=
  atlasProjection s (endpointDirection ξ)

theorem atlasCoordinates_smooth (s : WardSphereChart) :
    ContDiffOn ℝ ∞ (atlasCoordinates s) {ξ : E | ξ ≠ 0} :=
  (atlasProjection s).contDiff.comp_contDiffOn endpointDirection_contDiffOn

private theorem max_coordinate (x : E) (hx : x ∈ sphere (0:E) 1) :
    ∃ i : Fin 4, (1/2 : ℝ) ≤ |x i| := by
  by_contra! h
  have sq : ‖x‖^2 < ∑ _ : Fin 4, ((1/2 : ℝ)^2) := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    rw [Real.norm_eq_abs]
    exact (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mpr (h i)
  rw [mem_sphere_zero_iff_norm.mp hx] at sq
  norm_num at sq

private theorem direction_unit {x : E} (hx : x ∈ sphere (0:E) 1) : endpointDirection x = x := by
  rw [endpointDirection,mem_sphere_zero_iff_norm.mp hx,inv_one,one_smul]

private theorem choose_chart (x : E) (hx : x ∈ sphere (0:E) 1) :
    ∃ s : WardSphereChart, 0 < signedAxis s.2 (atlasSwap s.1 x) ∧
      atlasCoordinates s x ∈ ball (0:EndpointAngle) (9/10) := by
  obtain ⟨j,hj⟩ := max_coordinate x hx
  have unit : atlasSwap j x ∈ sphere (0:E) 1 := by
    rw [mem_sphere_zero_iff_norm,LinearIsometryEquiv.norm_map,mem_sphere_zero_iff_norm.mp hx]
  have bound := endpointTail_axial_bound unit (by norm_num : (0:ℝ) ≤ 1/2)
    (by rwa [atlasSwap_head])
  have inside (sg : Bool) : atlasCoordinates (j,sg) x ∈ ball (0:EndpointAngle) (9/10) := by
    rw [atlasCoordinates,direction_unit hx,mem_ball_zero_iff]
    change ‖endpointTail (atlasSwap j x)‖ < 9/10
    exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 9/10)).mp (by linarith only [bound])
  by_cases h : 0 ≤ x j
  · refine ⟨(j,true),?_,inside true⟩
    change 0 < atlasSwap j x 0
    rw [atlasSwap_head]
    rw [abs_of_nonneg h] at hj
    linarith
  · refine ⟨(j,false),?_,inside false⟩
    change 0 < -(atlasSwap j x 0)
    rw [atlasSwap_head]
    exact neg_pos.mpr (lt_of_not_ge h)

private theorem signed_continuous (s : WardSphereChart) :
    Continuous (fun x : E => signedAxis s.2 (atlasSwap s.1 x)) := by
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 4)).continuous.comp (atlasSwap s.1).continuous
  cases s.2
  · simp only [signedAxis,Bool.false_eq_true,ite_false]
    exact hc.neg
  · simp only [signedAxis,ite_true]
    exact hc

/-- Each unit vector admits a single signed chart with a strict margin
and a radial reconstruction identity on a full ambient neighborhood. -/
theorem atlasCover (x : E) (hx : x ∈ sphere (0:E) 1) :
    ∃ s : WardSphereChart, atlasCoordinates s x ∈ ball (0:EndpointAngle) (9/10) ∧
      ∀ b : E → ℝ, sphereExtension b =ᶠ[𝓝 x]
        fun y => ‖y‖ * (b ∘ wardSphereChartLift s) (atlasCoordinates s y) := by
  obtain ⟨s,hs,hi⟩ := choose_chart x hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp
    (by rw [mem_sphere_zero_iff_norm.mp hx]; norm_num)
  have near : ∀ᶠ y in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx0
  have continuous := (signed_continuous s).continuousAt.comp
    (endpointDirection_contDiffOn.continuousOn.continuousAt (isOpen_ne.mem_nhds hx0))
  have sign : 0 < signedAxis s.2 (atlasSwap s.1 (endpointDirection x)) := by
    rw [direction_unit hx]
    exact hs
  refine ⟨s,hi,fun b => ?_⟩
  filter_upwards [near,continuous.eventually (Ioi_mem_nhds sign)] with y hy hy'
  have sphere_y : atlasSwap s.1 (endpointDirection y) ∈ sphere (0:E) 1 := by
    rw [mem_sphere_zero_iff_norm,LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp (endpointDirection_mem_sphere hy)
  have recover : wardSphereChartLift s (atlasCoordinates s y) = endpointDirection y := by
    rw [atlasLift_formula]
    change (atlasSwap s.1).symm
      (signedChartLift s.2 (endpointTail (atlasSwap s.1 (endpointDirection y)))) = _
    rw [signedChartLift_endpointTail s.2 sphere_y hy', LinearIsometryEquiv.symm_apply_apply]
  change ‖y‖ * b (endpointDirection y) = ‖y‖ * b (wardSphereChartLift s (atlasCoordinates s y))
  rw [recover]

end AnalysisFormalization.Analysis.CapProfileAtlas

end

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 3200000
namespace AnalysisFormalization.Analysis.CapProfileAtlas
open AnalysisFormalization.QuantitativeFreezing.ChartModel (le_sphereJetWeight sphereJetWeight_le)

open Set Metric Filter
open AnalysisFormalization.A02.FrequencySplit (E)
open AnalysisFormalization.A05 AnalysisFormalization.A05.BoxFourier
open AnalysisFormalization.C02 AnalysisFormalization.Analysis.CapProfileJets
open scoped ContDiff Topology

/-- The actual chart seminorms, including order zero. The index runs over
four omitted axes with the two possible signs for the omitted coordinate. -/
def atlasValues (b : E → ℝ) : Set ℝ :=
  {r | ∃ (s : WardSphereChart) (n : ℕ), n ≤ 103 ∧
    ∃ u ∈ closedBall (0 : EndpointAngle) (9/10),
      r = ‖iteratedFDeriv ℝ n (b ∘ wardSphereChartLift s) u‖}

/-- The maximum of the coordinate C¹⁰³ norms on the eight closed subcharts. -/
def atlasNorm (b : E → ℝ) : ℝ := sSup (atlasValues b)

theorem atlasNorm_nonneg (b : E → ℝ) : 0 ≤ atlasNorm b := by
  apply Real.sSup_nonneg
  rintro _ ⟨s,n,_,u,_,rfl⟩
  exact norm_nonneg _

private theorem inside : closedBall (0 : EndpointAngle) (9/10) ⊆ ball (0 : EndpointAngle) 1 :=
  closedBall_subset_ball (by norm_num)

private theorem lift_congr {b c : E → ℝ} (h : EqOn b c (sphere (0:E) 1))
    (s : WardSphereChart) (u : EndpointAngle) (hu : u ∈ closedBall (0:EndpointAngle) (9/10))
    (n : ℕ) :
    iteratedFDeriv ℝ n (b ∘ wardSphereChartLift s) u =
      iteratedFDeriv ℝ n (c ∘ wardSphereChartLift s) u := by
  have he : b ∘ wardSphereChartLift s =ᶠ[𝓝 u] c ∘ wardSphereChartLift s := by
    filter_upwards [isOpen_ball.mem_nhds (inside hu)] with v hv
    exact h (atlasLift_sphere s hv)
  exact (he.iteratedFDeriv ℝ n).eq_of_nhds

theorem atlasNorm_congr {b c : E → ℝ} (h : EqOn b c (sphere (0:E) 1)) :
    atlasNorm b = atlasNorm c := by
  have setEq : atlasValues b = atlasValues c := by
    ext r
    constructor
    · rintro ⟨s,n,hn,u,hu,rfl⟩
      exact ⟨s,n,hn,u,hu,congrArg norm (lift_congr h s u hu n)⟩
    · rintro ⟨s,n,hn,u,hu,rfl⟩
      exact ⟨s,n,hn,u,hu,congrArg norm (lift_congr h.symm s u hu n)⟩
  exact congrArg sSup setEq

private theorem unitSubset : sphere (0:E) 1 ⊆ {ξ : E | ξ ≠ 0} := by
  intro x hx h0
  simpa [h0] using mem_sphere_zero_iff_norm.mp hx

/-- One bound works for every spherical test, every chart, and every
order in the defining supremum. -/
private theorem forward :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : E → ℝ, ContDiffOn ℝ ∞ b (sphere (0:E) 1) →
      ∀ r ∈ atlasValues b, r ≤ C * angularNorm b := by
  obtain ⟨C,hC,h⟩ := atlasChainBound 103 wardSphereChartLift (fun _ => 1)
    (isCompact_closedBall (0 : EndpointAngle) (9/10)) isOpen_ball inside
    wardSphereChartLift_smooth contDiffOn_const
  refine ⟨C,hC,?_⟩
  rintro b sm _ ⟨s,n,hn,u,hu,rfl⟩
  have hs := atlasLift_sphere s (inside hu)
  have se := sphereExtension_smooth sm
  have bound := h s u hu {ξ : E | ξ ≠ 0} isOpen_ne (unitSubset hs)
    (sphereExtension b) se (angularNorm b) (sphereJetWeight_nonneg 103 _)
    (fun j hj => le_sphereJetWeight se j hj _ hs) n hn
  rw [← lift_congr (sphereExtension_on b) s u hu n]
  simpa only [one_mul,Function.comp_def] using bound

theorem atlasValues_bddAbove {b : E → ℝ} (sm : ContDiffOn ℝ ∞ b (sphere (0:E) 1)) :
    BddAbove (atlasValues b) := by
  obtain ⟨C,_,h⟩ := forward
  exact ⟨C * angularNorm b,fun _ hr => h b sm _ hr⟩

theorem le_atlasNorm {b : E → ℝ} (sm : ContDiffOn ℝ ∞ b (sphere (0:E) 1))
    (s : WardSphereChart) (n : ℕ) (hn : n ≤ 103)
    (u : EndpointAngle) (hu : u ∈ closedBall (0 : EndpointAngle) (9/10)) :
    ‖iteratedFDeriv ℝ n (b ∘ wardSphereChartLift s) u‖ ≤ atlasNorm b :=
  le_csSup (atlasValues_bddAbove sm) ⟨s,n,hn,u,hu,rfl⟩

theorem atlasNorm_le_angularNorm :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : E → ℝ, ContDiffOn ℝ ∞ b (sphere (0:E) 1) →
      atlasNorm b ≤ C * angularNorm b := by
  obtain ⟨C,hC,h⟩ := forward
  exact ⟨C,hC,fun b sm => Real.sSup_le (h b sm)
    (mul_nonneg hC (sphereJetWeight_nonneg 103 _))⟩

theorem angularNorm_le_atlasNorm :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : E → ℝ, ContDiffOn ℝ ∞ b (sphere (0:E) 1) →
      angularNorm b ≤ C * atlasNorm b := by
  have hp : ContDiffOn ℝ ∞ (fun x : E => ‖x‖) {x : E | x ≠ 0} :=
    contDiffOn_id.norm ℝ (fun _ hx => hx)
  obtain ⟨C,hC,h⟩ := atlasChainBound 103 atlasCoordinates (fun x : E => ‖x‖)
    (isCompact_sphere (0:E) 1) isOpen_ne unitSubset atlasCoordinates_smooth hp
  refine ⟨C,hC,fun b sm => sphereJetWeight_le (mul_nonneg hC (atlasNorm_nonneg b)) ?_⟩
  intro n hn ξ hξ
  obtain ⟨s,hi,recover⟩ := atlasCover ξ hξ
  have hu := ball_subset_closedBall hi
  have hs : ContDiffOn ℝ ∞ (b ∘ wardSphereChartLift s) (ball (0:EndpointAngle) 1) :=
    sm.comp (wardSphereChartLift_smooth s) (atlasLift_sphere s)
  rw [((recover b).iteratedFDeriv ℝ n).eq_of_nhds]
  exact h s ξ hξ _ isOpen_ball (inside hu) _ hs (atlasNorm b) (atlasNorm_nonneg b)
    (fun j hj => le_atlasNorm sm s j hj _ hu) n hn

/-- A single numerical constant compares both C¹⁰³ norms for all smooth
real spherical data. No parity condition or lower bound on the norm is imposed. -/
theorem atlasNorm_equiv :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b : E → ℝ, ContDiffOn ℝ ∞ b (sphere (0:E) 1) →
      angularNorm b ≤ C * atlasNorm b ∧ atlasNorm b ≤ C * angularNorm b := by
  obtain ⟨A,_,hA⟩ := angularNorm_le_atlasNorm
  obtain ⟨B,_,hB⟩ := atlasNorm_le_angularNorm
  refine ⟨max 1 (max A B), le_max_left _ _, fun b sm => ⟨?_,?_⟩⟩
  · exact (hA b sm).trans (mul_le_mul_of_nonneg_right
      ((le_max_left A B).trans (le_max_right _ _)) (atlasNorm_nonneg b))
  · exact (hB b sm).trans (mul_le_mul_of_nonneg_right
      ((le_max_right A B).trans (le_max_right _ _)) (sphereJetWeight_nonneg 103 _))

end AnalysisFormalization.Analysis.CapProfileAtlas

end
