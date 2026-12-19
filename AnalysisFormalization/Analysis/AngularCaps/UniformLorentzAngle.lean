module

public import AnalysisFormalization.Analysis.AngularCaps.LorentzNullLines
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 500000

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Set Metric
open scoped BigOperators RealInnerProductSpace

private abbrev OrthoData := Form × Vec × Vec

private def orthogonalUnitPairs (K : Set Form) : Set OrthoData :=
  (K ×ˢ (sphere (0 : Vec) 1 ×ˢ sphere (0 : Vec) 1)) ∩ {z | ⟪z.2.1,z.2.2⟫ = 0}

private theorem continuous_data_pairing :
    Continuous fun z : OrthoData => pairing z.1 z.2.1 z.2.2 := by
  have entry (i j : Index) : Continuous fun z : OrthoData => z.1 i j := by
    have row : Continuous fun z : OrthoData => z.1 i := (continuous_apply i).comp continuous_fst
    exact (continuous_apply j).comp row
  have coord (i : Index) : Continuous (fun x : Vec => x i) :=
    PiLp.continuous_apply 2 (fun _ : Index => ℝ) i
  unfold pairing rowValue
  refine continuous_finsetSum _ fun j _ => ?_
  exact (continuous_finsetSum _ fun i _ => (entry i j).mul
    ((coord i).comp (continuous_fst.comp continuous_snd))).mul
    ((coord j).comp (continuous_snd.comp continuous_snd))

private def absFormSize (z : OrthoData) : ℝ :=
  |quadratic z.1 z.2.1| + |pairing z.1 z.2.1 z.2.2| + |quadratic z.1 z.2.2|

private theorem continuous_absFormSize : Continuous absFormSize := by
  have quad {p : OrthoData → Vec} (hp : Continuous p) :
      Continuous (fun z : OrthoData => quadratic z.1 (p z)) := by
    let inputs (z : OrthoData) : OrthoData := (z.1, p z, p z)
    have inputsCont : Continuous inputs := continuous_fst.prodMk (hp.prodMk hp)
    change Continuous ((fun z : OrthoData => pairing z.1 z.2.1 z.2.2) ∘ inputs)
    exact continuous_data_pairing.comp inputsCont
  have first : Continuous (fun z : OrthoData => quadratic z.1 z.2.1) :=
    quad (p := fun z => z.2.1) (continuous_fst.comp continuous_snd)
  have second : Continuous (fun z : OrthoData => quadratic z.1 z.2.2) :=
    quad (p := fun z => z.2.2) (continuous_snd.comp continuous_snd)
  exact (first.abs.add continuous_data_pairing.abs).add second.abs

private theorem orthogonalUnitPairs_compact {K : Set Form} (hK : IsCompact K) :
    IsCompact (orthogonalUnitPairs K) := by
  have innerCont : Continuous (fun z : OrthoData => ⟪z.2.1,z.2.2⟫) :=
    continuous_inner.comp continuous_snd
  exact (hK.prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))).inter_right
    (isClosed_eq innerCont continuous_const)

private theorem orthogonalUnitPairs_absFormSize_pos {K : Set Form}
    (hUnique : ∀ m ∈ K, NullLinesUnique m) {z : OrthoData} (hz : z ∈ orthogonalUnitPairs K) :
    0 < absFormSize z := by
  obtain ⟨m, x, y⟩ := z
  have hx : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1.2.1
  have hy : ‖y‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1.2.2
  have x_ne : x ≠ 0 := by
    intro x_zero
    simp [x_zero] at hx
  by_contra! nonpos
  change |quadratic m x| + |pairing m x y| + |quadratic m y| ≤ 0 at nonpos
  have qx : quadratic m x = 0 := abs_nonpos_iff.mp (by
    linarith only [nonpos, abs_nonneg (pairing m x y), abs_nonneg (quadratic m y)])
  have qy : quadratic m y = 0 := abs_nonpos_iff.mp (by
    linarith only [nonpos, abs_nonneg (pairing m x y), abs_nonneg (quadratic m x)])
  have xy : pairing m x y = 0 := abs_nonpos_iff.mp (by
    linarith only [nonpos, abs_nonneg (quadratic m x), abs_nonneg (quadratic m y)])
  obtain ⟨c, hc⟩ := hUnique m hz.1.1 x y x_ne qx qy xy
  have orth : ⟪x,y⟫ = 0 := hz.2
  have c_zero : c = 0 := by
    simpa only [hc, real_inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow, mul_one] using orth
  have y_zero : y = 0 := hc.trans (by rw [c_zero, zero_smul])
  simp [y_zero] at hy

/-- Compactness and uniqueness of null lines give a common positive lower
bound for the three form values on orthogonal unit pairs. -/
theorem exists_uniform_orthogonal_absFormSize {K : Set Form} (hK : IsCompact K)
    (hUnique : ∀ m ∈ K, NullLinesUnique m) :
    ∃ a : ℝ, 0 < a ∧ ∀ m ∈ K, ∀ x y : Vec, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x,y⟫ = 0 →
      a ≤ |quadratic m x|+|pairing m x y|+|quadratic m y| := by
  have memPairs (m : Form) (hm : m ∈ K) (x y : Vec)
      (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (orth : ⟪x,y⟫ = 0) :
      (m, x, y) ∈ orthogonalUnitPairs K :=
    ⟨⟨hm, by simpa only [mem_sphere, dist_zero_right] using hx,
      by simpa only [mem_sphere, dist_zero_right] using hy⟩, orth⟩
  by_cases nonempty : (orthogonalUnitPairs K).Nonempty
  · obtain ⟨z, hz, hmin⟩ := (orthogonalUnitPairs_compact hK).exists_isMinOn nonempty
      continuous_absFormSize.continuousOn
    exact ⟨absFormSize z, orthogonalUnitPairs_absFormSize_pos hUnique hz,
      fun m hm x y hx hy hOrth => (isMinOn_iff.mp hmin) (m, x, y) (memPairs m hm x y hx hy hOrth)⟩
  · exact ⟨1, zero_lt_one, fun m hm x y hx hy hOrth =>
      (nonempty ⟨(m, x, y), memPairs m hm x y hx hy hOrth⟩).elim⟩

private theorem norm_smul_unitRep (x : Vec) (hx : x ≠ 0) : ‖x‖ • unitRep x = x := by
  rw [unitRep, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

private theorem absQuadratic_cancel_unitRep (m : Form) (x : Vec) (hx : x ≠ 0) :
    ‖x‖^2 * |quadratic m (unitRep x)| = |quadratic m x| := by
  calc
    _ = |‖x‖^2 * quadratic m (unitRep x)| := by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
    _ = |quadratic m (‖x‖ • unitRep x)| := by rw [quadratic_smul]
    _ = _ := by rw [norm_smul_unitRep x hx]

private theorem absPairing_cancel_unitRep (m : Form) (x y : Vec) (hx : x ≠ 0) (hy : y ≠ 0) :
    (‖x‖ * ‖y‖) * |pairing m (unitRep x) (unitRep y)| = |pairing m x y| := by
  have scaled :
      pairing m (‖x‖ • unitRep x) (‖y‖ • unitRep y) = ‖x‖ * (‖y‖ * pairing m (unitRep x) (unitRep y)) := by
    rw [pairing_smul_left, pairing_smul_right]
  have scaledAbs := congrArg abs scaled
  rw [norm_smul_unitRep x hx, norm_smul_unitRep y hy] at scaledAbs
  simpa only [abs_mul, abs_of_nonneg (norm_nonneg x), abs_of_nonneg (norm_nonneg y), mul_assoc]
    using scaledAbs.symm

private theorem orthogonal_absFormSize_scaled {m : Form} {a : ℝ}
    (hBound : ∀ x y : Vec, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x,y⟫ = 0 →
      a ≤ |quadratic m x|+|pairing m x y|+|quadratic m y|)
    (s d : Vec) (hOrth : ⟪s,d⟫ = 0) (hOrder : ‖d‖ ≤ ‖s‖) :
    a * ‖d‖^2 ≤ |quadratic m s| + |pairing m s d| + |quadratic m d| := by
  by_cases hd : d = 0
  · have lhs : a * ‖d‖^2 = 0 := by simp [hd]
    rw [lhs]
    positivity
  · have hs : s ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hd).trans_le hOrder)
    have orth : ⟪unitRep s, unitRep d⟫ = 0 := by
      simp only [unitRep, real_inner_smul_left, real_inner_smul_right, hOrth, mul_zero]
    have unitBound := hBound _ _ (norm_unitRep s hs) (norm_unitRep d hd) orth
    have sq_le := pow_le_pow_left₀ (norm_nonneg d) hOrder 2
    have prod_le : ‖d‖^2 ≤ ‖s‖ * ‖d‖ := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right hOrder (norm_nonneg d)
    calc
      _ ≤ (|quadratic m (unitRep s)| + |pairing m (unitRep s) (unitRep d)| +
          |quadratic m (unitRep d)|) * ‖d‖^2 :=
        mul_le_mul_of_nonneg_right unitBound (sq_nonneg _)
      _ ≤ ‖s‖^2 * |quadratic m (unitRep s)| +
          (‖s‖ * ‖d‖) * |pairing m (unitRep s) (unitRep d)| +
          ‖d‖^2 * |quadratic m (unitRep d)| := by
        have one := mul_le_mul_of_nonneg_right sq_le (abs_nonneg (quadratic m (unitRep s)))
        have two := mul_le_mul_of_nonneg_right prod_le (abs_nonneg (pairing m (unitRep s) (unitRep d)))
        linarith only [one, two]
      _ = _ := by rw [absQuadratic_cancel_unitRep m s hs, absPairing_cancel_unitRep m s d hs hd,
        absQuadratic_cancel_unitRep m d hd]

private theorem abs_two_mul (z : ℝ) : |2 * z| = 2 * |z| := by
  rw [abs_mul, abs_of_nonneg zero_le_two]

private theorem near_null_wedge_oriented {m : Form} (hm : Symmetric m) {a e : ℝ} (ha : 0 ≤ a)
    (hBound : ∀ x y : Vec, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x,y⟫ = 0 →
      a ≤ |quadratic m x|+|pairing m x y|+|quadratic m y|)
    {x y : Vec} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hSign : 0 ≤ ⟪x,y⟫) (hQx : |quadratic m x| ≤ e) (hQy : |quadratic m y| ≤ e) :
    a * projectiveWedgeSq x y ≤ 6 * (e + |pairing m x y|) := by
  have sum_diff_orth : ⟪x + y, x - y⟫ = 0 := by
    simp only [inner_add_left, inner_sub_right, real_inner_comm x y, real_inner_self_eq_norm_sq, hx, hy]
    ring
  have order : ‖x - y‖ ≤ ‖x + y‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [norm_add_sq_real, norm_sub_sq_real]
    linarith only [hSign])
  have formBound := orthogonal_absFormSize_scaled hBound (x + y) (x - y) sum_diff_orth order
  rw [quadratic_add hm, quadratic_sub hm, pairing_sum_difference hm] at formBound
  have quadraticSum := abs_add_le (quadratic m x) (quadratic m y)
  have plus : |quadratic m x + quadratic m y + 2 * pairing m x y| ≤
      |quadratic m x| + |quadratic m y| + 2 * |pairing m x y| := by
    have triangle := abs_add_le (quadratic m x + quadratic m y) (2 * pairing m x y)
    rw [abs_two_mul] at triangle
    linarith only [triangle, quadraticSum]
  have minus : |quadratic m x + quadratic m y - 2 * pairing m x y| ≤
      |quadratic m x| + |quadratic m y| + 2 * |pairing m x y| := by
    have triangle : |quadratic m x + quadratic m y - 2 * pairing m x y| ≤
        |quadratic m x + quadratic m y| + |2 * pairing m x y| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (quadratic m x + quadratic m y) (-(2 * pairing m x y))
    rw [abs_two_mul] at triangle
    linarith only [triangle, quadraticSum]
  have mixed : |quadratic m x - quadratic m y| ≤ |quadratic m x| + |quadratic m y| := by
    simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le (quadratic m x) (-quadratic m y)
  have wedge_le : projectiveWedgeSq x y ≤ ‖x - y‖^2 := by
    simpa only [projectiveWedgeSq, hx, hy, one_pow, mul_one, div_one, projectiveDist, min_eq_left order]
      using (coordinateWedgeSq_compare_projectiveDist hx hy).2
  exact (mul_le_mul_of_nonneg_left wedge_le ha).trans
    (by linarith only [formBound, plus, minus, mixed, hQx, hQy, abs_nonneg (pairing m x y)])

private theorem near_null_wedge_unit {m : Form} (hm : Symmetric m) {a e : ℝ} (ha : 0 ≤ a)
    (hBound : ∀ x y : Vec, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x,y⟫ = 0 →
      a ≤ |quadratic m x|+|pairing m x y|+|quadratic m y|)
    {x y : Vec} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hQx : |quadratic m x| ≤ e) (hQy : |quadratic m y| ≤ e) :
    a * projectiveWedgeSq x y ≤ 6 * (e + |pairing m x y|) := by
  by_cases sign : 0 ≤ ⟪x,y⟫
  · exact near_null_wedge_oriented hm ha hBound hx hy sign hQx hQy
  · have flipped : 0 ≤ ⟪x,-y⟫ := by
      rw [inner_neg_right]
      exact neg_nonneg.mpr (lt_of_not_ge sign).le
    have bound := near_null_wedge_oriented hm ha hBound hx (by simpa only [norm_neg] using hy)
      flipped hQx (by simpa only [quadratic_neg] using hQy)
    simpa only [projectiveWedgeSq_neg_right, pairing_neg_right, abs_neg] using bound

/-- On a compact Lorentz family, the near-null errors and the normalized
absolute mixed form jointly control the squared projective angle. -/
theorem exists_uniform_projectiveWedgeSq_le_nearNullPairing {K : Set Form} (hK : IsCompact K)
    (hFrame : ∀ m ∈ K, Nonempty (AnalysisFormalization.RicciSymbol.TensorFrame.LorentzFrame m)) :
    ∃ A : ℝ, 0 < A ∧ ∀ m ∈ K, ∀ x y : Vec, x ≠ 0 → y ≠ 0 →
      ∀ e : ℝ, |quadratic m x| ≤ e*‖x‖^2 → |quadratic m y| ≤ e*‖y‖^2 →
      projectiveWedgeSq x y ≤ A*(e+|pairing m x y|/(‖x‖*‖y‖)) := by
  obtain ⟨a, ha, hBound⟩ :=
    exists_uniform_orthogonal_absFormSize hK (fun m hm => (hFrame m hm).elim lorentzFrame_nullLinesUnique)
  refine ⟨6 / a, div_pos (by norm_num) ha, ?_⟩
  intro m hm x y hx hy e hQx hQy
  have normBound (u : Vec) (hu : u ≠ 0) (hQu : |quadratic m u| ≤ e * ‖u‖^2) :
      |quadratic m (unitRep u)| ≤ e := by
    apply (mul_le_mul_iff_of_pos_left (pow_pos (norm_pos_iff.mpr hu) 2)).mp
    rw [absQuadratic_cancel_unitRep m u hu, mul_comm (‖u‖^2) e]
    exact hQu
  have wedge : projectiveWedgeSq (unitRep x) (unitRep y) = projectiveWedgeSq x y := by
    rw [projectiveWedgeSq_eq_unitRep hx hy, projectiveWedgeSq, norm_unitRep x hx, norm_unitRep y hy]
    norm_num
  have pair :
      |pairing m (unitRep x) (unitRep y)| = |pairing m x y| / (‖x‖ * ‖y‖) := by
    apply (eq_div_iff (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)).ne').2
    rw [mul_comm, absPairing_cancel_unitRep m x y hx hy]
  have unit := near_null_wedge_unit ((hFrame m hm).elim lorentzFrame_symm) ha.le (hBound m hm)
    (norm_unitRep x hx) (norm_unitRep y hy) (normBound x hx hQx) (normBound y hy hQy)
  rw [wedge, pair] at unit
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ ha).mpr (by simpa only [mul_comm (projectiveWedgeSq x y) a] using unit)

end AnalysisFormalization.Analysis.ProjectiveNullCaps
