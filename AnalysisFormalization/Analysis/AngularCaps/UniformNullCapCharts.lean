module

public import AnalysisFormalization.Analysis.AngularCaps.NullScreenBasis

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 16000000

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Set
open scoped BigOperators

def UniformNullCapChartsAux.firstNullCoordinate : NullFrequencyCoordinates →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ (ℝ × NullScreenSpace)

open UniformNullCapChartsAux

def UniformNullCapChartsAux.secondNullCoordinate : NullFrequencyCoordinates →ₗ[ℝ] ℝ :=
  (LinearMap.fst ℝ ℝ NullScreenSpace).comp (LinearMap.snd ℝ ℝ (ℝ × NullScreenSpace))

def UniformNullCapChartsAux.screenCoordinate (j : Fin 2) : NullFrequencyCoordinates →ₗ[ℝ] ℝ :=
  (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) j).comp
    ((LinearMap.snd ℝ ℝ NullScreenSpace).comp (LinearMap.snd ℝ ℝ (ℝ × NullScreenSpace)))

def UniformNullCapChartsAux.assembleNullCoordinates {m : Form} {w n : Vec} (e : NullScreenAxes m w n) :
    NullFrequencyCoordinates →ₗ[ℝ] Vec :=
  firstNullCoordinate.smulRight w + secondNullCoordinate.smulRight n +
    (screenCoordinate 0).smulRight e.first + (screenCoordinate 1).smulRight e.second

theorem UniformNullCapChartsAux.assembleNullCoordinates_apply {m : Form} {w n : Vec} (e : NullScreenAxes m w n)
    (u : NullFrequencyCoordinates) :
    assembleNullCoordinates e u = u.1 • w + u.2.1 • n + u.2.2 0 • e.first + u.2.2 1 • e.second :=
  rfl

def UniformNullCapChartsAux.screenVector (a b : ℝ) : NullScreenSpace := WithLp.toLp 2 ![a,b]

@[simp] private theorem screenVector_first (a b : ℝ) : screenVector a b 0 = a := rfl
@[simp] private theorem screenVector_second (a b : ℝ) : screenVector a b 1 = b := rfl

private theorem screenVector_norm_sq (a b : ℝ) : ‖screenVector a b‖^2 = a^2 + b^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [screenVector_first, screenVector_second, Real.norm_eq_abs, sq_abs]

def UniformNullCapChartsAux.extractNullCoordinates {m : Form} {w n : Vec} (e : NullScreenAxes m w n)
    (x : Vec) : NullFrequencyCoordinates :=
  (-2 * pairing m n x, -2 * pairing m w x, screenVector (pairing m e.first x) (pairing m e.second x))

private theorem assembled_pairings {m : Form} (hSym : Symmetric m) {w n : Vec}
    (hw : w ∈ unitNull m) (hn : complementaryNullAxis m w n) (e : NullScreenAxes m w n)
    (u : NullFrequencyCoordinates) :
    pairing m w (assembleNullCoordinates e u) = -u.2.1 / 2 ∧
    pairing m n (assembleNullCoordinates e u) = -u.1 / 2 ∧
    pairing m e.first (assembleNullCoordinates e u) = u.2.2 0 ∧
    pairing m e.second (assembleNullCoordinates e u) = u.2.2 1 := by
  have pair_nw : pairing m n w = -1 / 2 := (pairing_symm hSym n w).trans hn.2
  have pair_first_w : pairing m e.first w = 0 := (pairing_symm hSym _ _).trans e.first_orthogonal.1
  have pair_first_n : pairing m e.first n = 0 := (pairing_symm hSym _ _).trans e.first_orthogonal.2
  have pair_second_w : pairing m e.second w = 0 := (pairing_symm hSym _ _).trans e.second_orthogonal.1
  have pair_second_n : pairing m e.second n = 0 := (pairing_symm hSym _ _).trans e.second_orthogonal.2
  have pair_second_first : pairing m e.second e.first = 0 :=
    (pairing_symm hSym _ _).trans e.mixed_zero
  have pair_ww : pairing m w w = 0 := hw.2
  have pair_nn : pairing m n n = 0 := hn.1
  have pair_first_first : pairing m e.first e.first = 1 := e.first_quadratic
  have pair_second_second : pairing m e.second e.second = 1 := e.second_quadratic
  simp only [assembleNullCoordinates_apply, pairing_add_right, pairing_smul_right,
    pair_ww, pair_nn, hn.2, pair_nw, e.first_orthogonal.1, e.first_orthogonal.2,
    e.second_orthogonal.1, e.second_orthogonal.2, pair_first_w, pair_first_n, pair_second_w,
    pair_second_n, pair_first_first, pair_second_second, e.mixed_zero, pair_second_first,
    mul_zero, mul_one, zero_add, add_zero, and_true]
  constructor <;> ring

theorem UniformNullCapChartsAux.extract_assemble {m : Form} (hSym : Symmetric m) {w n : Vec}
    (hw : w ∈ unitNull m) (hn : complementaryNullAxis m w n) (e : NullScreenAxes m w n) :
    Function.LeftInverse (extractNullCoordinates e) (assembleNullCoordinates e) := by
  intro u
  obtain ⟨pair_w, pair_n, pair_a, pair_b⟩ := assembled_pairings hSym hw hn e u
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change -2 * pairing m n (assembleNullCoordinates e u) = u.1
    rw [pair_n]
    ring
  · change -2 * pairing m w (assembleNullCoordinates e u) = u.2.1
    rw [pair_w]
    ring
  · change screenVector (pairing m e.first (assembleNullCoordinates e u))
      (pairing m e.second (assembleNullCoordinates e u)) = u.2.2
    rw [pair_a, pair_b]
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl

theorem UniformNullCapChartsAux.assembled_quadratic {m : Form} (hSym : Symmetric m) {w n : Vec}
    (hw : w ∈ unitNull m) (hn : complementaryNullAxis m w n) (e : NullScreenAxes m w n)
    (u : NullFrequencyCoordinates) :
    quadratic m (assembleNullCoordinates e u) = nullCoordinateQuadratic u := by
  obtain ⟨pair_w, pair_n, pair_a, pair_b⟩ := assembled_pairings hSym hw hn e u
  unfold quadratic
  conv_lhs => arg 2; rw [assembleNullCoordinates_apply]
  simp only [pairing_add_left, pairing_smul_left, pair_w, pair_n, pair_a, pair_b, nullCoordinateQuadratic]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- The chart uses the two normalized null axes and the orthonormal screen. -/
def constructNullCapChart {m : Form} (hSym : Symmetric m) {w n : Vec}
    (hw : w ∈ unitNull m) (hn : complementaryNullAxis m w n) (e : NullScreenAxes m w n) :
    NullCapChart m w := by
  let L := assembleNullCoordinates e
  have dimension : Module.finrank ℝ NullFrequencyCoordinates = Module.finrank ℝ Vec := by
    norm_num [NullFrequencyCoordinates, NullScreenSpace, Module.finrank_prod, Module.finrank_self,
      finrank_euclideanSpace_fin]
  let equivalence := (L.linearEquivOfInjective (extract_assemble hSym hw hn e).injective
    dimension).toContinuousLinearEquiv
  refine ⟨equivalence, ?_, assembled_quadratic hSym hw hn e⟩
  change assembleNullCoordinates e nullAxis = w
  simp [assembleNullCoordinates_apply, nullAxis]

private theorem constructNullCapChart_symm_apply {m : Form} (hSym : Symmetric m) {w n : Vec}
    (hw : w ∈ unitNull m) (hn : complementaryNullAxis m w n) (e : NullScreenAxes m w n)
    (x : Vec) : (constructNullCapChart hSym hw hn e).toFrequency.symm x = extractNullCoordinates e x := by
  let F := (constructNullCapChart hSym hw hn e).toFrequency
  have inverse := extract_assemble hSym hw hn e (F.symm x)
  change extractNullCoordinates e (F (F.symm x)) = F.symm x at inverse
  simpa only [F.apply_symm_apply] using inverse.symm

private theorem chart_forward_norm_bound {m : Form} (hSym : Symmetric m) {w n : Vec}
    (hw : w ∈ unitNull m) (hn : complementaryNullAxis m w n) (e : NullScreenAxes m w n)
    {L E : ℝ} (hN : ‖n‖ ≤ L) (hA : ‖e.first‖ ≤ E) (hB : ‖e.second‖ ≤ E) :
    ‖(constructNullCapChart hSym hw hn e).toFrequency.toContinuousLinearMap‖ ≤ 1 + L + 2 * E := by
  have L_nonneg := (norm_nonneg n).trans hN
  have E_nonneg := (norm_nonneg e.first).trans hA
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  change ‖assembleNullCoordinates e u‖ ≤ _
  rw [assembleNullCoordinates_apply]
  have screen_le (i : Fin 2) : ‖u.2.2 i‖ ≤ ‖u‖ :=
    (PiLp.norm_apply_le u.2.2 i).trans ((norm_snd_le u.2).trans (norm_snd_le u))
  have w_bound : ‖u.1 • w‖ ≤ ‖u‖ := by
    simpa only [norm_smul, hw.1, mul_one] using norm_fst_le u
  have n_bound : ‖u.2.1 • n‖ ≤ ‖u‖ * L := by
    rw [norm_smul]
    exact mul_le_mul ((norm_fst_le u.2).trans (norm_snd_le u)) hN (norm_nonneg _) (norm_nonneg _)
  have first_bound : ‖u.2.2 0 • e.first‖ ≤ ‖u‖ * E := by
    rw [norm_smul]
    exact mul_le_mul (screen_le 0) hA (norm_nonneg _) (norm_nonneg _)
  have second_bound : ‖u.2.2 1 • e.second‖ ≤ ‖u‖ * E := by
    rw [norm_smul]
    exact mul_le_mul (screen_le 1) hB (norm_nonneg _) (norm_nonneg _)
  calc
    _ ≤ (‖u.1 • w‖ + ‖u.2.1 • n‖ + ‖u.2.2 0 • e.first‖) + ‖u.2.2 1 • e.second‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖u‖ + ‖u‖ * L + ‖u‖ * E + ‖u‖ * E :=
      add_le_add (add_le_add (add_le_add w_bound n_bound) first_bound) second_bound
    _ = _ := by ring

private theorem screenVector_norm_le {a b M : ℝ} (hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    ‖screenVector a b‖ ≤ 2 * M := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two hM)).mp
  rw [screenVector_norm_sq]
  have square_a := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have square_b := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at square_a square_b
  nlinarith only [square_a, square_b, sq_nonneg M]

private theorem chart_inverse_norm_bound {m : Form} (hSym : Symmetric m) {w n : Vec}
    (hw : w ∈ unitNull m) (hn : complementaryNullAxis m w n) (e : NullScreenAxes m w n)
    {L E C : ℝ} (hL : 0 ≤ L) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hPair : ∀ x y : Vec, |pairing m x y| ≤ C * ‖x‖ * ‖y‖)
    (hN : ‖n‖ ≤ L) (hA : ‖e.first‖ ≤ E) (hB : ‖e.second‖ ≤ E) :
    ‖(constructNullCapChart hSym hw hn e).toFrequency.symm.toContinuousLinearMap‖ ≤
      2 * C * (1 + L + E) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖(constructNullCapChart hSym hw hn e).toFrequency.symm x‖ ≤ _
  rw [constructNullCapChart_symm_apply, extractNullCoordinates, Prod.norm_def, Prod.norm_def,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have pair_bound (v : Vec) {M : ℝ} (hv : ‖v‖ ≤ M) : |pairing m v x| ≤ C * M * ‖x‖ :=
    (hPair v x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hC) (norm_nonneg x))
  have enlarged (M : ℝ) (hle : M ≤ 1 + L + E) :
      2 * (C * M * ‖x‖) ≤ 2 * C * (1 + L + E) * ‖x‖ := by
    calc
      _ = 2 * C * M * ‖x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) (norm_nonneg x)
  have axis_bound (v : Vec) {M : ℝ} (hv : ‖v‖ ≤ M) (hle : M ≤ 1 + L + E) :
      |(-2 : ℝ) * pairing m v x| ≤ 2 * C * (1 + L + E) * ‖x‖ := by
    rw [abs_mul, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 2 from zero_le_two)]
    exact (mul_le_mul_of_nonneg_left (pair_bound v hv) zero_le_two).trans (enlarged M hle)
  have screen_bound := screenVector_norm_le (by positivity : 0 ≤ C * E * ‖x‖)
    (pair_bound e.first hA) (pair_bound e.second hB)
  exact max_le (axis_bound n hN (by linarith only [hE]))
    (max_le (axis_bound w hw.1.le (by linarith only [hL,hE]))
      (screen_bound.trans (enlarged E (by linarith only [hL]))))

/-- Both chart directions have a common norm bound on the compact Lorentz family. -/
theorem exists_uniform_nullCapCharts {K : Set Form} (hK : IsCompact K)
    (hFrame : ∀ m ∈ K, Nonempty (AnalysisFormalization.RicciSymbol.TensorFrame.LorentzFrame m))
    (hND : ∀ m ∈ K, Nondegenerate m) :
    ∃ B : ℝ, 0 < B ∧ ∀ m ∈ K, ∀ w ∈ unitNull m,
      ∃ F : NullCapChart m w, ‖F.toFrequency.toContinuousLinearMap‖ ≤ B ∧
        ‖F.toFrequency.symm.toContinuousLinearMap‖ ≤ B := by
  have symmetric (m : Form) (hm : m ∈ K) : Symmetric m := (hFrame m hm).elim lorentzFrame_symm
  obtain ⟨L, L_pos, complementary⟩ := exists_uniform_complementaryNullAxis hK symmetric hND
  obtain ⟨ℓ, ℓ_pos, screen_lower⟩ := exists_uniform_unitScreen_quadratic_lower hK hFrame L
  obtain ⟨C, C_pos, pair_bound⟩ := exists_uniform_pairing_norm_bound hK
  let E := 1 + 1 / ℓ
  have E_pos : 0 < E := by dsimp only [E]; positivity
  let B := max (1 + L + 2 * E) (2 * C * (1 + L + E))
  refine ⟨B, (show 0 < 1 + L + 2 * E by positivity).trans_le (le_max_left _ _), ?_⟩
  intro m hm w hw
  obtain ⟨n, hn, n_bounded⟩ := complementary m hm w hw
  obtain ⟨frame⟩ := hFrame m hm
  obtain ⟨axes⟩ := exists_nullScreenAxes frame hw hn
  have lower := screen_lower m hm w hw n hn n_bounded
  have first_bounded : ‖axes.first‖ ≤ E :=
    norm_le_of_screen_unit_quadratic ℓ_pos lower axes.first_orthogonal axes.first_quadratic
  have second_bounded : ‖axes.second‖ ≤ E :=
    norm_le_of_screen_unit_quadratic ℓ_pos lower axes.second_orthogonal axes.second_quadratic
  exact ⟨constructNullCapChart (symmetric m hm) hw hn axes,
    (chart_forward_norm_bound (symmetric m hm) hw hn axes n_bounded first_bounded second_bounded).trans
      (le_max_left _ _),
    (chart_inverse_norm_bound (symmetric m hm) hw hn axes L_pos.le E_pos.le C_pos.le
      (pair_bound m hm) n_bounded first_bounded second_bounded).trans (le_max_right _ _)⟩

end AnalysisFormalization.Analysis.ProjectiveNullCaps
