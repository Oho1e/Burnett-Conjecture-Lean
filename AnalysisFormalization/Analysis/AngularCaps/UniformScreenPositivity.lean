module

public import AnalysisFormalization.Analysis.AngularCaps.UniformNullCompanion
public import AnalysisFormalization.Algebra.MinkowskiNull

@[expose] public section

/-! # Positivity on the screen of a paired null frame -/

set_option autoImplicit false
set_option maxHeartbeats 12500000

noncomputable section

namespace AnalysisFormalization.Analysis.ProjectiveNullCaps

open Set Finset Metric
open scoped BigOperators
open AnalysisFormalization.RicciSymbol

def screenOrthogonal (m : Form) (w n x : Vec) : Prop :=
  pairing m w x = 0 ∧ pairing m n x = 0

private theorem quadratic_eq_symbolNorm (m : Form) (x : Vec) :
    quadratic m x = symbolNorm m (fun i => x i) := by
  simp only [quadratic, pairing, rowValue, symbolNorm, Finset.sum_mul]
  exact Finset.sum_comm

private def inLorentzFrame {m : Form} (f : TensorFrame.LorentzFrame m) (x : Vec) : Covector :=
  TensorFrame.covector f.components (fun i => x i)

private theorem quadratic_lorentz_coordinates {m : Form} (f : TensorFrame.LorentzFrame m) (x : Vec) :
    quadratic m x = -(inLorentzFrame f x 0) ^ 2 + (inLorentzFrame f x 1) ^ 2 +
      (inLorentzFrame f x 2) ^ 2 + (inLorentzFrame f x 3) ^ 2 := by
  conv_lhs => rw [quadratic_eq_symbolNorm, ← f.inverseMetric_eq, TensorFrame.symbolNorm_transform]
  exact MinkowskiNull.symbolNorm_eq_coordinates _

private theorem temporal_sub_smul {m : Form} (f : TensorFrame.LorentzFrame m) (z t : Vec) (a : ℝ) :
    inLorentzFrame f (z - a • t) 0 = inLorentzFrame f z 0 - a * inLorentzFrame f t 0 := by
  simp only [inLorentzFrame, TensorFrame.covector, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The quadratic form is positive on nonzero vectors orthogonal to
both null axes with mixed pairing `-1/2`. -/
theorem screen_quadratic_pos {m : Form} (f : TensorFrame.LorentzFrame m) {w n z : Vec}
    (hw : w ∈ unitNull m) (hn : complementaryNullAxis m w n)
    (hzScreen : screenOrthogonal m w n z) (hz : z ≠ 0) :
    0 < quadratic m z := by
  have hSym := lorentzFrame_symm f
  let t := w + n
  have timelike : quadratic m t = -1 := by
    simp only [t, quadratic_add hSym, hw.2, hn.1, hn.2]
    norm_num
  have pair_zt : pairing m z t = 0 := by
    rw [pairing_symm hSym z t]
    simp only [t, pairing_add_left, hzScreen.1, hzScreen.2, add_zero]
  have time_ne : inLorentzFrame f t 0 ≠ 0 := by
    intro time_zero
    have coordinates := quadratic_lorentz_coordinates f t
    rw [timelike, time_zero] at coordinates
    nlinarith only [coordinates, sq_nonneg (inLorentzFrame f t 1), sq_nonneg (inLorentzFrame f t 2),
      sq_nonneg (inLorentzFrame f t 3)]
  let a := inLorentzFrame f z 0 / inLorentzFrame f t 0
  let u := z - a • t
  have u_time_zero : inLorentzFrame f u 0 = 0 := by
    change inLorentzFrame f (z - a • t) 0 = 0
    rw [temporal_sub_smul]
    dsimp only [a]
    rw [div_mul_cancel₀ _ time_ne, sub_self]
  have u_nonneg : 0 ≤ quadratic m u := by
    rw [quadratic_lorentz_coordinates f, u_time_zero]
    positivity
  have decompose : quadratic m u = quadratic m z - a ^ 2 := by
    simp only [u, quadratic_sub hSym, quadratic_smul, pairing_smul_right, timelike, pair_zt]
    ring
  have z_nonneg : 0 ≤ quadratic m z := by linarith only [decompose, u_nonneg, sq_nonneg a]
  refine lt_of_le_of_ne z_nonneg fun q_zero => ?_
  have w_ne : w ≠ 0 := by
    intro zero_w
    have norm_w := hw.1
    simp [zero_w] at norm_w
  obtain ⟨s, parallel⟩ := lorentzFrame_nullLinesUnique f w z w_ne hw.2 q_zero.symm hzScreen.1
  have pair_nw : pairing m n w = -1 / 2 := (pairing_symm hSym n w).trans hn.2
  have pair_nz := hzScreen.2
  rw [parallel, pairing_smul_right, pair_nw] at pair_nz
  have zero_s : s = 0 := by linarith only [pair_nz]
  exact hz (by simp [parallel, zero_s])

private abbrev ScreenData := Form × Vec × Vec × Vec

private def positiveScreenConfigurations (K : Set Form) (L : ℝ) : Set ScreenData :=
  (K ×ˢ (sphere (0 : Vec) 1 ×ˢ (closedBall (0 : Vec) L ×ˢ sphere (0 : Vec) 1))) ∩
    ({z | quadratic z.1 z.2.1 = 0}
      ∩ ({z | quadratic z.1 z.2.2.1 = 0}
      ∩ ({z | pairing z.1 z.2.1 z.2.2.1 = -1 / 2}
      ∩ ({z | pairing z.1 z.2.1 z.2.2.2 = 0}
      ∩ {z | pairing z.1 z.2.2.1 z.2.2.2 = 0}))))

private theorem positiveScreenConfigurations_compact {K : Set Form} (hK : IsCompact K) (L : ℝ) :
    IsCompact (positiveScreenConfigurations K L) := by
  have m : Continuous (fun x : ScreenData => x.1) := continuous_fst
  have w : Continuous (fun x : ScreenData => x.2.1) := continuous_snd.fst
  have n : Continuous (fun x : ScreenData => x.2.2.1) := continuous_snd.snd.fst
  have z : Continuous (fun x : ScreenData => x.2.2.2) := continuous_snd.snd.snd
  have compact_coordinates :=
    hK.prod ((isCompact_sphere (0 : Vec) 1).prod ((isCompact_closedBall (0 : Vec) L).prod (isCompact_sphere (0 : Vec) 1)))
  apply compact_coordinates.inter_right
  exact (isClosed_eq (continuous_pairing_family m w w) continuous_const).inter
    ((isClosed_eq (continuous_pairing_family m n n) continuous_const).inter
    ((isClosed_eq (continuous_pairing_family m w n) continuous_const).inter
    ((isClosed_eq (continuous_pairing_family m w z) continuous_const).inter
      (isClosed_eq (continuous_pairing_family m n z) continuous_const))))

/-- The screen has a common positive quadratic lower bound on unit vectors
over the compact form family and all bounded choices of a complementary axis. -/
theorem exists_uniform_unitScreen_quadratic_lower {K : Set Form} (hK : IsCompact K)
    (hFrame : ∀ m ∈ K, Nonempty (TensorFrame.LorentzFrame m)) (L : ℝ) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ m ∈ K, ∀ w ∈ unitNull m, ∀ n : Vec,
      complementaryNullAxis m w n → ‖n‖ ≤ L → ∀ x : Vec,
      ‖x‖ = 1 → screenOrthogonal m w n x → ℓ ≤ quadratic m x := by
  let S := positiveScreenConfigurations K L
  have member (m : Form) (hm : m ∈ K) (w : Vec) (hw : w ∈ unitNull m) (n : Vec)
      (hn : complementaryNullAxis m w n) (norm_n : ‖n‖ ≤ L) (x : Vec) (norm_x : ‖x‖ = 1)
      (orthogonal : screenOrthogonal m w n x) : (m, w, n, x) ∈ S :=
    ⟨⟨hm, by simpa only [mem_sphere, dist_zero_right] using hw.1,
      by simpa only [mem_closedBall, dist_zero_right] using norm_n,
      by simpa only [mem_sphere, dist_zero_right] using norm_x⟩,
      hw.2, hn.1, hn.2, orthogonal.1, orthogonal.2⟩
  by_cases has_configuration : S.Nonempty
  · have continuous_quadratic : Continuous (fun z : ScreenData => quadratic z.1 z.2.2.2) :=
      continuous_pairing_family continuous_fst continuous_snd.snd.snd continuous_snd.snd.snd
    obtain ⟨z, hz, minimum⟩ :=
      (positiveScreenConfigurations_compact hK L).exists_isMinOn has_configuration continuous_quadratic.continuousOn
    have null_w : z.2.1 ∈ unitNull z.1 :=
      ⟨by simpa only [mem_sphere, dist_zero_right] using hz.1.2.1, hz.2.1⟩
    have companion : complementaryNullAxis z.1 z.2.1 z.2.2.1 := ⟨hz.2.2.1, hz.2.2.2.1⟩
    have screen : screenOrthogonal z.1 z.2.1 z.2.2.1 z.2.2.2 := ⟨hz.2.2.2.2.1, hz.2.2.2.2.2⟩
    have unit_x : ‖z.2.2.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1.2.2.2
    have x_ne : z.2.2.2 ≠ 0 := fun zero_x => by simp [zero_x] at unit_x
    have positive : 0 < quadratic z.1 z.2.2.2 :=
      (hFrame z.1 hz.1.1).elim fun f => screen_quadratic_pos f null_w companion screen x_ne
    have min_bound (y : ScreenData) (hy : y ∈ S) : quadratic z.1 z.2.2.2 ≤ quadratic y.1 y.2.2.2 :=
      (isMinOn_iff.mp minimum) y hy
    exact ⟨quadratic z.1 z.2.2.2, positive, fun m hm w hw n hn norm_n x norm_x orthogonal =>
      min_bound (m, w, n, x) (member m hm w hw n hn norm_n x norm_x orthogonal)⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    intro m hm w hw n hn norm_n x norm_x orthogonal
    exact (has_configuration ⟨(m, w, n, x), member m hm w hw n hn norm_n x norm_x orthogonal⟩).elim

end AnalysisFormalization.Analysis.ProjectiveNullCaps
