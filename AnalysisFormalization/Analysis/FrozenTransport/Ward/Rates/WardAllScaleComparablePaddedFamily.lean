module

public import AnalysisFormalization.Analysis.FrozenTransport.Ward.Rates.WardAllScaleUniformChartBudget
public import AnalysisFormalization.Analysis.FrozenTransport.Ward.WardAllScaleComparableTransfer

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 4600000

noncomputable section

namespace AnalysisFormalization.C02

open Set Metric MeasureTheory AnalysisFormalization.A02.FrequencySplit
open AnalysisFormalization.A05 AnalysisFormalization.A05.BoxFourier AnalysisFormalization.Analysis.CapFourier
open AnalysisFormalization.Analysis.ProjectiveNullCaps (comparableSlotWeight descendingProfile
  descendingProfile_contDiff descendingProfile_eq_one descendingProfile_eq_zero)
open scoped ContDiff

open AnalysisFormalization.C02.WardAllScaleUniformChartBudgetSupport (wardContinuousOn_frequencyJet)
namespace ComparablePadding

theorem wardSignedThird_smooth : ContDiff ℝ ∞ wardSignedThird := (contDiff_fst.add contDiff_snd).neg

def wardExtendedTriadSymbol (F : Joint → ℂ) : Joint → ℂ := by
  classical
  exact wardTriadDomain.piecewise F 0

theorem wardComparableSymbol_eq (ϑ : ℝ → ℝ) (κ : ℝ) (F : Joint → ℂ) (x : Joint) :
    wardComparableSymbol ϑ κ F x = (comparableSlotWeight ϑ κ x.1 x.2 (wardSignedThird x) : ℂ) *
      wardExtendedTriadSymbol F x := rfl

def WardAllScaleComparablePaddedFamilyAux.wardComparableBump (κ : ℝ) (p : E) : ℝ :=
  1 - descendingProfile (κ^2 / 64) (κ^2 / 16) (‖p‖^2)

open WardAllScaleComparablePaddedFamilyAux

theorem wardComparableBump_smooth (κ : ℝ) : ContDiff ℝ ∞ (wardComparableBump κ) :=
  contDiff_const.sub ((descendingProfile_contDiff _ _).comp (contDiff_norm_sq ℝ))

private theorem wardComparableBump_thresholds (κ : ℝ) (hκ : 0 < κ) : κ^2 / 64 < κ^2 / 16 := by
  nlinarith only [sq_pos_of_pos hκ]

theorem wardComparableBump_zero (κ : ℝ) (hκ : 0 < κ) (p : E) (hp : ‖p‖^2 ≤ κ^2 / 64) :
    wardComparableBump κ p = 0 := by
  rw [wardComparableBump, descendingProfile_eq_one (wardComparableBump_thresholds κ hκ) hp, sub_self]

private theorem wardComparableBump_one (κ : ℝ) (hκ : 0 < κ) (p : E) (hp : κ / 4 ≤ ‖p‖) :
    wardComparableBump κ p = 1 := by
  have hSq := pow_le_pow_left₀ (div_nonneg hκ.le (by norm_num)) hp 2
  have h : κ^2 / 16 ≤ ‖p‖^2 := by nlinarith only [hSq]
  rw [wardComparableBump, descendingProfile_eq_zero (wardComparableBump_thresholds κ hκ) h, sub_zero]

def wardComparableWindow (κ : ℝ) (x : Joint) : ℝ :=
  wardComparableBump κ x.1 * wardComparableBump κ x.2 * wardComparableBump κ (wardSignedThird x)

def wardComparableNearAxis (κ : ℝ) : Set Joint :=
  {x | ‖x.1‖^2 < κ^2 / 64 ∨ ‖x.2‖^2 < κ^2 / 64 ∨ ‖wardSignedThird x‖^2 < κ^2 / 64}

theorem wardComparableNearAxis_open (κ : ℝ) : IsOpen (wardComparableNearAxis κ) :=
  (isOpen_lt (continuous_fst.norm.pow 2) continuous_const).union
    ((isOpen_lt (continuous_snd.norm.pow 2) continuous_const).union
      (isOpen_lt (wardSignedThird_smooth.continuous.norm.pow 2) continuous_const))

theorem wardComparableNearAxis_of_not_mem (κ : ℝ) (hκ : 0 < κ) {x : Joint}
    (hx : x ∉ wardTriadDomain) : x ∈ wardComparableNearAxis κ := by
  have hPos : 0 < κ^2 / 64 := by positivity
  by_cases h₁ : x.1 = 0
  · exact Or.inl (by simpa only [h₁, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hPos)
  by_cases h₂ : x.2 = 0
  · exact Or.inr (Or.inl (by simpa only [h₂, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hPos))
  have h₃ : wardSignedThird x = 0 := by by_contra h; exact hx ⟨h₁,h₂,h⟩
  exact Or.inr (Or.inr (by simpa only [h₃, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hPos))

def wardComparablePaddedSymbol (ϑ : ℝ → ℝ) (κ : ℝ) (F : Joint → ℂ) (x : Joint) : ℂ :=
  (wardComparableWindow κ x : ℂ) * wardComparableSymbol ϑ κ F x

theorem wardComparablePaddedSymbol_agrees (ϑ : ℝ → ℝ)
    (hCut : ∀ t, 1 ≤ t → ϑ t = 0) (hFlat : ∀ t, 0 ≤ t → t ≤ 1 / 4 → ϑ t = 1)
    (κ : ℝ) (hκ : 0 < κ) (hSmall : κ < 1 / 16) (F : Joint → ℂ)
    (x : Joint) (hq : (1 / 2 : ℝ) ≤ ‖x.2‖) :
    wardComparablePaddedSymbol ϑ κ F x = wardComparableSymbol ϑ κ F x := by
  by_cases h : wardComparableSymbol ϑ κ F x = 0
  · simp only [wardComparablePaddedSymbol, h, mul_zero]
  have hc : comparableSlotWeight ϑ κ x.1 x.2 (wardSignedThird x) ≠ 0 := by
    intro hc
    exact h (by rw [wardComparableSymbol_eq, hc, Complex.ofReal_zero, zero_mul])
  have hq₀ : 0 < ‖x.2‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hq
  have hB := comparableSlotWeight_signed_triad_bounds hCut hFlat hκ hSmall (norm_pos_iff.mp hq₀) hc
  have hInner : κ / 4 ≤ κ / 2 * ‖x.2‖ := by linarith only [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ κ / 2)]
  have hP := hInner.trans hB.1.1
  have hR : κ / 4 ≤ ‖wardSignedThird x‖ := hInner.trans hB.2.1
  have hQ := (by linarith only [hSmall] : κ / 4 ≤ 1 / 2).trans hq
  simp only [wardComparablePaddedSymbol, wardComparableWindow, wardComparableBump_one κ hκ _ hP,
    wardComparableBump_one κ hκ _ hQ, wardComparableBump_one κ hκ _ hR, mul_one, Complex.ofReal_one, one_mul]

end ComparablePadding

open ComparablePadding (wardComparablePaddedSymbol wardComparableWindow wardComparableBump_smooth wardSignedThird_smooth wardComparableNearAxis wardComparableNearAxis_open wardComparableNearAxis_of_not_mem wardComparableBump_zero wardComparablePaddedSymbol_agrees wardComparableSymbol_eq wardExtendedTriadSymbol)

theorem wardComparablePaddedFamily_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (V : Set X) (hV : IsOpen V) (F : X × Joint → ℂ) (hF : ContDiffOn ℝ ∞ F (V ×ˢ wardTriadDomain))
    (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (κ : ℝ) (hκ : 0 < κ) :
    ContDiffOn ℝ ∞ (fun x : X × Joint => wardComparablePaddedSymbol ϑ κ (fun y => F (x.1,y)) x.2)
      (V ×ˢ (univ : Set Joint)) := by
  classical
  let P (x : X × Joint) := wardComparablePaddedSymbol ϑ κ (fun y => F (x.1,y)) x.2
  have hCutoff : ContDiffOn ℝ ∞ (fun x : Joint => (comparableSlotWeight ϑ κ x.1 x.2 (wardSignedThird x) : ℂ)) wardTriadDomain := by
    apply (wardComparableSymbol_smooth ϑ hϑ κ hκ.ne' (fun _ => 1) contDiffOn_const).congr
    intro x hx
    rw [wardComparableSymbol_eq, wardExtendedTriadSymbol, piecewise_eq_of_mem _ _ _ hx, mul_one]
  have hWindow : ContDiff ℝ ∞ (wardComparableWindow κ) :=
    (((wardComparableBump_smooth κ).comp contDiff_fst).mul ((wardComparableBump_smooth κ).comp contDiff_snd)).mul
      ((wardComparableBump_smooth κ).comp wardSignedThird_smooth)
  have hInner : ContDiffOn ℝ ∞ P (V ×ˢ wardTriadDomain) := by
    have hMap : MapsTo (fun x : X × Joint => x.2) (V ×ˢ wardTriadDomain) wardTriadDomain :=
      fun _ hx => hx.2
    have hs := hCutoff.comp contDiff_snd.contDiffOn hMap
    have hW : ContDiffOn ℝ ∞ (fun x : X × Joint => (wardComparableWindow κ x.2 : ℂ)) (V ×ˢ wardTriadDomain) :=
      (Complex.ofRealCLM.contDiff.comp (hWindow.comp contDiff_snd)).contDiffOn
    apply (hW.mul (hs.mul hF)).congr
    intro p hp
    unfold P wardComparablePaddedSymbol
    rw [wardComparableSymbol_eq, wardExtendedTriadSymbol, piecewise_eq_of_mem _ _ _ hp.2]
    rfl
  have hNear : ContDiffOn ℝ ∞ P (V ×ˢ wardComparableNearAxis κ) := by
    apply (contDiffOn_const (c := (0 : ℂ))).congr
    intro p hp
    have hzero : wardComparableWindow κ p.2 = 0 := by
      rcases hp.2 with h | h | h
      · simp only [wardComparableWindow, wardComparableBump_zero κ hκ _ h.le, zero_mul]
      · simp only [wardComparableWindow, wardComparableBump_zero κ hκ _ h.le, mul_zero, zero_mul]
      · simp only [wardComparableWindow, wardComparableBump_zero κ hκ _ h.le, mul_zero]
    unfold P wardComparablePaddedSymbol
    rw [hzero, Complex.ofReal_zero, zero_mul]
  intro p hp
  by_cases hx : p.2 ∈ wardTriadDomain
  · exact (hInner.contDiffAt ((hV.prod wardTriadDomain_open).mem_nhds ⟨hp.1,hx⟩)).contDiffWithinAt
  · exact (hNear.contDiffAt ((hV.prod (wardComparableNearAxis_open κ)).mem_nhds
      ⟨hp.1,wardComparableNearAxis_of_not_mem κ hκ hx⟩)).contDiffWithinAt

end AnalysisFormalization.C02
