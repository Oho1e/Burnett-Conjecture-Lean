module

public import AnalysisFormalization.Analysis.PrincipalEnergy.Density.CompactCutoffCommutator
public import AnalysisFormalization.Analysis.PrincipalEnergy.Energy.CompactFiniteMultiplier
public import AnalysisFormalization.Analysis.PrincipalEnergy.Energy.DiagonalScalarFourier

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 9700000
noncomputable section

namespace AnalysisFormalization.Analysis.CarlesonEmbedding

open MeasureTheory Filter Set Function AnalysisFormalization.Fourier AnalysisFormalization.Analysis.FirstOrderDyadic
open AnalysisFormalization.Analysis.SymmetricEnergy (Op)
open scoped BigOperators ComplexConjugate InnerProductSpace ContDiff

def compactFieldTransfer {ι : Type*} (i j : ι) :
    CompactSchwartzComponents ι →ₗ[ℂ] CompactSchwartzComponents ι := by
  classical
  exact
    { toFun := fun f => ⟨fun k => if k = i then f.val j else 0, fun k => by
        by_cases h : k = i
        · simpa only [ite_eq_left h] using f.property j
        · change HasCompactSupport ((if k = i then f.val j else 0 : SchwartzMap Space ℂ) : Space → ℂ)
          rw [ite_eq_right h]
          change HasCompactSupport (0 : Space → ℂ)
          exact HasCompactSupport.zero⟩
      map_add' := fun f g => by
        apply Subtype.ext
        funext k
        change (if k=i then f.val j + g.val j else 0) = (if k=i then f.val j else 0) + (if k=i then g.val j else 0)
        by_cases h : k=i <;> simp [h]
      map_smul' := fun c f => by
        apply Subtype.ext
        funext k
        change (if k=i then c • f.val j else 0) = c • (if k=i then f.val j else 0)
        by_cases h : k=i <;> simp [h] }

theorem compactFieldTransfer_apply {ι : Type*} (i j k : ι) (f : CompactSchwartzComponents ι) :
    (compactFieldTransfer i j f).val k = by classical exact if k=i then f.val j else 0 := by
  rfl

theorem compactFieldTransfer_norm_le {ι : Type*} [Fintype ι] (i j : ι) (u : CompactMatrixTest ι) :
    ‖compactTransportOp (compactFieldTransfer i j) u‖ ≤ ‖u‖ := by
  classical
  obtain ⟨f, rfl⟩ := (compactMatrixTestEquiv ι).surjective u
  rw [compactTransportOp_apply, compactMatrixTestEquiv_norm, compactMatrixTestEquiv_norm]
  have hEq : matrixSchwartzL2Norm (compactFieldTransfer i j f).val = ‖(f.val j).toLp 2 volume‖ := by
    unfold matrixSchwartzL2Norm
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [compactFieldTransfer_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ h
      have hzero : (0 : SchwartzMap Space ℂ).toLp 2 volume = 0 :=
        map_zero (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Space))
      rw [ite_eq_right h, hzero, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  rw [hEq]
  exact PiLp.norm_apply_le (WithLp.toLp 2 (fun k => (f.val k).toLp 2 volume)) j

theorem compactFiniteMultiplier_eq_sum_fieldTransfer {ι : Type*} [Fintype ι]
    (r : ι → ι → Space → ℂ) (hr : ∀ i j, ContDiff ℝ ∞ (r i j)) :
    compactTransportOp (compactFiniteMultiplier r hr) = ∑ i, ∑ j,
      compactTransportOp (compactFieldTransfer i j) * compactTransportOp (compactScalarMultiplier (r i j) (hr i j)) := by
  classical
  apply LinearMap.ext
  intro u
  obtain ⟨f, rfl⟩ := (compactMatrixTestEquiv ι).surjective u
  simp only [LinearMap.sum_apply, mul_apply_eq_comp, compactTransportOp_apply, ← map_sum]
  apply congrArg (compactMatrixTestEquiv ι)
  apply Subtype.ext
  funext k
  ext x
  let evaluate := (BoundedContinuousFunction.evalCLM ℂ x).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ Space ℂ)
  let eval : CompactSchwartzComponents ι →ₗ[ℂ] ℂ :=
    evaluate.toLinearMap.comp ((LinearMap.proj (R := ℂ) k).comp (compactSchwartzComponents ι).subtype)
  have hEval (v : CompactSchwartzComponents ι) : eval v = v.val k x := rfl
  change (compactFiniteMultiplier r hr f).val k x =
    eval (∑ i, ∑ j, compactFieldTransfer i j (compactScalarMultiplier (r i j) (hr i j) f))
  simp only [compactFiniteMultiplier_apply, map_sum]
  simp only [hEval]
  symm
  rw [Finset.sum_eq_single k]
  · simp only [compactFieldTransfer_apply, ite_true, compactScalarMultiplier_apply]
  · intro i _ hi
    simp [compactFieldTransfer_apply, Ne.symm hi]
  · intro h
    exact (h (Finset.mem_univ k)).elim

theorem compactCutoffFourier_eq_diagonal_entries {ι : Type*} [Fintype ι]
    {a : Space → Space → ℂ} (ha : GlobalMatrixSymbolData (diagonalOrderOneSymbol (ι := ι) a))
    (p q : SchwartzMap Space ℂ) (f : CompactSchwartzComponents ι) (i : ι) (x : Space) :
    (compactCutoffActualFourier ha p q f).val i x =
      p x * firstOrderAction a (scalarSchwartzProduct q (f.val i)) x := by
  rw [compactCutoffActualFourier_apply, diagonalOrderOneSymbol_action]

theorem compactCutoffFourier_commutes_fieldTransfer {ι : Type*} [Fintype ι]
    {a : Space → Space → ℂ} (ha : GlobalMatrixSymbolData (diagonalOrderOneSymbol (ι := ι) a))
    (p q : SchwartzMap Space ℂ) (i j : ι) :
    let C := compactSchwartzMultiplier p * compactTransportOp (compactActualFourierOp ha) *
      compactSchwartzMultiplier q
    let E := compactTransportOp (compactFieldTransfer i j)
    C*E = E*C := by
  classical
  intro C E
  change _ * compactTransportOp (compactFieldTransfer i j) = compactTransportOp (compactFieldTransfer i j) * _
  change (compactSchwartzMultiplier p * compactTransportOp (compactActualFourierOp ha) * compactSchwartzMultiplier q) *
    compactTransportOp (compactFieldTransfer i j) = compactTransportOp (compactFieldTransfer i j) *
      (compactSchwartzMultiplier p * compactTransportOp (compactActualFourierOp ha) * compactSchwartzMultiplier q)
  rw [← compactCutoffActualFourier_transport]
  apply LinearMap.ext
  intro u
  obtain ⟨f, rfl⟩ := (compactMatrixTestEquiv ι).surjective u
  simp only [mul_apply_eq_comp, compactTransportOp_apply]
  apply congrArg (compactMatrixTestEquiv ι)
  apply Subtype.ext
  funext k
  ext x
  rw [compactCutoffFourier_eq_diagonal_entries, compactFieldTransfer_apply, compactFieldTransfer_apply]
  by_cases hk : k = i
  · rw [ite_eq_left hk, ite_eq_left hk, compactCutoffFourier_eq_diagonal_entries]
  · rw [ite_eq_right hk, ite_eq_right hk]
    have hq : scalarSchwartzProduct q 0 = 0 := by ext y; simp [scalarSchwartzProduct_apply]
    have hF : FrequencyOrderOne a := by
      have h := (ha.frequency i i).frequency
      simpa [diagonalOrderOneSymbol] using h
    have hz : firstOrderAction a (0 : SchwartzMap Space ℂ) x = 0 := by
      simpa only [smul_zero, sub_self, one_mul] using
        firstOrderAction_sub_smul a hF x (0 : SchwartzMap Space ℂ) 0 1
    rw [hq, hz, mul_zero, zero_apply]

end AnalysisFormalization.Analysis.CarlesonEmbedding
