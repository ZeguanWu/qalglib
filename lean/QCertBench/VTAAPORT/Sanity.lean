import QCertBench.VTAAPORT.Main

/-!
# Sanity check: the hypotheses of `Statement` are satisfiable

A one-stage instance with trivial work register: `U` swaps `|0,0⟩` and
`|1,1⟩` on `H_{C_0} ⊗ H_F`.  Then every branch halts at stage `0`
(`∑ p_j = 1`) and `p_succ = 1 > 0`.  So `Statement` is not vacuous.

`Statement2` and `Statement3` have the same hypotheses (item `VTAAPORT`), so this instance shows
that they are not vacuous either.
-/

open Matrix

namespace QCertBench.VTAAPORT

noncomputable section

open Classical

/-- The swap `(0,0) ↔ (1,1)` on `C_0 ⊗ F` (work register `Unit`). -/
def swapIdx : LocalIdx Unit ≃ LocalIdx Unit := Equiv.swap (0, 0, ()) (1, 1, ())

/-- Its permutation matrix. -/
def U0 : Matrix (LocalIdx Unit) (LocalIdx Unit) ℂ := fun r s => if r = swapIdx s then 1 else 0

lemma U0_mem : U0 ∈ unitaryGroup (LocalIdx Unit) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext s s'
  simp only [mul_apply, conjTranspose_apply, U0, one_apply]
  rw [Finset.sum_eq_single (swapIdx s)]
  · simp only [ite_true, star_one, one_mul, Equiv.apply_eq_iff_eq]
  · intro b _ hb; simp [hb]
  · simp

/-- The instance: one stage, oracle `U0`. -/
def Uinst : Fin 1 → Matrix.unitaryGroup (LocalIdx Unit) ℂ := fun _ => ⟨U0, U0_mem⟩

/-- The single label reached: clock qubit set, flag set. -/
def topIdx : Idx 1 Unit := (fun _ => 1, 1, ())

lemma finalState_inst :
    finalState (fun j => (Uinst j : Matrix (LocalIdx Unit) (LocalIdx Unit) ℂ)) =
      fun r => if r = topIdx then 1 else 0 := by
  have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
  have hpre : prefixOp (fun j => (Uinst j : Matrix (LocalIdx Unit) (LocalIdx Unit) ℂ)) 1 =
      stageOp U0 (⟨0, Nat.zero_lt_one⟩ : Fin 1) := by
    show (if h : 0 < 1 then stageOp ((Uinst ⟨0, h⟩ : Matrix (LocalIdx Unit) (LocalIdx Unit) ℂ))
      ⟨0, h⟩ else 1) * 1 = _
    rw [dite_eq_left Nat.zero_lt_one, Matrix.mul_one]; rfl
  funext r
  rw [finalState, hpre]
  have hcol : (stageOp U0 (⟨0, Nat.zero_lt_one⟩ : Fin 1) *ᵥ (ket0 : State 1 Unit)) r =
      stageOp U0 (⟨0, Nat.zero_lt_one⟩ : Fin 1) r zeroIdx := by
    simp only [mulVec, dotProduct, ket0]
    rw [Finset.sum_eq_single zeroIdx]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have hc1 : ctrl (⟨0, Nat.zero_lt_one⟩ : Fin 1) (zeroIdx : Idx 1 Unit).1 := fun i hi => rfl
  have hc2 : agree (⟨0, Nat.zero_lt_one⟩ : Fin 1) r.1 (zeroIdx : Idx 1 Unit).1 :=
    fun i hi => absurd (Subsingleton.elim _ _) hi
  rw [hcol, stageOp_apply, ite_eq_left hc1, ite_eq_left hc2]
  have hsw : swapIdx ((0 : Fin 2), (0 : Fin 2), ()) = ((1 : Fin 2), (1 : Fin 2), ()) := by
    simp [swapIdx]
  show (if (r.1 ⟨0, Nat.zero_lt_one⟩, r.2) = swapIdx ((0 : Fin 2), (0 : Fin 2), ()) then (1 : ℂ) else 0) = _
  rw [hsw]
  obtain ⟨c, f, u⟩ := r
  by_cases h : c ⟨0, Nat.zero_lt_one⟩ = 1 ∧ f = 1
  · have hr : (c, f, u) = topIdx := by
      obtain ⟨hc, hf⟩ := h
      simp only [topIdx, Prod.mk.injEq, hf, and_true]
      funext i; rw [Fin.fin_one_eq_zero i]; exact hc
    rw [ite_eq_left hr, ite_eq_left]
    exact Prod.ext h.1 (Prod.ext h.2 (Subsingleton.elim _ _))
  · have hr : (c, f, u) ≠ topIdx := by
      intro hr; apply h
      simp only [topIdx, Prod.mk.injEq] at hr
      exact ⟨congrFun hr.1 _, hr.2.1⟩
    rw [ite_eq_right hr, ite_eq_right]
    intro hh
    simp only [Prod.mk.injEq] at hh
    exact h ⟨hh.1, hh.2.1⟩

/-- All hypotheses of `Statement` hold for this instance (with `t = (1)`, `τ = 1`). -/
theorem hypotheses_satisfiable :
    let U' : Fin 1 → Matrix (LocalIdx Unit) (LocalIdx Unit) ℂ := fun j => Uinst j
    (∑ j, haltProb U' j = 1) ∧ tAvg U' (fun _ => 1) ≤ 1 ∧ 0 < pSucc U' := by
  intro U'
  have hfin := finalState_inst
  have hw : ∀ S : Set (Idx 1 Unit), topIdx ∈ S → weight S (finalState U') = 1 := by
    intro S hS
    rw [weight, hfin, Finset.sum_eq_single topIdx]
    · simp [hS]
    · intro b _ hb; simp [hb]
    · simp
  have hhalt : haltProb U' 0 = 1 := by
    have : haltProb U' 0 = weight {i | i.1 0 = 1} (finalState U') := rfl
    rw [this]; exact hw _ rfl
  have hps : pSucc U' = 1 := hw _ rfl
  refine ⟨by simp [hhalt], ?_, by rw [hps]; norm_num⟩
  simp [tAvg, hhalt]

end

end QCertBench.VTAAPORT
