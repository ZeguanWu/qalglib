import QCertBench.LKSPREP.Main
import QCertBench.LKSPREP.Sanity

/-!
# LKSPREP: checks with the proof

* **App. B.2.3** on three wires.
* **Fig. 1d at `N = 2`, `λ = 1`, `b = 1`, with the explicit `f x = x`** (`lookup_one`): from the label
  with the control on and index `1`, every outcome pattern leaves the output bit at `f 1 = 1`, and
  nothing else changed.
* **Table 2 at small sizes**: Fig. 1d's T count `0` at `N = 1`, `8` at `N = 2` with `λ = 1`, `92` at
  `N = 4`, `λ = 2`, `b = 3`.
* **State preparation at `N = 1` and `N = 2`**: the error bounds `2π/2^b` and `3π/2^b`; at `N = 2`,
  `λ = 1`, `b = 3`: 4 measurements and T count `17` on every outcome pattern.
-/

namespace QCertBench.LKSPREP

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH QCertBench.MBU QCertBench.QROM Matrix

noncomputable section

/-! ## App. B.2.3 -/

example : gateOp (toffT (0 : Fin 3) 1 2) = gateOp (toffC 0 1 2) :=
  (toffoli_circuit 3 0 1 2 (by decide) (by decide) (by decide)).1

/-! ## Fig. 1d at `N = 2`, `λ = 1`, `f x = x` -/

/-- `f : {0,1} → {0,1}`, `f x = x`, as one-bit words. -/
def fId : ℕ → Qubits 1 := fun x => ![if x = 1 then 1 else 0]

/-- The label with the control and the index wire on, every other wire at `0`. -/
def z1 : Qubits (stdSize 2 0 1) :=
  fun t => if (t : ℕ) = 0 ∨ (t : ℕ) = 1 then 1 else 0

lemma clog_two : Nat.clog 2 (numQ 2 0) = 1 := by
  norm_num [numQ]

lemma z1_idx : (stdLW 2 0 1).idx z1 = 1 := by
  simp only [LookupWires.idx, IterWires.val, pow_zero, mul_one]
  rw [toNat_fun_eq_range _ (fun ℓ => if ℓ = 0 then 1 else 0) (fun ℓ h => by
      have h' : ℓ < 1 := lt_of_lt_of_eq h clog_two
      have hl : ℓ = 0 := by omega
      subst hl
      simp [z1, stdLW]),
    toNat_fun_eq_range _ (fun _ => 0) (fun ℓ h => absurd h (Nat.not_lt_zero ℓ)), clog_two]
  simp

lemma z1_ctrl : z1 (stdLW 2 0 1).sel.ctrl = 1 := by
  simp [z1, stdLW]

lemma z1_anc : (stdLW 2 0 1).sel.AncillasZero (ket z1) := by
  intro j z hz
  rw [ket_apply, ite_eq_right]
  rintro rfl
  apply hz
  have hj : (j : ℕ) < 1 := lt_of_lt_of_eq j.isLt clog_two
  simp [z1, stdLW]
  omega

lemma z1_range : (stdLW 2 0 1).InRange (ket z1) := by
  intro z hz
  rw [ket_apply, ite_eq_right]
  rintro rfl
  rw [z1_idx] at hz
  omega

/-- **Fig. 1d writes `f 1 = 1`**: from `|z1⟩` (control on, index `1`), every outcome pattern leaves
`|z1⟩` with `f 1` added to the output register. -/
lemma lookup_one (bs : List (Fin 2)) (hbs : bs.length = ((stdLW 2 0 1).dirtyProg fId).measCount) :
    ((stdLW 2 0 1).dirtyProg fId).output bs (ket z1) = ket ((stdLW 2 0 1).xorOut (fId 1) z1) ∧
      (stdLW 2 0 1).xorOut (fId 1) z1 ((stdLW 2 0 1).out 0) = 1 := by
  set W := stdLW 2 0 1 with hW
  obtain ⟨-, o, -⟩ := dirty_lookup _ _ _ _ W fId (ket z1) (norm_ket _) z1_anc z1_range bs hbs
  refine ⟨?_, ?_⟩
  · ext z
    simp only [o z, ket_apply]
    by_cases hc : z W.sel.ctrl = 1
    · rw [if_pos hc]
      by_cases hz : z = W.xorOut (fId 1) z1
      · rw [if_pos hz, if_pos]
        rw [hz, W.idx_xorOut, z1_idx, W.xorOut_self]
      · rw [if_neg hz, if_neg]
        intro h
        apply hz
        have hi : W.idx z = 1 := by rw [← W.idx_xorOut (fId (W.idx z)) z, h, z1_idx]
        rw [← h, hi, W.xorOut_self]
    · rw [if_neg hc, if_neg (fun h => hc (by rw [h, z1_ctrl])), if_neg]
      intro h
      apply hc
      rw [h, show W.sel.ctrl = W.sel.ctrl from rfl,
        W.xorOut_off _ _ fun j => W.out_ctrl j, z1_ctrl]
  · rw [W.xorOut_out]
    simp [z1, W, stdLW, fId]

/-! ## Table 2 at small sizes -/

example {n : ℕ} (W : LookupWires n 1 0 1) (a : ℕ → Qubits 1) (bs : List (Fin 2))
    (h : bs.length = (W.dirtyProg a).measCount) : (W.dirtyProg a).tCount bs = 0 := by
  rw [(lookup_cost n 1 0 1 W a le_rfl).2.2.2.1 bs h]
  norm_num [numQ]

example {n : ℕ} (W : LookupWires n 2 0 1) (a : ℕ → Qubits 1) (bs : List (Fin 2))
    (h : bs.length = (W.dirtyProg a).measCount) : (W.dirtyProg a).tCount bs = 8 := by
  rw [(lookup_cost n 2 0 1 W a (by norm_num)).2.2.2.1 bs h]
  norm_num [numQ]

example {n : ℕ} (W : LookupWires n 4 1 3) (a : ℕ → Qubits 3) (bs : List (Fin 2))
    (h : bs.length = (W.dirtyProg a).measCount) : (W.dirtyProg a).tCount bs = 92 := by
  rw [(lookup_cost n 4 1 3 W a (by norm_num)).2.2.2.1 bs h]
  norm_num [numQ]

/-! ## State preparation at `N = 1` and `N = 2` -/

/-- `N = 1`: the error is at most `2π/2^b` (the phase alone). -/
example (b : ℕ) (a : Qubits 0 → ℂ) (ha : a ≠ 0) :
    ‖prepState b a - targetState a‖ ≤ 2 * Real.pi / 2 ^ b := by
  have := prep_error b ha
  simpa using this

/-- `N = 2`, `λ = 1`, `b = 3`, `a = (1, 1)`: within `3π/8`, with 4 measurements and T count
`17 = 16 + 1` (the phase gate `R_3` is `T`) on every outcome pattern. -/
example (bs : List (Fin 2)) (h : bs.length = (prepProg 1 3 0 0 (fun _ => 1)).measCount) :
    ‖prepState 3 (fun _ : Qubits 1 => (1 : ℂ)) - targetState (fun _ => 1)‖ ≤ 3 * Real.pi / 8 ∧
      (prepProg 1 3 0 0 (fun _ => 1)).measCount = 4 ∧
      (prepProg 1 3 0 0 (fun _ => 1)).tCount bs = 17 := by
  obtain ⟨hm, hT, -⟩ := state_prep_cost 1 3 0 0 (fun _ => 1) (Nat.zero_le 1)
  refine ⟨?_, ?_, ?_⟩
  · have := prep_error 3 (n := 1) (a := fun _ => (1 : ℂ)) (fun h => by
      have := congrFun h 0
      simp at this)
    norm_num at this ⊢
    linarith
  · rw [hm]
    simp [prepMeas, Finset.sum_range_succ]
  · rw [hT bs h]
    simp [lookupT, Finset.sum_range_succ]

end

end QCertBench.LKSPREP
