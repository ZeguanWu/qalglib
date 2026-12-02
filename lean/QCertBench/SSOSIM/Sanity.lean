import QCertBench.SSOSIM.Arith
import QCertBench.SSOSIM.Implement
import QCertBench.SSOQLSP.Sanity
import QCertBench.SSOHAM.Main
import QCertBench.AA.PhaseFromBit
import QCertBench.HAMSIM.Sanity
import QCertBench.BESPARSE.Basic

/-!
# SSOSIM: the hypotheses can hold together (Sanity)

* `data_hyps`: for **every** `n ≥ 0`, `κ ≥ 1` and `0 < ε < 1`, the public data of `Data` hold with `d = 1`, the
  one-qubit value code `bitCode` (values `0`, `1`) and genuine arithmetic circuits `M_x(j)`, `M_y(j)` at every
  schedule point `s^j ∈ [0, 1]` (`Arith.isArith_X`, `Arith.isArith_Y`; not only the corner `s = 1` of item
  SSOORACLE's Sanity, issue SSO-21);
* `hyps`: **all** hypotheses of `Ssosim` and `Ssogates` at once, for `n = 0` (`N = 1`), `d = 1`, `κ = 1`,
  `ε = 1/2`, `A = (1)`, `b = |0⟩`, the value oracle flipping the code qubit (the label of `1`), the identity as
  position oracle and `U_b`, and an implementation from `implementable`;
* `hyps_all` (added 2026-11-28, after the review of that date): **all** hypotheses of `Ssosim` and `Ssogates` at
  once, for **every** `n ≥ 0`, every `1 ≤ d ≤ 2^n`, every `κ ≥ 1`, every `0 < ε < 1` and every unitary `U_b`
  (with `b = U_b|0⟩`), with `A = 1`, the one-qubit code `bitCode`, the circuits of `Arith`, and the XOR oracles of item
  HAMSIM's Sanity (`xorFn`, `invM`): the value oracle XORs the bit `[j = i]`, the position oracle is
  `|j, l⟩ ↦ |j, l ⊕ j⟩`. Still not witnessed: matrices other than the identity, codes other than `bitCode`, and
  `p ≠ 1`.
-/

namespace QCertBench.SSOSIM.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.Query QCertBench.SSOSIM
open QCertBench.SSOORACLE (Box size access IsValXor)
open QCertBench.SSOSIM.Arith (bitCode arithW arithCM arithCircX arithCircY)

noncomputable section

/-- The circuit `M_x(j)` at the schedule point `s^j`. -/
def Mx (κ ε : ℝ) (j : ℕ) : Circuit Gate (((1 + 1 + 1) + 1) + arithW) :=
  arithCircX (sPt κ ε j)

/-- The circuit `M_y(j)` at the schedule point `s^j`. -/
def My (κ ε : ℝ) (j : ℕ) : Circuit Gate (((1 + 1 + 1) + 1) + arithW) :=
  arithCircY (sPt κ ε j)

/-- **The public data hold for every `n`, `κ ≥ 1`, `0 < ε < 1`** (with `d = 1`, `p = 1`). -/
theorem data_hyps (n : ℕ) {κ ε : ℝ} (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Data n 1 1 arithW arithCM bitCode κ ε (Mx κ ε) (My κ ε) := by
  refine ⟨le_rfl, Nat.one_le_two_pow, hκ, hε0, hε1, fun j hj => ?_⟩
  have hs := (SSOHAM.statement.2.2.2.2.2 κ (ε / 2) hκ (by linarith)).2.2.2.2.2.2.2.2 j
    (Finset.mem_Icc.1 hj).2
  exact ⟨Arith.isArith_X hs.1 hs.2, Arith.isArith_Y hs.1 hs.2⟩

/-- The oracles of the instance `n = 0`, `A = (1)`: the value oracle flips the code qubit (`1`'s label), the
position oracle and `U_b` are the identity. -/
def oracles : ∀ i, Op (size 0 1 i)
  | .val => Query.bitOracle (n := 0 + 0) (fun _ => 1)
  | .pos => 1
  | .ub => 1

lemma bitFlip_eq (j i : Qubits 0) (z : Qubits 1) :
    Query.bitFlip (n := 0 + 0) (fun _ => 1) (Fin.append (Fin.append j i) z) =
      Fin.append (Fin.append j i) (fun k => z k + 1) := by
  funext k
  have hk : k = Fin.natAdd (0 + 0) 0 := Fin.ext (by have := k.isLt; simp only [Fin.val_natAdd]; omega)
  subst hk
  simp only [Query.bitFlip, Query.target, Fin.append_right]
  rfl

lemma valXor : IsValXor bitCode (1 : Op 0) (oracles .val) := by
  refine ⟨AA.bitOracle_mem_unitaryGroup _, fun _ _ => fun _ => 1, fun j i => ⟨trivial, ?_⟩, fun j i z => ?_⟩
  · rw [Subsingleton.elim j i, Matrix.one_apply_eq]
    simp [bitCode]
  · show act (Query.bitOracle (n := 0 + 0) (fun _ => 1)) _ = _
    rw [AA.act_bitOracle_ket, bitFlip_eq]

lemma posOracle : Sparse.IsPositionOracle (s := 1) (1 : Op 0) (fun _ l => l) (oracles .pos) := by
  refine ⟨one_mem _, fun j l _ => by show act 1 _ = _; rw [act_one]; rfl, fun j => ⟨1, le_rfl, ?_, ?_, ?_⟩⟩
  · intro l l' _ _ _
    exact Subsingleton.elim l l'
  · intro l _
    rw [Subsingleton.elim j l, Matrix.one_apply_eq]
    exact one_ne_zero
  · intro k _
    exact ⟨k, by unfold CIRCUIT.toNat; simp, rfl⟩

/-- **All hypotheses of `Ssosim` and `Ssogates` hold together**: `n = 0`, `d = 1`, `p = 1`, `κ = 1`, `ε = 1/2`,
the circuits of `Arith` at every schedule point, an implementation of block `ssooracle`, `A = (1)` with the QLSP
promise, `b = |0⟩`, and the oracles `oracles`. -/
theorem hyps : ∃ I : Impl 0 1,
    Data 0 1 1 arithW arithCM bitCode 1 (1 / 2) (Mx 1 (1 / 2)) (My 1 (1 / 2)) ∧
      I.IsValid 1 arithCM bitCode 1 (1 / 2) ∧
      QLSP.IsQLSPMatrix 1 (1 : Op 0) ∧ ‖(ket 0 : State 0)‖ = 1 ∧ IsValXor bitCode (1 : Op 0) (oracles .val) ∧
      Sparse.IsPositionOracle (s := 1) (1 : Op 0) (fun _ l => l) (oracles .pos) ∧
      SSOLCU.IsU (oracles .ub) ∧ act (oracles .ub) (ket 0) = ket 0 := by
  have hD := data_hyps 0 le_rfl (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  obtain ⟨I, hI⟩ := implementable 0 1 1 arithW arithCM bitCode 1 (1 / 2) _ _ hD
  exact ⟨I, hD, hI, (SSOQLSP.Sanity.algorithm_hyps (n := 0) (ε := 1 / 2) le_rfl ⟨by norm_num, by norm_num⟩).2.1,
    norm_ket _, valXor, posOracle, one_mem _, by show act 1 _ = _; rw [act_one]; rfl⟩

/-! ## All hypotheses together for every `n`, `d`, `κ`, `ε` and `U_b` -/

/-- The public data for every `1 ≤ d ≤ 2^n`. -/
theorem data_hyps_all (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ 2 ^ n) {κ ε : ℝ} (hκ : 1 ≤ κ) (hε0 : 0 < ε)
    (hε1 : ε < 1) : Data n d 1 arithW arithCM bitCode κ ε (Mx κ ε) (My κ ε) :=
  ⟨hd, hdn, (data_hyps n hκ hε0 hε1).2.2⟩

/-- The label of the entry `[j = i]` of the identity matrix in `bitCode`. -/
def eqLab {n : ℕ} (j i : Qubits n) : Qubits 1 :=
  fun _ => if j = i then 1 else 0

/-- The label of the entry of the identity matrix, from the joined index registers. -/
def eqFn (n : ℕ) (z : Qubits (n + n)) : Qubits 1 :=
  eqLab (fun a => z (Fin.castAdd n a)) (fun a => z (Fin.natAdd n a))

lemma eqFn_append {n : ℕ} (j i : Qubits n) : eqFn n (Fin.append j i) = eqLab j i := by
  have e1 : (fun a => (Fin.append j i : Qubits (n + n)) (Fin.castAdd n a)) = j := funext (Fin.append_left j i)
  have e2 : (fun a => (Fin.append j i : Qubits (n + n)) (Fin.natAdd n a)) = i := funext (Fin.append_right j i)
  rw [eqFn, e1, e2]

/-- The oracles of the identity matrix on `n` qubits: the value oracle XORs the bit `[j = i]` into the code qubit,
the position oracle is `|j, l⟩ ↦ |j, l ⊕ j⟩` (item HAMSIM's Sanity), and `U_b = U`. -/
def oraclesAll {n : ℕ} (U : Op n) : ∀ i, Op (size n 1 i)
  | .val => HAMSIM.invM (HAMSIM.Sanity.xorFn (eqFn n))
  | .pos => HAMSIM.invM (HAMSIM.Sanity.xorFn fun j : Qubits n => j)
  | .ub => U

lemma valXor_all {n : ℕ} (U : Op n) : IsValXor bitCode (1 : Op n) (oraclesAll U .val) := by
  refine ⟨HAMSIM.invM_mem_unitaryGroup (HAMSIM.Sanity.xorFn_inv _), eqLab, fun j i => ⟨trivial, ?_⟩,
    fun j i z => ?_⟩
  · rw [Matrix.one_apply]
    by_cases h : j = i <;> simp [bitCode, eqLab, h]
  · show act (HAMSIM.invM (HAMSIM.Sanity.xorFn (eqFn n))) _ = _
    rw [HAMSIM.Sanity.act_invM_ket, HAMSIM.Sanity.xorFn_append, eqFn_append]
    rfl

lemma eq_zero_of_toNat_lt_one {n : ℕ} {l : Qubits n} (hl : toNat l < 1) : l = 0 :=
  BESPARSE.toNat_injective (by rw [BESPARSE.toNat_zero]; omega)

/-- The position oracle of the identity matrix for every `d ≥ 1` (item HAMSIM's `positionOracle_example` is the
case `s = 1`, with the same operator): `pos j l = l ⊕ j`, and only the label `0` is used. -/
lemma posOracle_all {n d : ℕ} (hd : 1 ≤ d) (U : Op n) :
    Sparse.IsPositionOracle (s := d) (1 : Op n) (fun j l => l + j) (oraclesAll U .pos) := by
  refine ⟨HAMSIM.Sanity.positionOracle_example.1, fun j l _ => ?_, fun j => ⟨1, hd, ?_, ?_, ?_⟩⟩
  · show act (HAMSIM.invM (HAMSIM.Sanity.xorFn fun j : Qubits n => j)) _ = _
    rw [HAMSIM.Sanity.act_invM_ket, HAMSIM.Sanity.xorFn_append]
  · intro l l' hl hl' _
    rw [eq_zero_of_toNat_lt_one hl, eq_zero_of_toNat_lt_one hl']
  · intro l hl
    show (1 : Op n) j (l + j) ≠ 0
    rw [eq_zero_of_toNat_lt_one hl, zero_add, Matrix.one_apply_eq]
    exact one_ne_zero
  · intro k hk
    have hjk : j = k := by
      by_contra h
      exact hk (Matrix.one_apply_ne h)
    exact ⟨0, by rw [BESPARSE.toNat_zero]; exact one_pos, show (0 : Qubits n) + j = k by rw [zero_add, hjk]⟩

/-- **All hypotheses of `Ssosim` and `Ssogates` hold together for every `n ≥ 0`, `1 ≤ d ≤ 2^n`, `κ ≥ 1`,
`0 < ε < 1` and every unitary `U_b = U`**, with `b = U|0⟩`: the one-qubit code, the circuits of `Arith` at every
schedule point, an implementation of block `ssooracle`, `A = 1` with the QLSP promise, and the oracles
`oraclesAll U`. -/
theorem hyps_all (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ 2 ^ n) {κ ε : ℝ} (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hε1 : ε < 1)
    {U : Op n} (hU : SSOLCU.IsU U) : ∃ I : Impl n 1,
    Data n d 1 arithW arithCM bitCode κ ε (Mx κ ε) (My κ ε) ∧ I.IsValid d arithCM bitCode κ ε ∧
      QLSP.IsQLSPMatrix κ (1 : Op n) ∧ ‖act U (ket 0)‖ = 1 ∧
      IsValXor bitCode (1 : Op n) (oraclesAll U .val) ∧
      Sparse.IsPositionOracle (s := d) (1 : Op n) (fun j l => l + j) (oraclesAll U .pos) ∧
      SSOLCU.IsU (oraclesAll U .ub) ∧ act (oraclesAll U .ub) (ket 0) = act U (ket 0) := by
  have hD := data_hyps_all n d hd hdn hκ hε0 hε1
  obtain ⟨I, hI⟩ := implementable n d 1 arithW arithCM bitCode κ ε _ _ hD
  exact ⟨I, hD, hI, (SSOQLSP.Sanity.algorithm_hyps (n := n) hκ ⟨hε0, hε1⟩).2.1,
    by rw [LCUEXACT.norm_act_of_mem hU, norm_ket], valXor_all U, posOracle_all hd U, hU, rfl⟩

end

end QCertBench.SSOSIM.Sanity
