import QCertBench.CKSFOURIER.Statement
import QCertBench.QPE.Run

/-!
# CKSFOURIER: Lemma 8's identity

CKS p. 8: the circuit of `c-Y^{2^j}`, each controlled by the qubit carrying `2^j`, performs `Y^i` on the second
register when the first is in `|i⟩`, "due to the binary encoding of the integer `i`". Item QPE (accepted) proves
the action of one such gate (`QPE.act_devCall`) and the binary encoding `i = Σ_j 2^j i_j`
(`QPE.toNat_eq_sum_rev`); the product follows by induction over the list of gates.
-/

namespace QCertBench.CKSFOURIER

open QCertBench.CIRCUIT QCertBench.LCUNONUNIT

noncomputable section

/-- One gate: `c-Y^{2^j}` applies `(Y^{2^j})^{i_j}` to the system, with `i_j` the bit of weight `2^j`. -/
lemma act_ctrlPow (n s : ℕ) (Y : Op s) (j : Fin n) (x : Qubits n) (v : State s) :
    act (ctrlPow n s Y j) (tensor (ket x) v) =
      tensor (ket x) (act ((Y ^ 2 ^ (j : ℕ)) ^ (x (Fin.rev j) : ℕ)) v) :=
  QPE.act_devCall (fun _ : Fin n => controlled (Y ^ 2 ^ (j : ℕ))) (Y ^ 2 ^ (j : ℕ)) j rfl x v

/-- A list of the gates applies `Y` to the power `Σ_j 2^j i_j` over the list. -/
lemma act_prod_ctrlPow (n s : ℕ) (Y : Op s) (x : Qubits n) :
    ∀ (l : List (Fin n)) (v : State s),
      act ((l.map (ctrlPow n s Y)).prod) (tensor (ket x) v) =
        tensor (ket x) (act (Y ^ (l.map fun j : Fin n => 2 ^ (j : ℕ) * (x (Fin.rev j) : ℕ)).sum) v)
  | [], v => by simp [act_one]
  | j :: l, v => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [QFT.act_mul_apply, act_prod_ctrlPow n s Y x l, act_ctrlPow, ← pow_mul, ← QFT.act_mul_apply,
      ← pow_add]

/-- **CKS Lemma 8, the identity.** -/
theorem lemma8 : Lemma8 := by
  intro n s Y _ x _ φ
  rw [binaryCircuit, act_prod_ctrlPow, ← QPE.toNat_eq_sum_rev]

end

end QCertBench.CKSFOURIER
