import QCertBench.JUNIV.Lemmas
import QCertBench.EXACTUNIV.Univ

/-!
# JUNIV: Theorem 1

DKP05's route: "Having all unitaries `U` over `ℂ²` and all unitaries of the form `∧U` … we can
conclude to universality [NC pp. 191–194]". Item EXACTUNIV's `universality` is NC's theorem, over
one-qubit gates and CNOT. Each of its instructions is rewritten exactly as a circuit over
`{J(α), ∧Z}`:

* a one-qubit gate `A` on wire `w` (`R_φ` or `R_y(θ)`) is a product of `J`'s (`exists_jword`:
  Lemma 1 and `e^{iα} = (J(π)J(α))²`), placed on `w` (`jCirc`);
* CNOT `= ∧X_12 = J_2^0 ∧Z_12 J_2^0` (Lemma 2's proof), on the same two wires.

The translated circuit has the same matrix, so EXACTUNIV's statement carries over unchanged.
-/

namespace QCertBench.JUNIV

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.JGADGET
open QCertBench.EXACTUNIV (UnivGate univMat universality ryMat_mem phaseMat_mem fib fib_mul
  fib_congr embed_w1 w1 w2 embed_w2_controlled)

noncomputable section

/-- The circuit applying `J(a_1)J(a_2)⋯J(a_k)` (so `J(a_k)` first) on the wire `w`. -/
def jCirc {N : ℕ} (w : Fin 1 ↪ Fin N) (L : List ℝ) : Circuit JGate N :=
  (L.map fun a => (⟨JGate.J a, w⟩ : Instr JGate N)).reverse

theorem eval_jCirc {N : ℕ} (w : Fin 1 ↪ Fin N) (L : List ℝ) :
    Circuit.eval jgMat (jCirc w L) = embed w (op1 (L.map jMat).prod) := by
  induction L with
  | nil => simp [jCirc, op1_one, embed_one]
  | cons a L ih =>
    have h : jCirc w (a :: L) = jCirc w L ++ [⟨JGate.J a, w⟩] := by
      simp [jCirc]
    rw [h, Circuit.eval_append, ih, List.map_cons, List.prod_cons, op1_mul, embed_mul]
    simp only [Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul]
    rfl

/-- **Every one-qubit unitary on a wire is a circuit of `J`'s.** -/
theorem oneQubit_compile {N : ℕ} (w : Fin 1 ↪ Fin N) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ C : Circuit JGate N, Circuit.eval jgMat C = embed w (op1 A) := by
  obtain ⟨L, hL⟩ := exists_jword hA
  exact ⟨jCirc w L, by rw [eval_jCirc, hL]⟩

/-- **`∧X = J_2^0 ∧Z_12 J_2^0`** (DKP05 p. 4), on any two distinct wires. -/
theorem cnot_compile {N : ℕ} (w : Fin 2 ↪ Fin N) :
    ∃ C : Circuit JGate N, Circuit.eval jgMat C = embed w (controlled (op1 pauliXMat)) := by
  have hne : w 0 ≠ w 1 := fun h => absurd (w.injective h) (by decide)
  have hw : w = w2 (w 0) (w 1) hne := by
    ext i
    fin_cases i <;> rfl
  refine ⟨[⟨JGate.J 0, w1 (w 1)⟩, ⟨JGate.CZ, w⟩, ⟨JGate.J 0, w1 (w 1)⟩], ?_⟩
  simp only [Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul, Instr.eval]
  show embed (w1 (w 1)) (op1 (jMat 0)) * embed w czOp * embed (w1 (w 1)) (op1 (jMat 0)) =
    embed w (controlled (op1 pauliXMat))
  have hcz : embed w czOp = fib (w 1) (fun y => if y (w 0) = 1 then pauliZMat else 1) := by
    conv_lhs => rw [hw]
    exact embed_w2_controlled hne pauliZMat
  have hx : embed w (controlled (op1 pauliXMat)) =
      fib (w 1) (fun y => if y (w 0) = 1 then pauliXMat else 1) := by
    conv_lhs => rw [hw]
    exact embed_w2_controlled hne pauliXMat
  rw [hcz, hx, embed_w1, fib_mul, fib_mul]
  apply fib_congr
  intro y _
  split_ifs
  · rw [← hadamardMat_eq_jMat_zero, hadamard_pauliZ_hadamard]
  · rw [Matrix.mul_one, jMat_zero_mul_self]

/-- Each instruction over item EXACTUNIV's `{R_φ, R_y, CNOT}` is a circuit over `{J(α), ∧Z}`. -/
theorem instr_compile {N : ℕ} (i : Instr UnivGate N) :
    ∃ C : Circuit JGate N, Circuit.eval jgMat C = i.eval univMat := by
  cases i with
  | mk g w =>
    cases g with
    | phase φ => exact oneQubit_compile w (phaseMat_mem φ)
    | Ry θ => exact oneQubit_compile w (ryMat_mem θ)
    | CNOT => exact cnot_compile w

/-- Each circuit over `{R_φ, R_y, CNOT}` is a circuit over `{J(α), ∧Z}` with the same matrix. -/
theorem circuit_compile {N : ℕ} (C₀ : Circuit UnivGate N) :
    ∃ C : Circuit JGate N, Circuit.eval jgMat C = Circuit.eval univMat C₀ := by
  induction C₀ with
  | nil => exact ⟨[], rfl⟩
  | cons i C₀ ih =>
    obtain ⟨Ci, hi⟩ := instr_compile i
    obtain ⟨C, hC⟩ := ih
    exact ⟨Ci ++ C, by rw [Circuit.eval_append, hC, hi, Circuit.eval_cons]⟩

/-- **DKP05 Theorem 1.** -/
theorem theorem1 : Theorem1 := by
  intro n hn U hU
  obtain ⟨C₀, hC₀⟩ := universality n hn U hU
  obtain ⟨C, hC⟩ := circuit_compile C₀
  exact ⟨C, fun ψ => by rw [hC]; exact hC₀ ψ⟩

end

end QCertBench.JUNIV
