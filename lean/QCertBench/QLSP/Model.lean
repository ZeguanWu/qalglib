import QCertBench.QLSP.StatePrep

/-!
# QLSP: the quantum linear systems problem (definitions)

Item `QLSP` (`items/QLSP/ITEM.md`), library block `qlsp`, a problem definition shared by every
quantum linear-system algorithm (HHL, Childs–Kothari–Somma, the adiabatic and QSVT-based solvers,
and the ODE, PDE, Carleman and interior-point families that call one). This file only defines;
it states and proves nothing. `QCertBench.QLSP.Statement` states the item's claims about these
definitions. Later items build on this file, so every definition below is part of the frozen
statement. The state-preparation model it uses is `QCertBench.QLSP.StatePrep`.

## Sources (formulas checked against rendered pages; quotes in `ITEM.md`)

* R. de Wolf, arXiv:1907.09415v6 (`dW`), §10.1, pp. 83–84: `|x⟩ := x/‖x‖`; "QLSP: find an
  `n`-qubit state `|x̃⟩` for which there is a `θ ∈ [0, 2π)` such that `‖|x⟩ − e^{iθ}|x̃⟩‖ ≤ ε` and
  `Ax = b`"; assumption 3: "all eigenvalues of `A` lie in the interval `[−1, −1/κ] ∪ [1/κ, 1]`".
* D. Dervovic et al., arXiv:1802.08227v1 (`DHM`), §3.1, Definitions 5–7 (pp. 28, 30).
  Definition 6 (QLSP): `A` Hermitian "with unit determinant", `x := A⁻¹b`, `|b⟩`, `|x⟩` the
  normalized vectors (66)–(67); "output a state `|x̃⟩` such that `‖|x̃⟩ − |x⟩‖₂ ≤ ε` with some
  probability larger than `1/2`", with a "flag" qubit "in practice". Definition 7:
  `κ = λ_max/λ_min`.
* L. Lin, arXiv:2201.08309v1 (`LL`), Eq. (4.36), p. 59: "find a quantum state `|x̃⟩` so that
  `‖|x̃⟩ − |x⟩‖ ≤ ε`, `|x⟩ = A⁻¹|b⟩/‖A⁻¹|b⟩‖`".
* A. M. Childs, R. Kothari, R. D. Somma, arXiv:1511.02306v2 (`CKS`), Problem 1, p. 3: `A`
  Hermitian, "known condition number `κ`, `‖A‖ = 1`", `d`-sparse; output `|x̃⟩` with
  `‖|x̃⟩ − |x⟩‖ ≤ ε`, "succeeding with probability `Ω(1)` (say, at least `1/2`), with a flag
  indicating success".
* A. W. Harrow, A. Hassidim, S. Lloyd, arXiv:0811.3171v3 (`HHL`), App. A, opening, p. 5: the
  algorithm "is guaranteed to be correct if `‖A‖ ≤ 1` and `‖A⁻¹‖ ≤ κ`"; "we … define error in
  terms of distance between vectors, i.e. `‖|α⟩ − |β⟩‖ = √(2(1 − Re⟨α|β⟩))`"; the output "will
  technically have high fidelity not with `|x⟩` but with `|x⟩|000…⟩`".

## Model (each point is a reading choice listed in `ITEM.md`, part R)

* **Instance.** `n` qubits; `A : Op n` Hermitian with `spectrum ℝ A ⊆ [−1, −1/κ] ∪ [1/κ, 1]` and
  `κ ≥ 1` (`IsQLSPMatrix`, the block's and de Wolf's form); `b : State n` a unit vector.
* **Target.** `solState A b = A⁻¹|b⟩/‖A⁻¹|b⟩‖` (Lin Lin (4.36)), with Mathlib's matrix inverse.
* **Error.** `IsApproxSol`: `‖|x̃⟩ − |x⟩‖ ≤ ε` (the block; Lin Lin, DHM, CKS, HHL).
  `IsApproxSolPhase`: de Wolf's criterion up to a global phase `e^{iθ}`, `θ ∈ [0, 2π)`.
* **Access.** `A` is reached only through black boxes `i : ι` of the query model, whose promise
  `HasA A U` (sparse oracles, a block encoding, QRAM, …) is fixed by each algorithm, not by the
  problem. `|b⟩` is reached only through the state-preparation box `B`
  (`QCertBench.StatePrep.IsStatePrep`). The boxes of a QLSP algorithm are `Box ι = Unit ⊕ ι`:
  `prep` is `B`, `Sum.inr i` is box `i` of `A`; `boxes B UA` gives their values.
* **Algorithm and success** (`Solves`). A program on `n + m` qubits is fixed before the instance
  and the boxes, and starts in `|0^{n+m}⟩`. Success is the outcome `a` of measuring the wires
  `w` in the computational basis (a flag; `k = 0` wires is a run that always succeeds). It must
  have probability at least `p`, and the state it leaves must satisfy `IsApproxOutput`: the
  first `n` wires hold `|x⟩` up to `ε` jointly with some unit state `γ` of the other `m` wires
  (garbage, flag, ancillas): `‖Φ − |x⟩ ⊗ |γ⟩‖ ≤ ε` (HHL's `|x⟩|000…⟩` with any ancilla state).
  Because `γ` is free, a global phase of the output is immaterial.
* **Constant success probability** is read as `2/3` (`constSuccess`, AGENTS.md §5); `Solves`
  keeps `p` explicit, so an algorithm item states the constant its own source proves.
-/

namespace QCertBench.QLSP

open QCertBench.CIRCUIT QCertBench.Query QCertBench.StatePrep Matrix

noncomputable section

variable {n : ℕ}

/-- **The QLSP promise on `A`** (block `qlsp`; de Wolf §10.1, assumption 3): `κ ≥ 1`, `A` is
Hermitian, and all its eigenvalues lie in `[−1, −1/κ] ∪ [1/κ, 1]`. -/
def IsQLSPMatrix (κ : ℝ) (A : Op n) : Prop :=
  1 ≤ κ ∧ A.IsHermitian ∧ spectrum ℝ A ⊆ Set.Icc (-1) (-κ⁻¹) ∪ Set.Icc κ⁻¹ 1

/-- **The solution state** `|x⟩ = A⁻¹|b⟩ / ‖A⁻¹|b⟩‖` (Lin Lin Eq. (4.36)). `A⁻¹` is Mathlib's
matrix inverse. -/
def solState (A : Op n) (b : State n) : State n :=
  ((‖act A⁻¹ b‖ : ℂ))⁻¹ • act A⁻¹ b

/-- **The QLSP error criterion** `‖|x̃⟩ − |x⟩‖ ≤ ε` with `|x⟩ = solState A b` (the block; Lin Lin
(4.36); DHM Definition 6; CKS Problem 1; HHL App. A). -/
def IsApproxSol (ε : ℝ) (A : Op n) (b xt : State n) : Prop :=
  ‖xt - solState A b‖ ≤ ε

/-- **de Wolf's QLSP criterion** (§10.1): there is a `θ ∈ [0, 2π)` with
`‖|x⟩ − e^{iθ}|x̃⟩‖ ≤ ε`. -/
def IsApproxSolPhase (ε : ℝ) (A : Op n) (b xt : State n) : Prop :=
  ∃ θ ∈ Set.Ico 0 (2 * Real.pi), ‖solState A b - Complex.exp (θ * Complex.I) • xt‖ ≤ ε

/-- **The output criterion** on a register of `n + m` qubits: the first `n` wires hold `x` up to
`ε`, jointly with some unit state `γ` of the other `m` wires: `‖Φ − |x⟩ ⊗ |γ⟩‖ ≤ ε` (HHL App. A:
the output has "high fidelity not with `|x⟩` but with `|x⟩|000…⟩`"). -/
def IsApproxOutput {m : ℕ} (ε : ℝ) (x : State n) (Φ : State (n + m)) : Prop :=
  ∃ γ : State m, ‖γ‖ = 1 ∧ ‖Φ - tensor x γ‖ ≤ ε

/-- The black boxes of a QLSP algorithm: `Sum.inl ()` (`prep`) is the state-preparation unitary
`B`, and `Sum.inr i` is box `i` of the access to `A`. -/
abbrev Box (ι : Type) : Type := Unit ⊕ ι

/-- The state-preparation box `B`. -/
abbrev prep {ι : Type} : Box ι := Sum.inl ()

/-- Box sizes: `B` acts on `n + g` qubits (`|b⟩` first, `g` garbage qubits after), box `i` of
`A` on `sizeA i` qubits. -/
abbrev boxSize {ι : Type} (n g : ℕ) (sizeA : ι → ℕ) : Box ι → ℕ :=
  Sum.elim (fun _ => n + g) sizeA

/-- Box access: `accB` for `B` and `accA i` for box `i` of `A`, each fixed by the algorithm's
source (AGENTS.md rule 3). -/
abbrev boxAcc {ι : Type} (accB : Access) (accA : ι → Access) : Box ι → Access :=
  Sum.elim (fun _ => accB) accA

/-- The values of the boxes of a QLSP algorithm: `B` for `prep`, `UA i` for box `i` of `A`. -/
def boxes {ι : Type} {g : ℕ} {sizeA : ι → ℕ} (B : Op (n + g)) (UA : ∀ i, Op (sizeA i)) :
    ∀ j, Op (boxSize n g sizeA j) :=
  Sum.rec (motive := fun j => Op (boxSize n g sizeA j)) (fun _ => B) UA

/-- The block's "constant success probability", read as `2/3` (AGENTS.md §5). -/
def constSuccess : ℝ := 2 / 3

/-- **An algorithm solves the QLSP** (block `qlsp`). The program `P` on `n + m` qubits, which may
call `B` (on `n + g` qubits, access `accB`) and the boxes `i : ι` of `A` (access `accA i`), with
success read as the outcome `a` on the wires `w`, solves the QLSP with condition number `κ`,
precision `ε` and success probability at least `p`, under the access model `HasA` for `A`:
for every `A` with the QLSP promise, every unit vector `b`, every `B` that prepares `|b⟩`
(`IsStatePrep`, which makes `B` unitary) and all unitary boxes `UA` of `A` with `HasA A UA`, the
run from `|0^{n+m}⟩` gives outcome `a` with probability at least `p`, and the state it leaves
satisfies `IsApproxOutput ε (solState A b)`. The program is fixed before `A`, `b` and the
boxes. -/
def Solves {ι : Type} {sizeA : ι → ℕ} {accB : Access} {accA : ι → Access} {g m k : ℕ}
    (HasA : Op n → (∀ i, Op (sizeA i)) → Prop) (κ ε p : ℝ)
    (P : Program (Box ι) (boxSize n g sizeA) (boxAcc accB accA) (n + m))
    (w : Fin k ↪ Fin (n + m)) (a : Qubits k) : Prop :=
  ∀ (A : Op n) (b : State n) (B : Op (n + g)) (UA : ∀ i, Op (sizeA i)),
    IsQLSPMatrix κ A → ‖b‖ = 1 → IsStatePrep b B →
    (∀ i, UA i ∈ unitaryGroup (Qubits (sizeA i)) ℂ) → HasA A UA →
    p ≤ prob (measProj w) (P.run (boxes B UA) (ket 0)) a ∧
      IsApproxOutput ε (solState A b) (post (measProj w) (P.run (boxes B UA) (ket 0)) a)

end

end QCertBench.QLSP
