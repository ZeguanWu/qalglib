import QCertBench.BLOCKENC.Model
import QCertBench.DENSITY.Model

/-!
# MATPOWER: powers of block-encoded Hermitian matrices (definitions)

Item `MATPOWER` (`items/MATPOWER/ITEM.md`), library block `matpower`. This file only defines; it states and
proves nothing. `QCertBench.MATPOWER.Statement` states the item's claims.

## Source

S. Chakraborty, A. Gilyén, S. Jeffery, *The power of block-encoded matrix powers: improved regression techniques
via faster Hamiltonian simulation*, arXiv:1804.01973**v2** (library source `CGJ`, registry key
`arxiv:1804.01973`), checked on rendered pages 16 and 54–57:
* p. 16 and p. 56, **Lemma 9** (negative powers) and **Lemma 10** (positive powers), proved in App. A.2;
* p. 54, **Theorem 7** (block-Hamiltonian simulation, from LC16 Theorem 1 and Lemma 50), **Definition 51**
  (controlled `(M, γ)`-simulation), **Lemma 52** (its implementation, Eq. (32));
* p. 55, **Theorem 53** (AGGW17 Theorem 40, "the same proof applies"; item SMOOTHHAM) and **Corollary 54**;
  p. 56, **Corollary 55**.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers** are item CIRCUIT's, and block-encodings are item BLOCKENC's: an `(α, a, δ)`-block-encoding of an
  `s`-qubit `A` is a unitary on `a + s` qubits, the ancilla first.
* **Algorithms** (`Alg k n`): a program on `n` qubits that calls the block-encoding `U` (a unitary on `k` qubits)
  and is chosen before `U`. Its constructors: a use of `U`; any fixed unitary; one program after another; the
  inverse of a program; a controlled program (control on the first wire); a program placed on some of the wires.
  The operator `Alg.eval U` and the number of uses of `U`, `Alg.uses`, are computed from the same term. A use of
  `U` inside inverses and controls counts once: the access granted is `U` with its inverse and with any number of
  controls, as CGJ counts "uses of controlled-`U` or its inverse" for controlled circuits (Lemma 52). Fixed unitaries
  are free: gate counts are not claimed.
* **`H^p`** for a Hermitian `H` is Mathlib's continuous functional calculus `cfc (· ^ p) H`
  (`Matrix.IsHermitian.cfc`: `H = V diag(λ) V*` gives `V diag(λ^p) V*`).
* **`I/κ ⪯ H ⪯ I`** is `H − κ⁻¹ I ⪰ 0` and `I − H ⪰ 0` (Mathlib's `PosSemidef`).
* **`e^{itH}`** is `NormedSpace.exp ((i t) • H)`, as in item AGGWTOMO's `Lemma5`.
* **Definition 51**: the register `|b_J b_{J−1} … b_0⟩` of `J + 1` qubits comes first, `b_J` on the first wire
  (CIRCUIT's `toNat` reads the first wire as the most significant bit), with the signed value
  `m = −b_J 2^J + ∑_{j<J} b_j 2^j = toNat b − 2^{J+1} b_J`, so `m` runs over `−M, …, M − 1` for `M = 2^J`.
-/

namespace QCertBench.MATPOWER

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped ComplexOrder

noncomputable section

/-! ## Algorithms that call a block-encoding -/

/-- **An algorithm on `n` qubits that calls the unitary `U` on `k` qubits.** -/
inductive Alg (k : ℕ) : ℕ → Type
  /-- One use of `U`. -/
  | call : Alg k k
  /-- A fixed unitary, chosen with the algorithm (no use of `U`). -/
  | free {n : ℕ} (V : Op n) (hV : V ∈ unitaryGroup (Qubits n) ℂ) : Alg k n
  /-- `A`, then `B`. -/
  | seq {n : ℕ} (A B : Alg k n) : Alg k n
  /-- The inverse of `A`. -/
  | adj {n : ℕ} (A : Alg k n) : Alg k n
  /-- `A` controlled by one more qubit, the first wire. -/
  | ctrl {n : ℕ} (A : Alg k n) : Alg k (1 + n)
  /-- `A` on the wires `w` of `n` qubits. -/
  | place {j n : ℕ} (A : Alg k j) (w : Fin j ↪ Fin n) : Alg k n

namespace Alg

variable {k : ℕ}

/-- The operator of an algorithm when the oracle is `U`: `U`; the fixed unitary; `B·A`; `A†`;
`|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ A` (CIRCUIT's `controlled`); `A` on the wires `w` (CIRCUIT's `embed`). -/
def eval (U : Op k) : {n : ℕ} → Alg k n → Op n
  | _, call => U
  | _, free V _ => V
  | _, seq A B => B.eval U * A.eval U
  | _, adj A => (A.eval U)ᴴ
  | _, ctrl A => controlled (A.eval U)
  | _, place A w => embed w (A.eval U)

/-- The number of uses of `U`, from the same term. -/
def uses : {n : ℕ} → Alg k n → ℕ
  | _, call => 1
  | _, free _ _ => 0
  | _, seq A B => A.uses + B.uses
  | _, adj A => A.uses
  | _, ctrl A => A.uses
  | _, place A _ => A.uses

end Alg

/-! ## Matrices -/

/-- `H^p` for a Hermitian `H`: the functional calculus of `x ↦ x^p`. -/
def hpow {s : ℕ} (H : Op s) (p : ℝ) : Op s :=
  cfc (fun x : ℝ => x ^ p) H

/-- `I/κ ⪯ H ⪯ I`. -/
def Sandwiched {s : ℕ} (κ : ℝ) (H : Op s) : Prop :=
  (H - ((κ⁻¹ : ℝ) : ℂ) • (1 : Op s)).PosSemidef ∧ ((1 : Op s) - H).PosSemidef

/-- `e^{itH}`. -/
def expI {s : ℕ} (t : ℝ) (H : Op s) : Op s :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • H)

/-- The signed value `m = −b_J 2^J + ∑_{j<J} b_j 2^j` of `|b_J b_{J−1} … b_0⟩`, `b_J` on the first wire. -/
def signedVal {J : ℕ} (b : Qubits (J + 1)) : ℤ :=
  (toNat b : ℤ) - 2 ^ (J + 1) * ((b 0 : ℕ) : ℤ)

/-- **CGJ Definition 51**: the controlled `(M, γ)`-simulation `W = ∑_{m=−M}^{M−1} |m⟩⟨m| ⊗ e^{imγH}` of `H`,
`M = 2^J`, on the `(J + 1)`-qubit register (first) and the `s` system qubits. -/
def ctrlSim (J : ℕ) (γ : ℝ) {s : ℕ} (H : Op s) : Op ((J + 1) + s) :=
  ∑ b : Qubits (J + 1), DENSITY.kron (proj b) (expI ((signedVal b : ℝ) * γ) H)

end

end QCertBench.MATPOWER
