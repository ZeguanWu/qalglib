import QCertBench.BLOCKENC.Model
import QCertBench.DENSITY.Model

/-!
# SMOOTHHAM: smooth functions of a Hamiltonian (definitions)

Item `SMOOTHHAM` (`items/SMOOTHHAM/ITEM.md`), the first part of library block `aggwsdp`. This file only defines; it
states and proves nothing. `QCertBench.SMOOTHHAM.Statement` states the item's claim.

## Source

J. van Apeldoorn, A. Gilyén, S. Gribling, R. de Wolf, *Quantum SDP-solvers: better upper and lower bounds*,
arXiv:1705.01843**v4** (library source `AGGW17`, registry key `arxiv:1705.01843`), App. B.1, checked on rendered
pages 47 and 50–53:
* p. 47, **Definition 35** (controlled `(M, γ)`- and `(M, γ, ε)`-simulation);
* p. 50, **Lemma 38** (LCU; item LCUEXACT); p. 48–50, **Lemma 37** (low-weight Fourier approximation; item
  FOURIERLOW);
* p. 51, **Lemma 39** (an LCU of `e^{imγH}` through one use of a controlled simulation);
* p. 52, **Theorem 40** (smooth functions of a Hamiltonian), proved pp. 52–53.

S. Chakraborty, A. Gilyén, S. Jeffery, arXiv:1804.01973v2 (`CGJ`), p. 55, **Theorem 53** restates Theorem 40 with
the controlled simulation given as a block-encoding.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers** are item CIRCUIT's, and block-encodings are item BLOCKENC's: an `(α, a, ε)`-block-encoding of an
  `s`-qubit `A` is a unitary on `a + s` qubits, the ancilla first.
* **`e^{itH}`** is `NormedSpace.exp ((i t) • H)`.
* **Definition 35**: the register `|b_J b_{J−1} … b_0⟩` of `J + 1` qubits comes first, `b_J` on the first wire
  (CIRCUIT's `toNat` reads the first wire as the most significant bit), with the signed value
  `m = −b_J 2^J + ∑_{j<J} b_j 2^j = toNat b − 2^{J+1} b_J`, so `m` runs over `−M, …, M − 1` for `M = 2^J`.
-/

namespace QCertBench.SMOOTHHAM

open Matrix QCertBench.CIRCUIT

noncomputable section

/-- `e^{itH}`. -/
def expI {s : ℕ} (t : ℝ) (H : Op s) : Op s :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • H)

/-- The signed value `m = −b_J 2^J + ∑_{j<J} b_j 2^j` of `|b_J b_{J−1} … b_0⟩`, `b_J` on the first wire. -/
def signedVal {J : ℕ} (b : Qubits (J + 1)) : ℤ :=
  (toNat b : ℤ) - 2 ^ (J + 1) * ((b 0 : ℕ) : ℤ)

/-- **AGGW17 Definition 35**: the controlled `(M, γ)`-simulation `W = ∑_{m=−M}^{M−1} |m⟩⟨m| ⊗ e^{imγH}` of `H`,
`M = 2^J`, on the `(J + 1)`-qubit register (first) and the `s` system qubits. -/
def ctrlSim (J : ℕ) (γ : ℝ) {s : ℕ} (H : Op s) : Op ((J + 1) + s) :=
  ∑ b : Qubits (J + 1), DENSITY.kron (proj b) (expI ((signedVal b : ℝ) * γ) H)

end

end QCertBench.SMOOTHHAM
