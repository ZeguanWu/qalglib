import QCertBench.CIRCUIT.Model

/-!
# DENSITY: density operators, partial traces and purifications (definitions)

Item `DENSITY` (`items/DENSITY/ITEM.md`), library block `density`. This file only defines; it
states and proves nothing. `QCertBench.DENSITY.Statement` states the item's claims about these
definitions. Later items (trace distance, fidelity, Uhlmann, channels, density-matrix
exponentiation, Gibbs states, tomography, shadows, …) build on this file, so every definition
below is part of the frozen statement.

## Sources

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, author's
  PDF (library source `TQI`):
  * §1.1.2, p. 18: "Positive semidefinite operators having trace equal to 1 are called density
    operators", the set `D(X)`.
  * §1.1.2, p. 22, (1.119)–(1.121): the partial trace `Tr_X = Tr ⊗ 1_{L(Y)}`, "the unique map
    that satisfies" `(Tr ⊗ 1_{L(Y)})(X ⊗ Y) = Tr(X) Y`, and `Tr_Y = 1_{L(X)} ⊗ Tr`.
  * §2.1.2, pp. 62–64: Definition 2.5 ("A quantum state is a density operator"), mixtures
    (2.8), pure states (2.12) `ρ = uu*` for a unit vector `u`.
  * §2.1.3, pp. 67–71: reductions `ρ[…] = Tr_{Y_k}(ρ)` (2.30)–(2.33), with the entries (2.34)
    `∑_{c ∈ Γ_k} ρ((…, a_{k-1}, c, a_{k+1}, …), (…, b_{k-1}, c, b_{k+1}, …))`; Definition 2.9:
    for `P ∈ Pos(X)` and `u ∈ X ⊗ Y`, "the vector `u` is said to be a purification of `P` if
    `Tr_Y(uu*) = P`".
* L. Lin, *Lecture Notes on Quantum Algorithms for Scientific Computation*, arXiv:2201.08309v1
  (library source `LL`), §1.2, pp. 11–12: (1.37) `ρ := ∑_i p_i |ψ_i⟩⟨ψ_i|`, (1.38)
  `ρ = |ψ⟩⟨ψ|`, (1.41) `Tr_B[|a₁⟩⟨a₂| ⊗ |b₁⟩⟨b₂|] = |a₁⟩⟨a₂| Tr[|b₁⟩⟨b₂|] = |a₁⟩⟨a₂| ⟨b₂|b₁⟩`,
  (1.42) `ρ_A = Tr_B[ρ_AB]`.
* M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information* (library source
  `NC`), §2.4–2.5: no copy was available, so nothing here was checked against it.

Formulas checked against rendered PDF pages on 2026-10-28 (TQI printed pp. 64, 68, 70, 71;
LL pp. 11–12).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Density operators** (`IsDensity`) are TQI's `D(X)` for `X = ℂ^ι`, any finite index type `ι`:
  complex matrices that are positive semidefinite (Mathlib's `Matrix.PosSemidef`, Hermitian with
  `x* ρ x ≥ 0`, under the order `ComplexOrder` on `ℂ`) and have trace `1`. On CIRCUIT's `n`-qubit
  register, `ι = Qubits n` and `ρ : Op n`. It is a predicate, not a type.
* **Pure states** (`ketbra`): `|ψ⟩⟨ψ| = ψψ*` for a vector `ψ : EuclideanSpace ℂ ι`, with entry
  `(x, y)` equal to `ψ_x conj(ψ_y)`. For a CIRCUIT state `ψ : State n` it is an `Op n`. A pure
  state is `ketbra ψ` with `‖ψ‖ = 1`.
* **Two registers** are CIRCUIT's: `Qubits (m + n)`, split by `Fin.append`. Subsystem `A` is the
  first `m` wires and `B` the last `n` wires, the order of CIRCUIT's `tensor u v`. `kron A B` is
  `A ⊗ B` on the joined register, CIRCUIT's `reindex (Fin.appendEquiv m n) (Fin.appendEquiv m n)
  (A ⊗ₖ B)` (its claim `Tensor`). In BLOCKENC's order (ancilla first) the ancilla is `A`.
* **Partial traces** are defined by TQI's entries (2.34): `trB ρ` (TQI's `Tr_Y`, LL's `Tr_B`)
  sums over the labels `y` of `B`, `(trB ρ)_{x x'} = ∑_y ρ_{(x,y),(x',y)}`; `trA ρ` (TQI's `Tr_X`,
  LL's `Tr_A`) sums over the labels of `A`. The statement shows that they are the unique linear
  maps of TQI (1.120)–(1.121).
* **Purifications** (`IsPurification P ψ`) are TQI Definition 2.9 on registers: the vector
  `ψ : State (m + n)` purifies the `m`-qubit operator `P` when `trB (ketbra ψ) = P`. As in TQI,
  `P` need not have trace `1` and `ψ` need not be a unit vector.
-/

namespace QCertBench.DENSITY

open Matrix QCertBench.CIRCUIT
open scoped Kronecker ComplexOrder

noncomputable section

/-- **TQI §1.1.2 and Definition 2.5.** `ρ` is a density operator (a quantum state) on `ℂ^ι`:
positive semidefinite with trace `1`. -/
def IsDensity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- `|ψ⟩⟨ψ| = ψψ*` (TQI (2.12); LL (1.38)): entry `(x, y)` is `ψ_x conj(ψ_y)`. -/
def ketbra {ι : Type*} (ψ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun x y => ψ x * star (ψ y)

/-- `A ⊗ B` on two joined registers: `A` on the first `m` wires, `B` on the last `n` wires
(CIRCUIT's claim `Tensor`). -/
def kron {m n : ℕ} (A : Op m) (B : Op n) : Op (m + n) :=
  reindex (Fin.appendEquiv m n) (Fin.appendEquiv m n) (A ⊗ₖ B)

/-- **The partial trace over `B`** (TQI's `Tr_Y`, (1.121) and (2.34); LL's `Tr_B`, (1.41)–(1.42)):
`(trB ρ)_{x x'} = ∑_y ρ_{(x,y),(x',y)}`, summing over the labels `y` of the last `n` wires. -/
def trB {m n : ℕ} (ρ : Op (m + n)) : Op m :=
  Matrix.of fun x x' => ∑ y : Qubits n, ρ (Fin.append x y) (Fin.append x' y)

/-- **The partial trace over `A`** (TQI's `Tr_X`, (1.119)–(1.120) and (2.34); LL's `Tr_A`):
`(trA ρ)_{y y'} = ∑_x ρ_{(x,y),(x,y')}`, summing over the labels `x` of the first `m` wires. -/
def trA {m n : ℕ} (ρ : Op (m + n)) : Op n :=
  Matrix.of fun y y' => ∑ x : Qubits m, ρ (Fin.append x y) (Fin.append x y')

/-- **TQI Definition 2.9** on registers: the vector `ψ` on `m + n` qubits is a purification of
the `m`-qubit operator `P` when `Tr_B |ψ⟩⟨ψ| = P`. -/
def IsPurification {m n : ℕ} (P : Op m) (ψ : State (m + n)) : Prop :=
  trB (ketbra ψ) = P

end

end QCertBench.DENSITY
