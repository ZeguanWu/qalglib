import QCertBench.BLOCKENC.Model
import QCertBench.SVD.Model
import QCertBench.AA.Query

/-!
# QUBITIZATION: qubitization (definitions)

Item `QUBITIZATION` (`items/QUBITIZATION/ITEM.md`), library block `qubitization`, the QUB family's
target. This file only defines; it states and proves nothing. `QCertBench.QUBITIZATION.Statement`
states the item's claims about these definitions, so every definition below is part of the frozen
statement.

## Sources

* G. H. Low, I. L. Chuang, *Hamiltonian simulation by qubitization*, Quantum 3, 163 (2019),
  arXiv:1610.06546v3 (library source `LC16`, registry key `arxiv:1610.06546`):
  * §1, p. 4, **Definition 1 (Standard-form)**, item `BLOCKENC`'s `IsStandardForm`: "… if we may
    query a unitary oracle `Û : H_a ⊗ H_s → H_a ⊗ H_s` and a unitary state preparation oracle
    `Ĝ|0⟩_a = |G⟩_a ∈ H_a` with the property `(⟨G|_a ⊗ Î_s)Û(|G⟩_a ⊗ Î_s) = Ĥ`. We also assume
    query access to the inverses and controlled versions of `Û, Ĝ`."
  * §2, p. 6, **Eqs. (4)–(7)**: `|G_λ^⊥⟩ = (Ŵ − λ)|G_λ⟩/√(1 − |λ|²)`,
    `X̂_λ|G_λ⟩ = |G_λ^⊥⟩`, `Ŷ_λ|G_λ⟩ = i|G_λ^⊥⟩`, `Ẑ_λ|G_λ⟩ = |G_λ⟩` (4); "the iterate for each
    eigenvalue of `Ĥ` is defined to be exactly" `Ŵ = [[λ, −√(1−|λ|²)], [√(1−|λ|²), λ]]_λ` (5);
    `Ŵ = ⊕_λ [[λ, −√(1−|λ|²)], [√(1−|λ|²), λ]]_λ = ⊕_λ e^{−iŶ_λθ_λ}` (6), with
    `∀λ ∈ [−1, 1], λ − i√(1−|λ|²) = cos(θ_λ) − i sin(θ_λ) ⇒ θ_λ = cos⁻¹(λ)` (7). The iterate "also
    encodes `Ĥ = ⟨G|Ŵ|G⟩`" and acts on "disjoint two-dimensional subspaces
    `H_λ = span{|G_λ⟩, Ŵ|G_λ⟩} = span{|G_λ⟩, |G_λ^⊥⟩}`".
  * §4, p. 10, **Eq. (16)**: `Ŵ = ((2|G⟩⟨G| − Î)_a ⊗ Î_s)ŜÛ`, `|G_λ⟩ = |G⟩|λ⟩`, with `Ŝ` "another
    arbitrary unitary … on the ancilla".
  * §4, pp. 10–11, **Lemma 10** and its proof: `V̂₁ = |0⟩⟨0| ⊗ Î + |1⟩⟨1| ⊗ Û†`,
    `V̂₂ = |0⟩⟨0| ⊗ Û + |1⟩⟨1| ⊗ Î`, `Û' = V̂₁V̂₂ = |0⟩⟨0| ⊗ Û + |1⟩⟨1| ⊗ Û†`,
    `|G'⟩ = (1/√2)(|0⟩ + |1⟩)|G⟩`, `Ŝ = (|0⟩⟨1| + |1⟩⟨0|) ⊗ Î_as`.
  * §2, p. 6, **Theorem 2**: "… using at most one query each to `Ĝ`, controlled-`U`, their
    inverses, at most one additional qubit, and `O(log(dim(H_a)))` quantum gates."

Formulas checked against rendered PDF pages on 2026-10-28 (LC16 pp. 4–6, 9–11).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers** are CIRCUIT's, as in item `BLOCKENC`: the ancilla `H_a` is `a` qubits on the first
  wires, the system `H_s` is `s` qubits on the last wires, and `|G⟩` is a state `g : State a`.
  `M ↦ ⟨G|M|G⟩` is `sig g M = (ancIn s g)ᴴ M (ancIn s g)`, BLOCKENC's standard-form expression.
* **The iterate** (Eq. (16)) is `iterate g S U`, with `2|G⟩⟨G| − I = reflG g` and `Ŝ` on the
  ancilla, both as `A ⊗ I_s` (`onAnc`).
* **Eqs. (4)–(6)** are `IsIterate H g W`: `W` is unitary, encodes `H` with the signal state `g`, and
  for every unit eigenvector `v` of `H` with real eigenvalue `λ`, `|λ| < 1`, the vectors
  `|G_λ⟩ = g ⊗ v` and `|G_λ^⊥⟩ = gPerp g W λ v` of Eq. (4) are orthonormal and `W` acts on them by
  the matrix `rotBlock λ` of Eq. (5) (column `j` is the image of the `j`-th vector). The
  eigenvalues `λ = ±1`, where Eq. (4) divides by zero, are not in the predicate (issue QUB-1).
* **Lemma 10's construction**: one flag qubit is added in front of the ancilla, so the new ancilla
  register has `1 + a` qubits and the whole register `(1 + a) + s`. `Û'` is `uPrime U`, written on
  the `1 + (a + s)` wires of `|0⟩⟨0| ⊗ Û + |1⟩⟨1| ⊗ Û†` and regrouped (`regroup`); `|G'⟩` is
  `gPrime g = |+⟩ ⊗ g`; `Ŝ` is `sPrime a = X ⊗ I_a` (LC16's `⊗ Î_as` read as the identity on the rest
  of the ancilla register, since `Ŝ` acts on the ancilla only).
* **Access** (Definition 1's last sentence, left to this item by `BLOCKENC`, R9): the oracles are
  the black boxes `Box.G` (`Ĝ`, on `a` qubits) and `Box.U` (`Û`, on `a + s` qubits) of item `AA`'s
  query model, each with inverse and controlled access, as Definition 1 grants. `allowance` is
  Theorem 2's query budget.
-/

namespace QCertBench.QUBITIZATION

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.Query
open scoped Kronecker InnerProductSpace

noncomputable section

variable {a s : ℕ}

/-! ## The iterate (LC16 Eqs. (4)–(7) and (16)) -/

/-- `A ⊗ I_s`: an operator `A` on the `a`-qubit ancilla register, on the first `a` wires of
`a + s` (CIRCUIT's `embed`). -/
def onAnc (s : ℕ) (A : Op a) : Op (a + s) :=
  embed (Fin.castAddEmb s) A

/-- `⟨G|M|G⟩ = (⟨G|_a ⊗ I_s) M (|G⟩_a ⊗ I_s)`: the signal operator that `M` encodes with the
signal state `|G⟩` (LC16 Definition 1 and Eq. (2); BLOCKENC's `ancIn`). -/
def sig (g : State a) (M : Op (a + s)) : Op s :=
  (ancIn s g)ᴴ * M * ancIn s g

/-- `2|G⟩⟨G| − I` on the ancilla register (LC16 Eq. (16); block `refl`). `SVD.outer g g` is
`|G⟩⟨G|`. -/
def reflG (g : State a) : Op a :=
  (2 : ℂ) • SVD.outer g g - 1

/-- **LC16 Eq. (16)**: the iterate `Ŵ = ((2|G⟩⟨G| − I)_a ⊗ I_s) Ŝ Û` for a unitary `Ŝ` on the
ancilla register. -/
def iterate (g : State a) (S : Op a) (U : Op (a + s)) : Op (a + s) :=
  onAnc s (reflG g) * onAnc s S * U

/-- The matrix of **LC16 Eqs. (5)–(6)**: `[[λ, −√(1 − λ²)], [√(1 − λ²), λ]]`. -/
def rotBlock (l : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(l : ℂ), -((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ); ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ), (l : ℂ)]

/-- Pauli `Y = [[0, −i], [i, 0]]`: the matrix of LC16's `Ŷ_λ` in the basis `|G_λ⟩, |G_λ^⊥⟩`
(Eq. (4): `Ŷ_λ|G_λ⟩ = i|G_λ^⊥⟩`). -/
def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

/-- **LC16 Eq. (4)**: `|G_λ^⊥⟩ = (Ŵ − λ)|G_λ⟩/√(1 − λ²)`, where `|G_λ⟩ = |G⟩|λ⟩ = g ⊗ v` for an
eigenvector `v` of `Ĥ` with eigenvalue `λ = l`. -/
def gPerp (g : State a) (W : Op (a + s)) (l : ℝ) (v : State s) : State (a + s) :=
  ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ)⁻¹ • (act W (tensor g v) - (l : ℂ) • tensor g v)

/-- **LC16 Eqs. (4)–(6)**: `W` is a qubitized iterate of `H` with the signal state `g`. It is
unitary, it encodes `H` (`⟨G|W|G⟩ = H`), and for every unit eigenvector `v` of `H` with eigenvalue
`λ`, `|λ| < 1`, the vectors `|G_λ⟩ = g ⊗ v` and `|G_λ^⊥⟩` of Eq. (4) are orthonormal and `W` maps
them to the columns of `rotBlock λ`: `W|G_λ⟩ = λ|G_λ⟩ + √(1 − λ²)|G_λ^⊥⟩` and
`W|G_λ^⊥⟩ = −√(1 − λ²)|G_λ⟩ + λ|G_λ^⊥⟩`. -/
def IsIterate (H : Op s) (g : State a) (W : Op (a + s)) : Prop :=
  W ∈ unitaryGroup (Qubits (a + s)) ℂ ∧ sig g W = H ∧
    ∀ (l : ℝ) (v : State s), ‖v‖ = 1 → act H v = (l : ℂ) • v → |l| < 1 →
      ‖gPerp g W l v‖ = 1 ∧ ⟪tensor g v, gPerp g W l v⟫_ℂ = 0 ∧
      act W (tensor g v) = rotBlock l 0 0 • tensor g v + rotBlock l 1 0 • gPerp g W l v ∧
      act W (gPerp g W l v) = rotBlock l 0 1 • tensor g v + rotBlock l 1 1 • gPerp g W l v

/-! ## Lemma 10's construction -/

/-- `|+⟩ = H|0⟩ = (|0⟩ + |1⟩)/√2`. -/
def ketPlus : State 1 :=
  act Gate.H.mat (ket ![0])

/-- The `1 + (a + s)` wires of the flag qubit and `Û`'s register, as the wires of a
`(1 + a) + s`-qubit register (flag, ancilla, system): only the grouping changes. -/
def regroup (a s : ℕ) : Fin (1 + (a + s)) ↪ Fin (1 + a + s) :=
  (finCongr (Nat.add_assoc 1 a s).symm).toEmbedding

/-- **LC16 Lemma 10**: `Û' = |0⟩⟨0| ⊗ Û + |1⟩⟨1| ⊗ Û†`, the flag qubit first, on `(1 + a) + s`
qubits, whose ancilla register is the flag and the `a` ancilla qubits of `Û`. -/
def uPrime (U : Op (a + s)) : Op (1 + a + s) :=
  embed (regroup a s)
    (reindex (Fin.appendEquiv 1 (a + s)) (Fin.appendEquiv 1 (a + s))
      (proj ![0] ⊗ₖ U + proj ![1] ⊗ₖ Uᴴ))

/-- LC16 Lemma 10's signal state `|G'⟩ = (1/√2)(|0⟩ + |1⟩)|G⟩ = |+⟩|G⟩`. -/
def gPrime (g : State a) : State (1 + a) :=
  tensor ketPlus g

/-- LC16 Lemma 10's `Ŝ = |0⟩⟨1| + |1⟩⟨0|` on the flag qubit: `X ⊗ I_a` on the new ancilla register. -/
def sPrime (a : ℕ) : Op (1 + a) :=
  embed (Fin.castAddEmb a) Gate.X.mat

/-! ## The oracles of LC16 Definition 1 (item `AA`'s query model) -/

/-- The oracles of LC16 Definition 1: the state preparation `Ĝ` and the signal oracle `Û`. -/
inductive Box
  /-- `Ĝ`, with `Ĝ|0⟩_a = |G⟩_a`. -/
  | G
  /-- `Û`, which encodes `Ĥ`. -/
  | U
  deriving DecidableEq

/-- `Ĝ` acts on the `a` ancilla qubits, `Û` on all `a + s` qubits. -/
def size (a s : ℕ) : Box → ℕ
  | .G => a
  | .U => a + s

/-- LC16 Definition 1: "We also assume query access to the inverses and controlled versions of
`Û, Ĝ`." -/
def access : Box → Access :=
  fun _ => ⟨true, true⟩

/-- The oracles' unitaries: `Ĝ = G` and `Û = U`. -/
def boxes (G : Op a) (U : Op (a + s)) : ∀ i, Op (size a s i)
  | .G => G
  | .U => U

/-- **LC16 Theorem 2's budget**: at most one query each to `Ĝ`, `Ĝ†`, controlled-`Û` and
controlled-`Û†`, and none of any other kind. -/
def allowance : Box → Call → ℕ
  | .G, .fwd => 1
  | .G, .inv => 1
  | .U, .ctrl => 1
  | .U, .ctrlInv => 1
  | _, _ => 0

end

end QCertBench.QUBITIZATION
