import QCertBench.BELINCOMB.Model

/-!
# BELINCOMB: linear combinations of block-encoded matrices (statement)

Item `BELINCOMB` (`items/BELINCOMB/ITEM.md`), library block `belincomb`. The definitions are in
`QCertBench.BELINCOMB.Model`, whose header records the model and quotes Definition 51. This file
states; it proves nothing. `QCertBench.BELINCOMB.Main` states `statement : Statement`.

## What is stated (GSLW = Gilyén et al., arXiv:1806.01838v1, §4.3, p. 46)

GSLW Lemma 52, as printed: "Let `A = ∑_{j=1}^m y_jA_j` be an `s`-qubit operator and `ε ∈ ℝ₊`. Suppose
that `(P_L, P_R)` is a `(β, b, ε₁)`-state-preparation-pair for `y`,
`W = ∑_{j=0}^{m−1} |j⟩⟨j| ⊗ U_j + ((I − ∑_{j=0}^{m−1} |j⟩⟨j|) ⊗ I_a ⊗ I_s)` is an `s + a + b` qubit
unitary such that for all `j ∈ 0, …, m` we have that `U_j` is an `(α, a, ε₂)`-block-encoding of
`A_j`. Then we can implement a `(αβ, a + b, αε₁ + αβε₂)`-block-encoding of `A`, with a single use of
`W`, `P_R` and `P_L†`."

* `Lemma52`: `W̃` is an `(αβ, b + a, αε₁ + βε₂)`-block-encoding of `A`. **The error is corrected**
  (issue BE-4). The printed `αε₁ + αβε₂` is false for `α < 1`: for `0 < α < 1`, `β = 1`, `y = 1`,
  `ε₁ = 0`, `U_1 = I` and `A_1 = (α + ε₂)I`, no unitary is an `(α, a, αε₂)`-block-encoding of `A`,
  since Definition 43 forces `‖A‖ ≤ α + αε₂` (`Sanity.printed_bound_false`). The proof's triangle
  inequality gives `αε₁ + βε₂`, and that is what is stated. The printed form holds for `α ≥ 1`
  (`Sanity.printed_bound_of_one_le`).
* `BlockIdentity`: the first equality of the proof's display, the block of `W̃` is
  `∑_{j=0}^{m−1} c_j^*d_j (⟨0|^{⊗a} ⊗ I)U_j(|0⟩^{⊗a} ⊗ I)`.
* `SingleUse`: "with a single use of `W`, `P_R` and `P_L†`". One circuit `program b a s`, fixed before
  the boxes, makes exactly one call to each box and has no other instruction, and its operator is
  `W̃` for all values of the boxes.
-/

namespace QCertBench.BELINCOMB

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.LCUEXACT QCertBench.Query

/-- **GSLW Lemma 52, with the error its proof gives** (issue BE-4), and with `m ≤ 2^b` inside
Definition 51. For `α, β > 0`, `ε₂ ≥ 0`, a `(β, b, ε₁)`-state-preparation-pair `(P_L, P_R)` for
`y ∈ ℂ^m`, and for each `j < m` an `(α, a, ε₂)`-block-encoding `U_j` of `A_j`, the operator
`(P_L† ⊗ I_a ⊗ I_s) W (P_R ⊗ I_a ⊗ I_s)`, with `W` LCUEXACT's `select b U`, is an
`(αβ, b + a, αε₁ + βε₂)`-block-encoding of `A = ∑_j y_jA_j`. -/
def Lemma52 : Prop :=
  ∀ (m b a s : ℕ) (α β ε₁ ε₂ : ℝ) (y : Fin m → ℂ) (A : Fin m → Op s) (U : Fin m → Op (a + s))
    (PL PR : Op b),
    0 < α → 0 < β → 0 ≤ ε₂ → IsStatePrepPair β ε₁ y PL PR →
    (∀ j, IsBlockEncoding α a ε₂ (A j) (U j)) →
    IsBlockEncoding (α * β) (b + a) (α * ε₁ + β * ε₂) (lincomb y A) (encOp PL PR (select b U))

/-- **The first equality of the display in the proof of GSLW Lemma 52**: for a state-preparation
pair, `(⟨0|^{⊗b} ⊗ ⟨0|^{⊗a} ⊗ I)W̃(|0⟩^{⊗b} ⊗ |0⟩^{⊗a} ⊗ I) =
∑_{j=0}^{m−1} c_j^*d_j (⟨0|^{⊗a} ⊗ I)U_j(|0⟩^{⊗a} ⊗ I)`, the sum over the labels `x` with
`toNat x < m`. -/
def BlockIdentity : Prop :=
  ∀ (m b a s : ℕ) (β ε₁ : ℝ) (y : Fin m → ℂ) (U : Fin m → Op (a + s)) (PL PR : Op b),
    IsStatePrepPair β ε₁ y PL PR →
    block (encOp PL PR (select b U)) =
      ∑ x : Qubits b, if h : toNat x < m then pairWeight PL PR x • block (U ⟨toNat x, h⟩) else 0

/-- **GSLW Lemma 52, "with a single use of `W`, `P_R` and `P_L†`".** For all `b, a, s`, the circuit
`program b a s`, fixed before the boxes, has three instructions, which are one forward call each to
`W`, `P_R` and `P_L†`; so it has no elementary gate and makes three queries. Its operator is
`(P_L† ⊗ I_a ⊗ I_s) W (P_R ⊗ I_a ⊗ I_s)` for all values of the boxes. -/
def SingleUse : Prop :=
  ∀ b a s : ℕ,
    Circuit.size (program b a s) = 3 ∧ (program b a s).queries = 3 ∧
    (program b a s).calls .W .fwd = 1 ∧ (program b a s).calls .PR .fwd = 1 ∧
    (program b a s).calls .PLdag .fwd = 1 ∧
    ∀ (PL PR : Op b) (W : Op (b + (a + s))),
      (program b a s).eval (boxes W PR PLᴴ) = encOp PL PR W

/-- The statement of item `BELINCOMB`: GSLW Lemma 52 with the corrected error, the first equality
of its proof, and its use counts. -/
def Statement : Prop :=
  Lemma52 ∧ BlockIdentity ∧ SingleUse

end QCertBench.BELINCOMB
