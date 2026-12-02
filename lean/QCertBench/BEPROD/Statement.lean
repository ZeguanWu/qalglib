import QCertBench.BEPROD.Model

/-!
# BEPROD: products of block-encoded matrices (statement)

Item `BEPROD` (`items/BEPROD/ITEM.md`), library block `beprod`. The definitions are in
`QCertBench.BEPROD.Model` and `QCertBench.BLOCKENC.Model`. This file states; it proves nothing.
`QCertBench.BEPROD.Main` states `statement : Statement`.

## What is stated (GSLW = Gilyén et al., arXiv:1806.01838v1, §4.4, pp. 47–48)

GSLW Lemma 53, as printed: "If `U` is an `(α, a, δ)`-block-encoding of an `s`-qubit operator `A`, and
`V` is an `(β, b, ε)`-block-encoding of an `s`-qubit operator `B` then `(I_b ⊗ U)(I_a ⊗ V)` is an
`(αβ, a + b, αε + βδ)`-block-encoding of `AB`."

* `Lemma53`: the same with the error `αε + βδ + δε`. **The printed error is false** (issue BE-1): for
  `δ, ε > 0`, `U = V = I`, `A = (α + δ)I` and `B = (β + ε)I`, Definition 43 forces
  `‖AB‖ ≤ αβ + αε + βδ` for every block-encoding with the printed parameters, while
  `‖AB‖ = αβ + αε + βδ + δε` (`Sanity.printed_bound_false`). The proof's line
  `‖A − Ã‖β + α‖B − B̃‖` uses `‖B‖ ≤ β`, which Definition 43 does not give; it gives `‖B‖ ≤ β + ε`,
  and with that bound the same triangle inequality gives `αε + βδ + δε`.
* `Lemma53Printed`: the printed error, under the added hypothesis `‖B‖ ≤ β` that the proof's line uses.
* `BlockProduct`: the first equality of the proof's display, without its scalars `αβ`: the block of
  `(I_b ⊗ U)(I_a ⊗ V)` is the block of `U` times the block of `V`.

GSLW Lemma 54, as printed: "If `U` is an `(1, a, δ)`-block-encoding of an `s`-qubit unitary operator
`A`, and `V` is an `(1, a, ε)`-block-encoding of an `s`-qubit unitary operator `B` then `UV` is a
`(1, a, δ + ε + 2√(δε))`-block-encoding of the unitary operator `AB`."

* `Lemma54`: as printed, for all `δ, ε ≥ 0`.

GSLW Corollary 55, as printed: "Suppose that `U_j` is an `(1, a, ε)`-block-encoding of an `s`-qubit
unitary operator `W_j` for all `j ∈ [K]`. Then `∏_{j=1}^K U_j` is an `(1, a, 4K²ε)`-block-encoding of
`∏_{j=1}^K W_j`."

* `Corollary55`: as printed, for all `K` and `ε ≥ 0`. `[K]` is `Fin K`, and both products run in the
  order of the labels, `U_0 U_1 ⋯ U_{K−1}` from left to right.
-/

namespace QCertBench.BEPROD

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped Matrix.Norms.L2Operator

/-- **GSLW Lemma 53, with the error the proof's triangle inequality gives** (issue BE-1): if `U` is
an `(α, a, δ)`-block-encoding of `A` and `V` a `(β, b, ε)`-block-encoding of `B`, on the same `s`
system qubits, then `(I_b ⊗ U)(I_a ⊗ V)` is an `(αβ, a + b, αε + βδ + δε)`-block-encoding of `AB`. -/
def Lemma53 : Prop :=
  ∀ (s a b : ℕ) (α β δ ε : ℝ) (A B : Op s) (U : Op (a + s)) (V : Op (b + s)),
    IsBlockEncoding α a δ A U → IsBlockEncoding β b ε B V →
    IsBlockEncoding (α * β) (a + b) (α * ε + β * δ + δ * ε) (A * B) (prodOp U V)

/-- **GSLW Lemma 53, with the printed error `αε + βδ`,** under the hypothesis `‖B‖ ≤ β`, which the
proof's line `‖A − Ã‖β + α‖B − B̃‖` uses (issue BE-1). -/
def Lemma53Printed : Prop :=
  ∀ (s a b : ℕ) (α β δ ε : ℝ) (A B : Op s) (U : Op (a + s)) (V : Op (b + s)),
    IsBlockEncoding α a δ A U → IsBlockEncoding β b ε B V → ‖B‖ ≤ β →
    IsBlockEncoding (α * β) (a + b) (α * ε + β * δ) (A * B) (prodOp U V)

/-- **The first equality of the display in the proof of GSLW Lemma 53**, without its scalars:
`(⟨0|^{⊗a+b} ⊗ I)(I_b ⊗ U)(I_a ⊗ V)(|0⟩^{⊗a+b} ⊗ I) =
(⟨0|^{⊗a} ⊗ I)U(|0⟩^{⊗a} ⊗ I)(⟨0|^{⊗b} ⊗ I)V(|0⟩^{⊗b} ⊗ I)`. -/
def BlockProduct : Prop :=
  ∀ (s a b : ℕ) (U : Op (a + s)) (V : Op (b + s)),
    block (prodOp U V) = block U * block V

/-- **GSLW Lemma 54.** If `U` is a `(1, a, δ)`-block-encoding of a unitary `A` and `V` a
`(1, a, ε)`-block-encoding of a unitary `B`, on the same ancillas, then `UV` is a
`(1, a, δ + ε + 2√(δε))`-block-encoding of `AB`. -/
def Lemma54 : Prop :=
  ∀ (s a : ℕ) (δ ε : ℝ) (A B : Op s) (U V : Op (a + s)),
    A ∈ unitaryGroup (Qubits s) ℂ → B ∈ unitaryGroup (Qubits s) ℂ →
    IsBlockEncoding 1 a δ A U → IsBlockEncoding 1 a ε B V →
    IsBlockEncoding 1 a (δ + ε + 2 * Real.sqrt (δ * ε)) (A * B) (U * V)

/-- **GSLW Corollary 55.** If `U_j` is a `(1, a, ε)`-block-encoding of a unitary `W_j` for each
`j ∈ [K]`, all on the same ancillas, then `∏_j U_j` is a `(1, a, 4K²ε)`-block-encoding of `∏_j W_j`. -/
def Corollary55 : Prop :=
  ∀ (s a K : ℕ) (ε : ℝ) (W : Fin K → Op s) (U : Fin K → Op (a + s)),
    (∀ j, W j ∈ unitaryGroup (Qubits s) ℂ) → (∀ j, IsBlockEncoding 1 a ε (W j) (U j)) →
    IsBlockEncoding 1 a (4 * (K : ℝ) ^ 2 * ε) (List.ofFn W).prod (List.ofFn U).prod

/-- The statement of item `BEPROD`: GSLW Lemma 53 with the error its proof's inequality gives, the
printed error under `‖B‖ ≤ β`, the first equality of its proof, Lemma 54 and Corollary 55. -/
def Statement : Prop :=
  Lemma53 ∧ Lemma53Printed ∧ BlockProduct ∧ Lemma54 ∧ Corollary55

end QCertBench.BEPROD
