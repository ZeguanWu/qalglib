import QCertBench.BLOCKENC.Model

/-!
# BLOCKENC: block encodings (statement)

Item `BLOCKENC` (`items/BLOCKENC/ITEM.md`), library block `blockenc`. The definitions are in
`QCertBench.BLOCKENC.Model`, whose header records the model and quotes the sources. This file
states; it proves nothing. `QCertBench.BLOCKENC.Main` states `statement : Statement`, which
step 3 proves.

## What is stated

The block is mostly definitions: GSLW Definition 43 (`IsBlockEncoding`), the embedding `A_e`
(`pad`), the projector `|0⟩⟨0|^{⊗a} ⊗ I` (`zeroProj`) and LC16's standard form
(`IsStandardForm`). The claims below are what GSLW (arXiv:1806.01838v1) state about block
encodings with a reason, each with its locator:

* `NormBound`, GSLW p. 41, after Definition 43: "Note that since `‖U‖ = 1` we necessarily have
  `‖A‖ ≤ α + ε`."
* `Trivial`, GSLW Definition 44 (p. 41): "A unitary matrix is a `(1, 0, 0)`-block-encoding of
  itself."

Not stated, because the sources assert them without proof (AGENTS.md rule 5; issue BE-5 in
`ITEM.md`): that `A_e` is faithful and respects sums and products (GSLW p. 41), that a block
encoding is the projected unitary encoding with `Π̃ = Π = |0⟩⟨0|^{⊗a} ⊗ I` (GSLW pp. 5, 41), and
that LC16's standard form is the same notion with a prepared ancilla state (the block's
sentence). `QCertBench.BLOCKENC.Sanity` proves them only as checks that the definitions match
the sources' descriptions. Also not stated: GSLW's sentences after Definition 44 on
`ε`-approximate implementations, and the `C_ΠNOT` gate count of p. 41 (cited to [HLZ+17]).
-/

namespace QCertBench.BLOCKENC

open Matrix QCertBench.CIRCUIT
open scoped Matrix.Norms.L2Operator

/-- **GSLW p. 41, after Definition 43**: if `U` is an `(α, a, ε)`-block-encoding of `A`, then
`‖A‖ ≤ α + ε` ("since `‖U‖ = 1`"). -/
def NormBound : Prop :=
  ∀ (s a : ℕ) (α ε : ℝ) (A : Op s) (U : Op (a + s)), IsBlockEncoding α a ε A U → ‖A‖ ≤ α + ε

/-- **GSLW Definition 44 (trivial block-encoding)**: a unitary `U` on `s` qubits, with no
ancilla, is a `(1, 0, 0)`-block-encoding of itself. -/
def Trivial : Prop :=
  ∀ (s : ℕ) (U : Op s), U ∈ unitaryGroup (Qubits s) ℂ → IsBlockEncoding 1 0 0 U (trivialEnc U)

/-- The statement of item `BLOCKENC`: GSLW's norm bound for block encodings and Definition 44. -/
def Statement : Prop :=
  NormBound ∧ Trivial

end QCertBench.BLOCKENC
