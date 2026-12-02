import QCertBench.QUBITIZATION.Model

/-!
# QUBITIZATION: qubitization (statement)

Item `QUBITIZATION` (`items/QUBITIZATION/ITEM.md`), library block `qubitization`. The definitions
are in `QCertBench.QUBITIZATION.Model`, whose header records the model and quotes the sources. This
file states; it proves nothing. `QCertBench.QUBITIZATION.Main` states `statement : Statement`.

## What is stated (LC16 = Low–Chuang, arXiv:1610.06546v3)

* `Lemma8`, LC16 Lemma 8 (p. 10): for a unitary `Ŝ` on the ancilla, `Ŵ` of Eq. (16) is an iterate
  of Eq. (6) with the same signal operator and signal state if and only if Eq. (17) holds:
  `⟨G|ŜÛ|G⟩ = Ĥ` and `⟨G|ŜÛŜÛ|G⟩ = I`.
* `Corollary9`, LC16 Corollary 9 (p. 10): if `Û² = I`, then `Ŝ = I` works.
* `Lemma10`, LC16 Lemma 10 (pp. 10–11): a circuit with one more qubit, one query to controlled-`Û`
  and one to controlled-`Û†`, implements `Û' = |0⟩⟨0| ⊗ Û + |1⟩⟨1| ⊗ Û†`, which encodes the same
  `Ĥ` with `|G'⟩ = |+⟩|G⟩` and meets Eq. (17) with `Ŝ = X ⊗ I` (Eq. (18)).
* `Theorem2`, LC16 Theorem 2 (p. 6), without its gate count: one program, fixed before the oracles,
  uses at most one query each to `Ĝ`, controlled-`Û` and their inverses and one additional qubit,
  and for every standard-form encoding of a Hermitian `Ĥ` it is an iterate of Eq. (6) for `Ĥ`.
* `Chebyshev`, LC16 p. 6 ("Observe that `Ŵ^N` efficiently produces Chebyshev polynomials
  `T_N[Ĥ]`") and the library edge to `cheb`: on each block `Ŵ^N` is the rotation by `Nθ_λ`, and the
  top-left block of `Ŵ^N` is `T_N(Ĥ)`, with Mathlib's `Polynomial.Chebyshev.T`.
* `Rotation`, LC16 Eqs. (5)–(7): `θ_λ = cos⁻¹ λ` has `cos θ_λ = λ` and `sin θ_λ = √(1 − λ²)`, the
  block matrix is `e^{−iŶθ_λ}`, and it lies in `SU(2)`.

Not stated (reasons in `ITEM.md`): Theorem 2's `O(log(dim(H_a)))` gate count (QUB-3, asserted
without proof); the eigenvalues `λ = ±1` inside `IsIterate` (QUB-1); the normal-matrix case of
Appendix A; GSLW's generalization (§3.2, blocks `jordanrot` and `qsvt`).
-/

namespace QCertBench.QUBITIZATION

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.Query
open scoped InnerProductSpace

/-- **LC16 Lemma 8 (Conditions on Qubitization).** For a signal oracle `Û` that implements the
Hermitian signal operator `Ĥ = ⟨G|Û|G⟩` and a unitary `Ŝ` on the ancilla, the iterate
`Ŵ = ((2|G⟩⟨G| − I)_a ⊗ I_s)ŜÛ` of Eq. (16) is an iterate of Eq. (6) for `Ĥ` with the signal state
`|G⟩` if and only if `⟨G|ŜÛ|G⟩ = Ĥ` and `⟨G|ŜÛŜÛ|G⟩ = I` (Eq. (17)). -/
def Lemma8 : Prop :=
  ∀ (a s : ℕ) (H : Op s) (g : State a) (U : Op (a + s)) (S : Op a),
    ‖g‖ = 1 → U ∈ unitaryGroup (Qubits (a + s)) ℂ → S ∈ unitaryGroup (Qubits a) ℂ →
    H.IsHermitian → sig g U = H →
    (IsIterate H g (iterate g S U) ↔
      sig g (onAnc s S * U) = H ∧ sig g (onAnc s S * U * (onAnc s S * U)) = 1)

/-- **LC16 Corollary 9 (Qubitization of Reflections).** If `Û² = I` and `⟨G|Û|G⟩ = Ĥ` is
Hermitian, then `Ŵ = ((2|G⟩⟨G| − I)_a ⊗ I_s)Û` is an iterate of Eq. (6) for `Ĥ` with the signal
state `|G⟩`. -/
def Corollary9 : Prop :=
  ∀ (a s : ℕ) (H : Op s) (g : State a) (U : Op (a + s)),
    ‖g‖ = 1 → U ∈ unitaryGroup (Qubits (a + s)) ℂ → U * U = 1 → H.IsHermitian → sig g U = H →
    IsIterate H g (onAnc s (reflG g) * U)

/-- **LC16 Lemma 10 (Existence of Qubitization)**, with the construction of its proof and
Eq. (18). For all `a, s` there is a circuit on one more qubit, `(1 + a) + s` in all, that queries
controlled-`Û` once, controlled-`Û†` once and nothing else, such that for every unitary `Û` that
implements a Hermitian `Ĥ = ⟨G|Û|G⟩`: the circuit is `Û' = |0⟩⟨0| ⊗ Û + |1⟩⟨1| ⊗ Û†`; it
implements the same signal operator with `|G'⟩ = |+⟩|G⟩`; and with `Ŝ = X ⊗ I` it satisfies the
conditions of Eq. (17). -/
def Lemma10 : Prop :=
  ∀ a s : ℕ, ∃ P : Program Unit (fun _ => a + s) (fun _ => access .U) (1 + a + s),
    P.calls () .ctrl = 1 ∧ P.calls () .ctrlInv = 1 ∧ P.queries = 2 ∧
    ∀ (H : Op s) (g : State a) (U : Op (a + s)),
      ‖g‖ = 1 → U ∈ unitaryGroup (Qubits (a + s)) ℂ → H.IsHermitian → sig g U = H →
      P.eval (fun _ => U) = uPrime U ∧
      sig (gPrime g) (uPrime U) = H ∧
      sig (gPrime g) (onAnc s (sPrime a) * uPrime U) = H ∧
      sig (gPrime g) (onAnc s (sPrime a) * uPrime U * (onAnc s (sPrime a) * uPrime U)) = 1

/-- **LC16 Theorem 2 (Qubitization)**, without its gate count (QUB-3). For all `a, s` there is a
program on one additional qubit, `(1 + a) + s` in all, fixed before the oracles, that makes at most
one query each to `Ĝ`, `Ĝ†`, controlled-`Û` and controlled-`Û†` and no other query, such that for
every Hermitian `Ĥ` encoded in standard form by `Ĝ, Û` (Definition 1), the program is an iterate of
Eq. (6) for `Ĥ` with the signal state `|+⟩Ĝ|0⟩`. -/
def Theorem2 : Prop :=
  ∀ a s : ℕ, ∃ P : Program Box (size a s) access (1 + a + s),
    (∀ i c, P.calls i c ≤ allowance i c) ∧ P.queries ≤ 4 ∧
    ∀ (H : Op s) (G : Op a) (U : Op (a + s)), IsStandardForm H G U → H.IsHermitian →
      IsIterate H (gPrime (act G (ket 0))) (P.eval (boxes G U))

/-- **LC16 p. 6, "`Ŵ^N` efficiently produces Chebyshev polynomials `T_N[Ĥ]`"** (library edge to
`cheb`). For an iterate `Ŵ` of a Hermitian `Ĥ`: on each block, `Ŵ^N` is the rotation by
`Nθ_λ = N cos⁻¹ λ`; and the top-left block `⟨G|Ŵ^N|G⟩` is `T_N(Ĥ)`. -/
def Chebyshev : Prop :=
  ∀ (a s : ℕ) (H : Op s) (g : State a) (W : Op (a + s)),
    ‖g‖ = 1 → H.IsHermitian → IsIterate H g W →
    (∀ (l : ℝ) (v : State s), ‖v‖ = 1 → act H v = (l : ℂ) • v → |l| < 1 → ∀ N : ℕ,
      act (W ^ N) (tensor g v) =
          (Real.cos (N * Real.arccos l) : ℂ) • tensor g v +
            (Real.sin (N * Real.arccos l) : ℂ) • gPerp g W l v ∧
        act (W ^ N) (gPerp g W l v) =
          -(Real.sin (N * Real.arccos l) : ℂ) • tensor g v +
            (Real.cos (N * Real.arccos l) : ℂ) • gPerp g W l v) ∧
    ∀ N : ℕ, sig g (W ^ N) = Polynomial.aeval H (Polynomial.Chebyshev.T ℂ N)

/-- **LC16 Eqs. (5)–(7).** For `λ ∈ [−1, 1]` and `θ_λ = cos⁻¹ λ`: `λ − i√(1 − λ²) =
cos θ_λ − i sin θ_λ` (as its real and imaginary parts), the block matrix is `e^{−iŶθ_λ}`, and it
lies in `SU(2)`. -/
def Rotation : Prop :=
  ∀ l : ℝ, -1 ≤ l → l ≤ 1 →
    Real.cos (Real.arccos l) = l ∧ Real.sin (Real.arccos l) = Real.sqrt (1 - l ^ 2) ∧
    rotBlock l = NormedSpace.exp ((-(Real.arccos l : ℂ) * Complex.I) • pauliYMat) ∧
    rotBlock l ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- The statement of item `QUBITIZATION`: LC16 Lemma 8, Corollary 9, Lemma 10, Theorem 2 (without
its gate count), the Chebyshev consequence, and Eqs. (5)–(7). -/
def Statement : Prop :=
  Lemma8 ∧ Corollary9 ∧ Lemma10 ∧ Theorem2 ∧ Chebyshev ∧ Rotation

end QCertBench.QUBITIZATION
