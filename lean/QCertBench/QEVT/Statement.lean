import QCertBench.BLOCKENC.Model
import QCertBench.QSVT.Statement

/-!
# QEVT: polynomial eigenvalue transformation of arbitrary parity (statement)

Item `QEVT` (`items/QEVT/ITEM.md`), library block `qevt`, a target of the QSVT family. This file
states; it proves nothing. `QCertBench.QEVT.Main` states `statement : Statement`, which step 3 proves.

## Source

A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond: exponential
improvements for quantum matrix arithmetics*, arXiv:1806.01838v1 (library source `GSLW`, registry key
`arxiv:1806.01838`), §5, pp. 48–49. Formulas checked against rendered PDF pages on 2026-11-06.

* **Theorem 56** (Polynomial eigenvalue transformation of arbitrary parity, p. 48). "Suppose that `U`
  is an `(α, a, ε)`-encoding of a Hermitian matrix `A`. If `δ ≥ 0` and `P_ℜ ∈ ℝ[x]` is a degree-`d`
  polynomial satisfying that for all `x ∈ [−1, 1]`: `|P_ℜ(x)| ≤ 1/2`. Then there is a quantum circuit
  `Ũ`, which is an `(1, a + 2, 4d√(ε/α) + δ)`-encoding of `P_ℜ(A/α)`, and consists of `d`
  applications of `U` and `U†` gates, a single application of controlled-`U` and `O((a + 1)d)` other
  one- and two-qubit gates. Moreover we can compute a description of such a circuit with a classical
  computer in time `O(poly(d, log(1/δ)))`."
* **Its proof** (p. 49). "First note that for a Hermitian matrix `A` and for any even/odd polynomial
  `P ∈ ℂ[x]` we have that `P^{(SV)}(A) = P(A)`. Now let `P_ℜ^{(even)}(x) := P_ℜ(x) + P_ℜ(−x) ≤ 1`, and
  let `P_ℜ^{(odd)}(x) := P_ℜ(x) − P_ℜ(−x) ≤ 1`. Then we can implements both `P_ℜ^{(even)}(x)` and
  `P_ℜ^{(odd)}(x)` using Corollary 18 and we can take an equal `1/2` linear combination of them by
  Lemma 22. Using the notation of Figure 1 the final circuit is simply
  `(H ⊗ H ⊗ I)U_{Φ^{(c)}}(H ⊗ H ⊗ I)`, where `H` denotes the Hadamard gate."
* **Lemma 19** (p. 20), whose notation the proof uses: "A controlled version of `U_Φ` can be built
  similarly just replacing the `n` single qubit gates by controlled gates, and in case `n` is odd
  replacing one `U` gate with a controlled `U` gate. For a set of vectors `{Φ^{(k)} ∈ ℝⁿ}` a
  multi-controlled alternating phased sequence `∑_k |k⟩⟨k| ⊗ U_{Φ^{(k)}}` can be implemented similarly
  by replacing the single qubit gates with multiply controlled single qubit gates of the form
  `∑_k |k⟩⟨k| ⊗ e^{iφ^{(k)}}`." Figure 1c draws the controlled phase as an open-controlled
  `e^{−iφ^{(0)}σ_z}` and a controlled `e^{−iφ^{(1)}σ_z}` between two `C_ΠNOT` gates.
* **p. 41**: for a block-encoding, the `C_ΠNOT` of Figure 1 "is just a Toffoli gate on `a + 1` qubits,
  which can be implemented by `O(a + 1)` two-qubit gates and using a single additional ancilla qubit
  [HLZ+17]".

## Where the statement differs from the print (each point is a reading choice in `ITEM.md`)

* **`‖A‖ ≤ α` is added** (issue QEVT-1). Without it the printed claim is false: `s = a = 0`, `U = I`,
  `α = 1`, `ε = 100`, `A = 101`, `P_ℜ(x) = x/2`, `δ = 0`. Then `U` is a `(1, 0, 100)`-encoding of `A`,
  `P_ℜ(A/α) = 50.5`, and no unitary is a `(1, 2, 40)`-encoding of it, since an encoding forces
  `‖P_ℜ(A/α)‖ ≤ 1 + 40` (`Sanity.printed_false`). The proof needs it: Lemma 22 assumes both matrices
  have norm at most `1`, and here one of them is `A/α`.
* **The counts are those of the proof's circuit**, with `N = max(d, 2)` steps: `N − 1` uses of `U` and
  `U†` together, one controlled `U`, `2N` gates `C_ΠNOT`, `N` controlled phase gates and four
  Hadamards. For `d ≥ 2` this is "`d` applications of `U` and `U†` gates, a single application of
  controlled-`U`", the controlled `U` being one of the `d` (Lemma 19's "replacing one `U` gate with a
  controlled `U` gate"). For `d ≤ 1` the proof's circuit needs `N = 2` (issue QEVT-2): the even part is
  a constant, and Corollary 18 gives a constant other than `1` only with `n ≥ 2` (it is false at
  `n = 0`, issue QSVT-4).
* **Excluded (rule 5):** "`O((a + 1)d)` other one- and two-qubit gates", which rests on the cited
  decomposition of the Toffoli gate (p. 41, [HLZ+17]; issue QEVT-3); the statement gives the exact
  counts in Figure 1's notation instead. "Moreover we can compute a description … in time
  `O(poly(d, log(1/δ)))`", which rests on Corollary 10's cited phase computation (issue QSPR-3).
* **`δ`.** The circuit uses exact phases (Corollary 10's existence, item `QSPREAL`), chosen before `δ`,
  and the error bound holds for every `δ ≥ 0`, so also at `δ = 0`.
* **"by Lemma 22"** in the proof is read as GSLW Lemma 52 (the linear combination); the error
  `4d√(ε/α)` comes from Lemma 22 (robustness), which the proof does not mention (issue QEVT-4). The
  "`≤ 1`" of the two parts is `|·| ≤ 1` on `[−1, 1]`.
* **The proof's first sentence** is stated as `SVFunction`, a local derivation (rule 4): the source
  asserts it with "note that" and the proof uses it.

## Model (each point is a reading choice in `ITEM.md`)

* **Encodings** are item `BLOCKENC`'s `IsBlockEncoding` (GSLW Definition 43) on item `CIRCUIT`'s
  registers. `A : Op s` is Hermitian (`Matrix.IsHermitian`), `U : Op (a + s)` has its `a` ancillas
  first. `‖·‖` is the L2 operator norm, as in `BLOCKENC`.
* **The output register** has `1 + (1 + a) + s` qubits: the control `c` of the proof's `Φ^{(c)}`, then
  the ancilla of Corollary 18 and Lemma 19 (the `|+⟩` qubit, target of the `C_ΠNOT` gates), then the
  `a` ancillas of `U`, then the system. So the encoding is a `(1, 1 + (1 + a), ·)`-encoding: the
  printed `a + 2`, with the order of the ancillas shown in the type.
* **`P_ℜ(A/α)`** is `Polynomial.aeval (α⁻¹ • A) P_ℜ`, the polynomial evaluated at the matrix.
* **The circuit** is a `CIRCUIT` circuit over the alphabet `Sym a s`, the gates of Figure 1 and of the
  proof: `U`, `U†`, controlled `U` (control first), `C_ΠNOT` for `Π = |0⟩⟨0|^{⊗a} ⊗ I` (Definition 2,
  `QSVT.cNot` of `BLOCKENC.zeroProj`), the Hadamard gate, and `∑_c |c⟩⟨c| ⊗ e^{−iφ_cσ_z}` on two
  qubits, Lemma 19's multiply controlled single-qubit gate with `m = 1` (`crzMat`). `U`, `U†` and
  controlled `U` are what the source grants; there is no controlled `U†` (rule 3). The circuit is chosen
  from `a, s, P_ℜ` before `α, ε, A, U, δ`, and its counts are `Circuit.count` of the same list.
* **`SVFunction`** is on every finite-dimensional complex inner product space `E`, with item `QSVT`'s
  reading of `P^{(SV)}` (`svOdd`, `svEven` of a decomposition `IsSVD Π Π̃ A`). "Hermitian" is
  `IsSelfAdjoint`, "even/odd polynomial" is `QSPCHAR.IsEvenPoly`, `IsOddPoly` (coefficients), `P(A)` is
  `Polynomial.aeval A P`. The source's square matrix is the case `Π = Π̃ = I`; on `img Π` the even form
  is `P(A)Π`.

Auto-approved 2026-11-06 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.QEVT

open Matrix Polynomial QCertBench.CIRCUIT QCertBench.BLOCKENC
open QCertBench.QSVT (IsSVD svOdd svEven polyFun cNot)
open QCertBench.QSPCHAR (IsEvenPoly IsOddPoly)
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

universe u

/-! ### The first sentence of the proof -/

/-- **"For a Hermitian matrix `A` and for any even/odd polynomial `P ∈ ℂ[x]` we have that
`P^{(SV)}(A) = P(A)`"** (GSLW, proof of Theorem 56, p. 49), for every self-adjoint `A`, all orthogonal
projectors `Π`, `Π̃` and every singular value decomposition of `A` between `img Π` and `img Π̃`
(`QSVT.IsSVD`): `P^{(SV)}(A) = P(A)` for odd `P`, and `P^{(SV)}(A) = P(A)Π` for even `P`, which is
`P(A)` when `Π = I`, the source's square matrix. -/
def SVFunction (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :
    Prop :=
  ∀ (Pi Pit A : E →L[ℂ] E), IsStarProjection Pi → IsStarProjection Pit → IsSelfAdjoint A →
  ∀ (d dt : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E), IsSVD Pi Pit A d dt ς ψ ψt →
  ∀ P : ℂ[X],
    (IsOddPoly P → svOdd (polyFun P) d dt ς ψ ψt = aeval A P) ∧
    (IsEvenPoly P → svEven (polyFun P) d ς ψ = aeval A P * Pi)

/-! ### The gates of the circuit -/

/-- `∑_{c ∈ {0,1}} |c⟩⟨c| ⊗ e^{−iφ_cσ_z}` on two qubits, the control `c` on the first: Lemma 19's
multiply controlled single-qubit gate `∑_k |k⟩⟨k| ⊗ e^{iφ^{(k)}}` for `m = 1`, which Figure 1c draws as an
open-controlled `e^{−iφ^{(0)}σ_z}` and a controlled `e^{−iφ^{(1)}σ_z}`. `e^{−iφσ_z}` is
`QSPCHAR.phase (−φ)`, as in item `QSVT`. -/
def crzMat (φ₀ φ₁ : ℝ) : Op (1 + 1) :=
  reindex (Fin.appendEquiv 1 1) (Fin.appendEquiv 1 1)
    (proj ![0] ⊗ₖ op1 (QSPCHAR.phase (-φ₀)) + proj ![1] ⊗ₖ op1 (QSPCHAR.phase (-φ₁)))

/-- The gate symbols of Theorem 56's circuit, by the number of qubits they act on: the oracle `U` on
`a + s` qubits, its inverse `U†`, controlled `U` (control first), the gate `C_ΠNOT` of Definition 2 for
`Π = |0⟩⟨0|^{⊗a} ⊗ I` on `1 + (a + s)` qubits (target first), the Hadamard gate, and the controlled phase
gate `crzMat φ₀ φ₁`. Nothing else is granted: no controlled `U†`. -/
inductive Sym (a s : ℕ) : ℕ → Type
  /-- The oracle `U`. -/
  | U : Sym a s (a + s)
  /-- `U†`. -/
  | Udag : Sym a s (a + s)
  /-- Controlled `U`, `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U`. -/
  | cU : Sym a s (1 + (a + s))
  /-- `C_ΠNOT` for `Π = |0⟩⟨0|^{⊗a} ⊗ I`. -/
  | cPi : Sym a s (1 + (a + s))
  /-- The Hadamard gate. -/
  | H : Sym a s 1
  /-- `∑_c |c⟩⟨c| ⊗ e^{−iφ_cσ_z}`. -/
  | crz (φ₀ φ₁ : ℝ) : Sym a s (1 + 1)

/-- The matrices of the symbols when the oracle is `U`: `U`, `U†`, `CIRCUIT.controlled U`,
`QSVT.cNot (BLOCKENC.zeroProj a s)`, `CIRCUIT.Gate.H.mat`, `crzMat φ₀ φ₁`. -/
def Sym.mat {a s : ℕ} (U : Op (a + s)) : ∀ k, Sym a s k → Op k
  | _, .U => U
  | _, .Udag => Uᴴ
  | _, .cU => controlled U
  | _, .cPi => cNot (zeroProj a s)
  | _, .H => Gate.H.mat
  | _, .crz φ₀ φ₁ => crzMat φ₀ φ₁

section Counts

variable {a s n : ℕ}

/-- The number of `U` instructions. -/
def countU (C : Circuit (Sym a s) n) : ℕ :=
  Circuit.count (fun _ g => match g with | .U => true | _ => false) C

/-- The number of `U†` instructions. -/
def countUdag (C : Circuit (Sym a s) n) : ℕ :=
  Circuit.count (fun _ g => match g with | .Udag => true | _ => false) C

/-- The number of controlled-`U` instructions. -/
def countCU (C : Circuit (Sym a s) n) : ℕ :=
  Circuit.count (fun _ g => match g with | .cU => true | _ => false) C

/-- The number of `C_ΠNOT` instructions. -/
def countPi (C : Circuit (Sym a s) n) : ℕ :=
  Circuit.count (fun _ g => match g with | .cPi => true | _ => false) C

/-- The number of controlled phase gates. -/
def countCrz (C : Circuit (Sym a s) n) : ℕ :=
  Circuit.count (fun _ g => match g with | .crz _ _ => true | _ => false) C

/-- The number of Hadamard gates. -/
def countH (C : Circuit (Sym a s) n) : ℕ :=
  Circuit.count (fun _ g => match g with | .H => true | _ => false) C

end Counts

/-! ### Theorem 56 -/

/-- **GSLW Theorem 56**, with `‖A‖ ≤ α` added (issue QEVT-1), the counts of the proof's circuit
(QEVT-2), and without the gate count `O((a + 1)d)` and the classical running time (rule 5). For all
`a, s` and every real `P_ℜ` of degree `d` with `|P_ℜ| ≤ 1/2` on `[−1, 1]`, there is a circuit on
`1 + (1 + a) + s` qubits over `Sym a s`, with `N = max(d, 2)`:
* `N − 1` uses of `U` and `U†` together, one controlled `U`, `2N` gates `C_ΠNOT`, `N` controlled phase
  gates, four Hadamards, `4N + 4` instructions in all;
* for every `α, ε`, every Hermitian `A` with `‖A‖ ≤ α`, every `(α, a, ε)`-block-encoding `U` of `A`,
  and every `δ ≥ 0`, its operator is a `(1, 1 + (1 + a), 4d√(ε/α) + δ)`-block-encoding of `P_ℜ(A/α)`. -/
def Theorem56 : Prop :=
  ∀ (a s d : ℕ) (P : ℝ[X]), P.natDegree = d → (∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1 / 2) →
    ∃ C : Circuit (Sym a s) (1 + (1 + a) + s),
      countU C + countUdag C = max d 2 - 1 ∧ countCU C = 1 ∧ countPi C = 2 * max d 2 ∧
      countCrz C = max d 2 ∧ countH C = 4 ∧ Circuit.size C = 4 * max d 2 + 4 ∧
      ∀ (α ε : ℝ) (A : Op s) (U : Op (a + s)), IsBlockEncoding α a ε A U → A.IsHermitian →
        ‖A‖ ≤ α → ∀ δ : ℝ, 0 ≤ δ →
          IsBlockEncoding 1 (1 + (1 + a)) (4 * d * √(ε / α) + δ) (aeval ((α : ℂ)⁻¹ • A) P)
            (Circuit.eval (Sym.mat U) C)

/-! ### The statement -/

/-- The statement of item `QEVT`: the first sentence of the proof, on every finite-dimensional complex
inner product space, and Theorem 56. -/
def Statement : Prop :=
  (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E],
    SVFunction E) ∧ Theorem56

end

end QCertBench.QEVT
