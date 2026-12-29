import QAlgLib.BLOCKENC.Model
import QAlgLib.CTMODEL.Statement
import QAlgLib.QSPCHAR.Statement

/-!
# LIUQSVTSIM: Hamiltonian simulation by singular value transformation (statement)

Item `LIUQSVTSIM` (`items/LIUQSVTSIM/ITEM.md`), library block `liuqsvtsim` (wave 12), family `USYN`,
an input of blocks `liuqdrift` and `liuusyn`. This file defines and states; it proves nothing. Every
definition below is part of the frozen statement.

## Source (read on rendered pages on 2026-12-08, restated here in our words)

Liu et al., arXiv:2610.18589v1 (registry key `arxiv:2610.18589`, library label `Liu26`), Lemma 3 with
(4) and the two paragraphs after it, p. 4; Definitions 1 and 2, the composition rule and the meaning
of "query", p. 3. Their `[29]` is Gilyén, Su, Low and Wiebe (`GSLW`, arXiv:1806.01838v1).

* **Definition 1.** A unitary `Ũ` on `n + m` qubits implements `U ∈ U(2ⁿ)` to error `ε` if
  `‖Ũ(|0^m⟩ ⊗ I) − |0^m⟩ ⊗ U‖ ≤ ε`, "where the ancillas are written first". On a shared ancilla
  register, implementations with errors `ε₁`, `ε₂` compose to one with error `ε₁ + ε₂`.
* **Definition 2.** A unitary `U_A` on `a + n` qubits is an `(α, a, η)`-block encoding of `A` if
  `‖A − α(⟨0^a| ⊗ I)U_A(|0^a⟩ ⊗ I)‖ ≤ η`. One query is one application of `U_A`, of `U_A†`, or of
  the singly controlled version of either.
* **Lemma 3.** Let `U_A` be an `(α, a, 0)`-block encoding of a Hermitian `A`, `t ∈ ℝ` and
  `δ ∈ (0, 1/2)`. There is a circuit `𝒮_t(U_A)` that implements `e^{iAt}` to error `δ` in the sense
  of Definition 1 with `Q_t = O(α|t| + log(1/δ))` queries. For `θ = eα|t|/2 ∈ (0, 1)` also
  `Q_t = O(1 + log(1/δ)/log(1/θ))` (4). "If each query, including controlled queries and inverses,
  has implementation error at most `η`, the overall implementation error is at most `δ + Q_tη`."
* **The proof** (first paragraph). The query bounds are those of GSLW Theorem 58 and Lemma 59, with
  `q = 1` and `q = log(1/θ)`, for the block-encoding error `δ' = δ²/2`; the full-output error is then
  at most `√(2δ') = δ`. The errors of the queries add up by the composition rule.
* **The other gates** (second paragraph, no proof given). Beyond the queries, the circuit uses
  `O((a + 1)Q_t)` Clifford and Toffoli gates, `O(Q_t)` single-qubit rotations, and `O(a + 1)`
  reusable clean workspace qubits for the zero-ancilla phase operations.

Logarithms are natural (p. 3).

## How the statement reads it (each point is a reading choice in `ITEM.md`)

* **One claim, `Lemma3`,** with every part of the lemma and the counts of the second paragraph.
* **Constants and order of choice.** One constant `C` serves all the `O`'s and is chosen first. Then
  come `a, n, α, t, δ`, then the circuit, then `A` and `U_A`. So the circuit does not depend on `A` or
  on `U_A`, which it reaches by queries only. Both query bounds hold for the same circuit.
* **The gates** are the alphabet `Sym a n`: the four kinds of query and nothing else that depends on
  `U_A`; the Clifford gates `H`, `S`, `S†`, `X`, `CNOT`; the Toffoli gate; and the rotation
  `e^{−iφσ_z}` with an exact real angle (GSLW Figure 1). Counts and operator come from the same list.
* **The second paragraph** is stated because its counts can be read off from the circuit that the
  cited proof builds, with item `MCGATE`'s Toffoli network (Nielsen–Chuang Fig. 4.10) for its
  multi-controlled gates, and two rotations and two `CNOT` gates for each of its controlled rotations
  (GSLW Figure 1c). `m` counts all ancillas: the `a` of `U_A`, the two of GSLW Theorem 58 and the
  workspace. It does not grow with `Q_t`: the workspace is reused.
* **Definition 1** is `Implements`: a unitary, with item `CTMODEL`'s `ImplementsWithin`. That
  definition writes the data qubits first and the ancillas last, a relabeling of the wires.
* **Definition 2 with `η = 0`** is item `BLOCKENC`'s `IsBlockEncoding α a 0 A U`: the ancillas first,
  `α > 0`.
* **Imperfect queries.** In place of each query stands a unitary that implements it to error `η`,
  possibly with `m'` further clean ancillas, shared by all queries. Two uses of the same query may
  have different implementations. All other gates are exact (`CarriesOut`).

Not claimed: the printed count `3r(eα|t|/2, ε/6)` of GSLW Theorem 58, and any classical running time.

Auto-approved 2026-12-08 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QAlgLib.LIUQSVTSIM

open Matrix QAlgLib.CIRCUIT
open QAlgLib.BLOCKENC (IsBlockEncoding)
open QAlgLib.CTMODEL (ImplementsWithin pad)

noncomputable section

/-! ### The gates -/

/-- The gate symbols of the circuit, by the number of qubits they act on. `U_A` acts on `a + n`
qubits, its `a` ancillas first; the control of a controlled gate is its first qubit. -/
inductive Sym (a n : ℕ) : ℕ → Type
  /-- The query `U_A`. -/
  | U : Sym a n (a + n)
  /-- The query `U_A†`. -/
  | Udag : Sym a n (a + n)
  /-- The query controlled `U_A`. -/
  | cU : Sym a n (1 + (a + n))
  /-- The query controlled `U_A†`. -/
  | cUdag : Sym a n (1 + (a + n))
  /-- The Hadamard gate. -/
  | H : Sym a n 1
  /-- The phase gate `S = diag(1, i)`. -/
  | S : Sym a n 1
  /-- `S† = diag(1, −i)`. -/
  | Sdag : Sym a n 1
  /-- The bit flip `X`. -/
  | X : Sym a n 1
  /-- `CNOT`. -/
  | CNOT : Sym a n (1 + 1)
  /-- The Toffoli gate, its target last. -/
  | Tof : Sym a n (1 + (1 + 1))
  /-- The single-qubit rotation `e^{−iφσ_z}`. -/
  | rz (φ : ℝ) : Sym a n 1

/-- The matrix of each symbol when the block encoding is `U`: `controlled U = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U`,
and `e^{−iφσ_z} = diag(e^{−iφ}, e^{iφ})` is item `QSPCHAR`'s `phase (−φ)`. -/
def Sym.mat {a n : ℕ} (U : Op (a + n)) : ∀ k, Sym a n k → Op k
  | _, .U => U
  | _, .Udag => Uᴴ
  | _, .cU => controlled U
  | _, .cUdag => controlled Uᴴ
  | _, .H => Gate.H.mat
  | _, .S => (Gate.phase (Real.pi / 2)).mat
  | _, .Sdag => (Gate.phase (-(Real.pi / 2))).mat
  | _, .X => Gate.X.mat
  | _, .CNOT => (Gate.ctrl Gate.X).mat
  | _, .Tof => (Gate.ctrl (Gate.ctrl Gate.X)).mat
  | _, .rz φ => op1 (QSPCHAR.phase (-φ))

section Counts

variable {a n : ℕ}

/-- The symbol is a query: `U_A`, `U_A†`, or the singly controlled version of either. -/
def Sym.isQuery : ∀ k, Sym a n k → Bool
  | _, .U => true
  | _, .Udag => true
  | _, .cU => true
  | _, .cUdag => true
  | _, _ => false

/-- The symbol is a Clifford gate or the Toffoli gate. -/
def Sym.isCliffordToffoli : ∀ k, Sym a n k → Bool
  | _, .H => true
  | _, .S => true
  | _, .Sdag => true
  | _, .X => true
  | _, .CNOT => true
  | _, .Tof => true
  | _, _ => false

/-- The symbol is a single-qubit rotation. -/
def Sym.isRotation : ∀ k, Sym a n k → Bool
  | _, .rz _ => true
  | _, _ => false

variable {N : ℕ}

/-- The number of queries of a circuit, the source's `Q_t`. -/
def queries (S : Circuit (Sym a n) N) : ℕ :=
  Circuit.count Sym.isQuery S

/-- The number of Clifford and Toffoli gates of a circuit. -/
def cliffordToffoli (S : Circuit (Sym a n) N) : ℕ :=
  Circuit.count Sym.isCliffordToffoli S

/-- The number of single-qubit rotations of a circuit. -/
def rotations (S : Circuit (Sym a n) N) : ℕ :=
  Circuit.count Sym.isRotation S

end Counts

/-! ### The target and its implementations -/

/-- `e^{iAt}`. -/
def evolution {n : ℕ} (A : Op n) (t : ℝ) : Op n :=
  NormedSpace.exp (((t : ℂ) * Complex.I) • A)

/-- **Liu26 Definition 1**: the unitary `V` on `n + m` qubits implements `U` to error `ε`. The `n` data
qubits come first and the `m` ancillas last. -/
def Implements {n m : ℕ} (V : Op (n + m)) (U : Op n) (ε : ℝ) : Prop :=
  V ∈ unitaryGroup (Qubits (n + m)) ℂ ∧ ImplementsWithin V U ε

/-- Where an implementation of an instruction acts, when the instruction has the wires `w` in a
circuit on `n + m` qubits and `m'` further ancillas are appended to that circuit: first on `w`, then on
the `m'` further ancillas. -/
def withExtra {k n m : ℕ} (w : Fin k ↪ Fin (n + m)) (m' : ℕ) : Fin (k + m') ↪ Fin (n + (m + m')) :=
  (MCGATE.sumEmb w (Function.Embedding.refl (Fin m'))).trans
    (finCongr (Nat.add_assoc n m m')).toEmbedding

/-- **Imperfect queries.** `W` carries out the instruction `i` of a circuit on `n + m` qubits, with `m'`
further ancillas: if `i` is a query, `W` is a unitary that implements the query to error `η`, placed on
the wires of `i` and the `m'` ancillas; if not, `W` is the gate of `i` itself. -/
def CarriesOut {a n m m' : ℕ} (U : Op (a + n)) (η : ℝ) (i : Instr (Sym a n) (n + m))
    (W : Op (n + (m + m'))) : Prop :=
  ∃ V : Op (i.arity + m'), W = embed (withExtra i.wires m') V ∧
    if Sym.isQuery i.arity i.gate then Implements V (Sym.mat U i.arity i.gate) η
    else V = pad (Nat.le_add_right i.arity m') (Sym.mat U i.arity i.gate)

/-! ### Lemma 3 -/

/-- **Liu26 Lemma 3**, with (4) and the gate counts of the second paragraph after it. There is a
constant `C` such that for all `a`, `n`, `α > 0`, `t ∈ ℝ` and `δ ∈ (0, 1/2)` there are `m` and a circuit
`S` on `n` data qubits and `m` ancillas with the following properties. Let `Q` be its number of
queries.
* `Q ≤ C(α|t| + log(1/δ))`.
* (4): if `θ = eα|t|/2` lies in `(0, 1)`, then `Q ≤ C(1 + log(1/δ)/log(1/θ))`.
* `S` has at most `C(a + 1)Q` Clifford and Toffoli gates, at most `CQ` single-qubit rotations, and
  `m ≤ C(a + 1)`.
* For every Hermitian `A` and every `(α, a, 0)`-block encoding `U` of `A`:
  * `S` with the block encoding `U` implements `e^{iAt}` to error `δ`;
  * if a list `Ws` of operators carries out the instructions of `S` one by one, each query to error
    `η`, then their product, the first instruction acting first, implements `e^{iAt}` to error
    `δ + Qη`. -/
def Lemma3 : Prop :=
  ∃ C : ℝ, ∀ (a n : ℕ) (α t δ : ℝ), 0 < α → 0 < δ → δ < 1 / 2 →
    ∃ (m : ℕ) (S : Circuit (Sym a n) (n + m)),
      (queries S : ℝ) ≤ C * (α * |t| + Real.log (1 / δ)) ∧
      (∀ θ : ℝ, θ = Real.exp 1 * α * |t| / 2 → 0 < θ → θ < 1 →
        (queries S : ℝ) ≤ C * (1 + Real.log (1 / δ) / Real.log (1 / θ))) ∧
      (cliffordToffoli S : ℝ) ≤ C * ((a + 1) * queries S) ∧
      (rotations S : ℝ) ≤ C * queries S ∧
      (m : ℝ) ≤ C * (a + 1) ∧
      ∀ (A : Op n) (U : Op (a + n)), A.IsHermitian → IsBlockEncoding α a 0 A U →
        Implements (Circuit.eval (Sym.mat U) S) (evolution A t) δ ∧
        ∀ (m' : ℕ) (η : ℝ) (Ws : List (Op (n + (m + m')))),
          List.Forall₂ (CarriesOut U η) S Ws →
            Implements Ws.reverse.prod (evolution A t) (δ + queries S * η)

/-! ### The statement -/

/-- **The statement of item `LIUQSVTSIM`**: Liu26 Lemma 3. -/
def Statement : Prop :=
  Lemma3

end

end QAlgLib.LIUQSVTSIM
