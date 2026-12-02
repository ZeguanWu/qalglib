import QCertBench.AA.Query
import QCertBench.BLOCKENC.Model
import QCertBench.LCUEXACT.Model
import QCertBench.DYSONTRUNC.Statement

/-!
# DYSONSIM: Hamiltonian simulation by a truncated Dyson series, Low–Wiebe Theorem 3 (statement)

Item `DYSONSIM` (`items/DYSONSIM/ITEM.md`), library block `dysonsim`, a target of family DYSON, which
uses `dysontrunc`, `lcuexact`, `beprod`, `roaa` and `blockenc`. This file defines and states; it
proves nothing. `QCertBench.DYSONSIM.Main` proves `statement : Statement`.

## Source

G. H. Low, N. Wiebe, *Hamiltonian simulation in the interaction picture*, arXiv:1805.00675v2 (library
source `LW18`, registry key `arxiv:1805.00675`). Formulas checked on rendered PDF pages 4, 5, 6, 22–26.

* **Definition 2** (p. 4). "Given a matrix `H(s) : [0,t] → ℂ^{2^{n_s}×2^{n_s}}`, integer `M > 0`, and a
  promise `‖H‖ ≤ α`, assume there exists a unitary oracle `HAM-T ∈ ℂ^{M2^{n_a+n_s}×M2^{n_a+n_s}}` such that
  `HAM-T = (H/α ·; · ·)`, `H = Diagonal[H(0), H(t/M), ⋯, H((M−1)t/M)]`, (10)
  `⇒ (⟨0|_a ⊗ 𝟙_s) HAM-T (|0⟩_a ⊗ 𝟙_s) = ∑_{m=0}^{M−1} |m⟩⟨m| ⊗ H(mt/M)/α`." After it: "We assume that
  the query complexity to a controlled-unitary black-box is the same as that to the original black-box."
* **Theorem 3** (p. 5, restated p. 23). "Let `H(s) : [0,t] → ℂ^{2^{n_s}×2^{n_s}}`, let it be promised that
  `max_s ‖H(s)‖ ≤ α` and `⟨‖Ḣ‖⟩ = (1/t)∫₀ᵗ ‖dH(s)/ds‖ ds` and assume
  `M ∈ O((t²/ε)(⟨‖Ḣ‖⟩ + max_s ‖H(s)‖²))` in Definition 2. For all `t ∈ [0, 1/(2α)]` and `ε > 0`, an
  operation `W` can be implemented such that `‖W − 𝒯[e^{−i∫₀ᵗ H(s)ds}]‖ ≤ ε` with failure probability
  `O(ε)` with the following costs. 1. Queries to HAM-T: `O(log(1/ε)/log log(1/ε))`, 2. Qubits:
  `n_s + O(n_a + log((t²/ε)(⟨‖Ḣ‖⟩ + max_s‖H(s)‖²)))`, 3. Primitive gates:
  `O((n_a + log((t²/ε)(⟨‖Ḣ‖⟩ + max_s‖H(s)‖²))) log(1/ε)/log log(1/ε))`."
* **Appendix B** (pp. 22–26): Lemma 13 (the compression gadget), (B6)–(B13) (`DYS_K`), (B14)–(B15)
  (`COEF`, `TDS_β`), Lemma 14 and (B16) (`TDS = −TDS₂(REF ⊗ 𝟙)TDS₂†(REF ⊗ 𝟙)TDS₂`), and the tally on p. 26:
  "the number of HAM-T queries is `3K`"; "the qubit complexity is `n_s + O(n_a + log(M))`".
* **Corollary 4's proof** (p. 5) gives the meaning of `W` and of failure: "the (near-unitary) operations
  `W_j = (⟨0| ⊗ 𝟙_s)V_j(|0⟩ ⊗ 𝟙_s)`", "the failure probability of projecting onto `⟨0|`".

## Model (each point is a reading choice in `ITEM.md`)

* **Registers.** CIRCUIT's, ancillas first and the `n_s = s` system wires last, as in BLOCKENC. The
  time register has `d = ⌈log₂ M⌉ = Nat.clog 2 M` wires. `M` is any positive integer, as in Definition 2.
* **The oracle.** `HAM-T` is one black box `O` on `a + (d + s)` qubits, in the Query model of item `AA`:
  a universally quantified unitary, never implemented. `IsHamT` is Definition 2's implied block
  identity, on every label `m < M`. When `M = 2^d` that is literally BLOCKENC's `(α, a, 0)`-block-encoding of
  `∑_m |m⟩⟨m| ⊗ H(mt/M)`, written with LCUEXACT's `select` (`OracleForm`). When `M < 2^d`, the source's
  `M`-dimensional register has no qubit form, and the labels `m ≥ M` are left free, a weaker promise.
* **Access.** Controlled calls are granted by the sentence after Definition 2. Inverse calls are not
  mentioned there, but (B16) runs `TDS₂†`, and the tally counts it (`3K`), so the source's own proof uses
  them, at unit cost. `access` grants both. The theorem pins what is used: `2K` calls of controlled
  `HAM-T`, `K` of controlled `HAM-T†`, and no others (`simCalls`).
* **`H` is Hermitian on `[0,t]`.** The printed theorem says only `ℂ^{2^{n_s}×2^{n_s}}`, as Lemma 5 does. It is
  needed: for `H ≡ iα` the evolution has norm `e^{αt}` while a block of a unitary has norm at most `1`
  (`Sanity.not_without_hermitian`). The section's title is simulation of a Hamiltonian.
* **`𝒯 e^{−i∫H}`** is any `U` with `DYSONTRUNC.IsEvolutionOn H t U`, evaluated at `t`. The same item shows it
  exists, is unique on `[0,t]`, and agrees with `TORDERED.texp`. `Regular`, `maxNorm`, `avgDeriv` and `MBound`
  are DYSONTRUNC's.
* **`W`, success and failure.** `W` is the top-left block of the program's operator: BLOCKENC's `block`.
  One run starts in `|0⟩|ψ⟩` and measures all ancillas in the computational basis (CIRCUIT). Outcome `0` applies
  `W` to `ψ`. `Simulates` gives `‖W − U‖ ≤ ε` and failure probability at most `2ε`, for every unit `ψ`.
* **`K` and the corrected Lemma 5.** The printed Lemma 5 is false (issue DYST-1 of item DYSONTRUNC), and at
  `αt = 1/2 > 1/e` its short-time repair does not apply, so `K` is `correctedK` of `DYSONTRUNC.Lemma5Corrected`,
  evaluated at the step error `δ = stepError ε`.
* **`ε`.** The printed range is `ε > 0`; Lemma 5 needs `ε ≤ 2^{1−e}`; Lemma 14 costs a factor of `3`. So
  `δ = min(ε/3, 2^{1−e})`. Then `3δ ≤ ε`, for every `ε > 0`.
* **`M`.** The printed `M ∈ O((t²/ε)(⟨‖Ḣ‖⟩ + max‖H‖²))` cannot be an upper bound alone: it conflicts with
  `M > 0` when that quantity vanishes, and with Lemma 5's `M ≥ K²` when it is small. What the proof needs is
  Lemma 5's lower bound, and the only use of an upper bound is the qubit count. So `M` is public data, with
  `MBound` at `δ` as a hypothesis, and `QubitBound` is in terms of `log M`, for every `X ≥ M`, such as
  `X = c(t²/ε)(⟨‖Ḣ‖⟩ + max‖H‖²)`.
* **Order of choice.** `C` first. Then `a, s, M, α, t, ε`, all public. Then the program. Then `H`, `O`, `U`.
  The program never sees `⟨‖Ḣ‖⟩` or `max‖H‖`; they enter only through the hypothesis on `M`.
* **Queries** are the program's own count, the same program as the operator: exactly `3K` (`Theorem3`). The
  `O(·)` has an explicit `C` (`QueryBound`), on `0 < ε < 1/e`, where `log log(1/ε) > 0`.
* **Qubits** are read from the program's type, `ancillas a M K + s`, and `QubitBound` bounds `ancillas`. The
  additive `1` keeps the `O(·)` meaningful when `a = 0` and `M = 1`.
* **Excluded (rule 5; issue DSIM-1).** The primitive-gate count: the source names no gate set, and its tally
  asserts the costs of `COMP` and of the uniform superposition without proof. Corollary 4 is also not part of
  this block (its range is `t ∈ [0, 1/(2α)]`); it belongs to the item that uses it.

Auto-approved 2026-11-02 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.DYSONSIM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.Query
open QCertBench.DYSONTRUNC (IsEvolutionOn Regular maxNorm MBound correctedK)
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## The oracle -/

/-- The single black box of the program, `HAM-T`. -/
inductive Box
  /-- `HAM-T`. -/
  | hamT
  deriving DecidableEq

/-- `HAM-T` acts on `a + (d + s)` qubits: its `a` ancillas, the `d` time wires, the `s` system wires. -/
def size (a d s : ℕ) : Box → ℕ := fun _ => a + (d + s)

/-- The access of `(B16)` and the sentence after Definition 2: inverse and controlled calls. -/
def access : Box → Access := fun _ => ⟨true, true⟩

/-- The box's unitary is `O`. -/
def boxes {a d s : ℕ} (O : Op (a + (d + s))) : ∀ i, Op (size a d s i) := fun _ => O

/-- **LW18 Definition 2, (10)**, on the `d`-qubit time register: `O` is unitary and
`(⟨0|_a ⊗ 𝟙) O (|0⟩_a ⊗ 𝟙)` sends `|m⟩|ψ⟩` to `|m⟩(H(mt/M)/α)|ψ⟩`, for each label `m < M`. -/
def IsHamT {a d s : ℕ} (M : ℕ) (α t : ℝ) (H : ℝ → Op s) (O : Op (a + (d + s))) : Prop :=
  O ∈ unitaryGroup (Qubits (a + (d + s))) ℂ ∧
    ∀ x : Qubits d, toNat x < M → ∀ ψ : State s,
      act (block O) (tensor (ket x) ψ) =
        tensor (ket x) (act (((α : ℝ) : ℂ)⁻¹ • H ((toNat x : ℝ) * t / M)) ψ)

/-! ## The parameters -/

/-- The error budget of one Lemma 5 call: `δ = min(ε/3, 2^{1−e})`. -/
def stepError (ε : ℝ) : ℝ :=
  min (ε / 3) ((2 : ℝ) ^ (1 - Real.exp 1))

/-- The truncation order `K`: `correctedK` at the step error. -/
def order (ε : ℝ) : ℕ :=
  correctedK (stepError ε)

/-- The number of ancilla qubits of the program: `a` for `HAM-T`; `d` time wires; `d + 1` for the
registers `e, f` of the comparator; `n_c = ⌈log₂(K+1)⌉` and `n_b = n_c + 1` for the counters; one
qubit holding the control of `CC-U_k`; and one for the rotation that makes `β = 2`. -/
def ancillas (a M K : ℕ) : ℕ :=
  a + 2 * Nat.clog 2 M + 2 * Nat.clog 2 (K + 1) + 4

/-- The program's calls: `2K` of controlled `HAM-T`, `K` of controlled `HAM-T†`, none other. -/
def simCalls (K : ℕ) : Box → Call → ℕ
  | .hamT, .ctrl => 2 * K
  | .hamT, .ctrlInv => K
  | _, _ => 0

/-! ## Simulation -/

/-- One run of the unitary `P` on `n + s` qubits implements `W = (⟨0| ⊗ 𝟙)P(|0⟩ ⊗ 𝟙)` with
`‖W − V‖ ≤ ε` and failure probability at most `2ε`: on input `|0⟩|ψ⟩`, `‖ψ‖ = 1`, the outcome `0` of the
`n` ancilla qubits leaves `|0⟩ ⊗ Wψ`, and has probability at least `1 − 2ε`. -/
def Simulates {n s : ℕ} (P : Op (n + s)) (V : Op s) (ε : ℝ) : Prop :=
  P ∈ unitaryGroup (Qubits (n + s)) ℂ ∧ ‖block P - V‖ ≤ ε ∧
    ∀ ψ : State s, ‖ψ‖ = 1 →
      measProj (Fin.castAddEmb s) (0 : Qubits n) (act P (tensor (ket 0) ψ)) =
        tensor (ket 0) (act (block P) ψ) ∧
      1 - 2 * ε ≤ prob (measProj (Fin.castAddEmb s)) (act P (tensor (ket 0) ψ)) (0 : Qubits n)

/-! ## The claims -/

/-- **LW18 Definition 2, its implied identity, for `M = 2^d`**: `IsHamT` is BLOCKENC's
`(α, a, 0)`-block-encoding of `∑_m |m⟩⟨m| ⊗ H(mt/M)`, in LCUEXACT's notation `select`, for `α > 0`. -/
def OracleForm : Prop :=
  ∀ (a d s M : ℕ) (α t : ℝ) (H : ℝ → Op s) (O : Op (a + (d + s))), M = 2 ^ d → 0 < α →
    (IsHamT M α t H O ↔
      IsBlockEncoding α a 0
        (LCUEXACT.select d fun m : Fin M => H ((m : ℕ) * t / M)) O)

/-- **LW18 Theorem 3**, without its gate count (issue DSIM-1), with `K` from the corrected Lemma 5
(DYST-1), and with explicit constants. For all `a, s, M > 0, α > 0`, `t ∈ [0, 1/(2α)]` and `ε > 0` there is a
program on `ancillas a M K + s` qubits, fixed before the oracle, with exactly the calls `simCalls K`, so `3K`
queries, such that for every Hermitian `H` with `max‖H‖ ≤ α` and `M` above Lemma 5's bound at `δ`, and every
`HAM-T` for it, one run simulates `𝒯 e^{−i∫₀ᵗ H}`, with error `ε` and failure probability at most `2ε`. -/
def Theorem3 : Prop :=
  ∀ (a s M : ℕ) (α t ε : ℝ), 0 < M → 0 < α → 0 ≤ t → t ≤ 1 / (2 * α) → 0 < ε →
    ∃ P : Program Box (size a (Nat.clog 2 M) s) access (ancillas a M (order ε) + s),
      (∀ i c, P.calls i c = simCalls (order ε) i c) ∧ P.queries = 3 * order ε ∧
      ∀ (H : ℝ → Op s) (O : Op (a + (Nat.clog 2 M + s))),
        (∀ x ∈ Set.Icc 0 t, (H x).IsHermitian) → Regular H t → maxNorm H t ≤ α →
        MBound H t (stepError ε) (order ε) M → IsHamT M α t H O →
        ∀ U : ℝ → Op s, IsEvolutionOn H t U →
          Simulates (P.eval (boxes O)) (U t) ε

/-- **Theorem 3, item 1, the `O(·)`**: `3K ≤ C log(1/ε)/log log(1/ε)` for `0 < ε < 1/e`, the range where
`log log(1/ε) > 0`, one `C` chosen first. -/
def QueryBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < Real.exp (-1) →
    ((3 * order ε : ℕ) : ℝ) ≤ C * (Real.log (1 / ε) / Real.log (Real.log (1 / ε)))

/-- **Theorem 3, item 2, the `O(·)`**, from the tally on p. 26: `ancillas ≤ C(n_a + log₂ X + 1)`, for every
`X ≥ M` when `M ≥ K²` (a part of `MBound`), one `C` chosen first. With
`X = c(t²/ε)(⟨‖Ḣ‖⟩ + max‖H‖²)`, this is the printed form, where such an `M` exists. -/
def QubitBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (a M K : ℕ) (X : ℝ), 0 < M → K ^ 2 ≤ M → (M : ℝ) ≤ X →
    (ancillas a M K : ℝ) ≤ C * ((a : ℝ) + Real.logb 2 X + 1)

/-- The statement of item `DYSONSIM`. -/
def Statement : Prop :=
  OracleForm ∧ Theorem3 ∧ QueryBound ∧ QubitBound

end

end QCertBench.DYSONSIM
