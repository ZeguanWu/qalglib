import QCertBench.JACOBIANGER.Statement
import QCertBench.QUBITIZATION.Model
import QCertBench.LCUEXACT.Model

/-!
# QUBSIM: optimal Hamiltonian simulation by qubitization, Low–Chuang Theorem 1 (statement)

Item `QUBSIM` (`items/QUBSIM/ITEM.md`), library block `qubsim`, the QUBSIM family's target, which
uses `qubitization`, `qsp`, `jacobianger` and, for Corollary 16, `lcuexact`. This file defines and
states; it proves nothing. `QCertBench.QUBSIM.Main` states `statement : Statement`.

## Source

G. H. Low, I. L. Chuang, *Hamiltonian simulation by qubitization*, Quantum 3, 163 (2019),
arXiv:1610.06546v3 (library source `LC16`, registry key `arxiv:1610.06546`). Formulas checked
against rendered PDF pages 3, 13, 14, 15 and 16 on 2026-10-31.

* **Theorem 1** (p. 3). "Let `(⟨G|_a ⊗ Î_s)Û(|G⟩_a ⊗ Î_s) = Ĥ ∈ ℂ^{N×N}` be Hermitian for some
  unitary `Û ∈ ℂ^{Nd×Nd}` and some state preparation unitary `Ĝ|0⟩_a = |G⟩_a ∈ ℂ^d`. Then `e^{−iĤt}`
  can be simulated for time `t`, error `ε` in spectral norm, and failure probability `O(ε)`, using at
  most `⌈log₂(N)⌉ + ⌈log₂(d)⌉ + 2` qubits in total, `Θ(Q)` queries to controlled-`Ĝ`, controlled-`Û`,
  and their inverses, and `O(Q log(d))` additional two-qubit quantum gates where
  `Q = min{q ∈ ℤ⁺ : ε ≥ 4|t|^q/(q! 2^q) = O((eτ/(2q))^q)} = O(t + log(1/ε))` (1)."
* **Eq. (32)** (p. 15), as printed:
  `e^{−iλt} = J₀(t) + 2 ∑_{k even>0} (−1)^{k/2} J_k(t) T_k(λ) + i2 ∑_{k odd>0} (−1)^{(k−1)/2} J_k(t) T_k(λ)`.
* **Eq. (33)**: "The error from truncating this expansion for `k > Q = q − 1`" is at most
  `∑_{k=q}^∞ 2|J_k(t)| ≤ 4t^q/(2^q q!) = O((et/q)^q)`.
* **Eq. (34)**, as printed: `Ã(λ) = J₀(t) + 2 ∑_{k even>0}^{Q} (−1)^{k/2} J_k(t) T_k(λ)`,
  `C̃(λ) = 2 ∑_{k odd>0}^{Q} (−1)^{(k−1)/2} J_k(t) T_k(λ)`, with
  `max_{λ∈[−1,1]} |Ã(λ) + iC̃(λ) − e^{−iλt}| ≤ ε`.
* **The end of the proof** (pp. 15–16): "One can perturb `Ã(λ), C̃(λ)` to construct approximations
  `A(λ) + iC(λ)` that are achievable, with error `max_{λ∈[−1,1]} |A(λ) + iC(λ) − e^{−iλt}| = O(√ε)`.
  Thus the overall procedure constructs a unitary `V̂_φ` that approximates the time-evolution operator
  with error `‖⟨+|_b⟨G|_a V̂_φ |G⟩_a|+⟩_b − e^{−iĤt}‖ = O(√ε)`. The failure probability is `O(ε)`, and
  solving for `Q` furnishes stated the number of queries to `Ŵ` and hence the oracles encoding
  `Ĥ = ⟨G|Û|G⟩`."
* **Corollary 16** (p. 16). "Given access to the oracles of Eq. (9) specifying a Hamiltonian
  `Ĥ = ∑_{j=1}^d α_j Û_j`, time evolution by `Ĥ` can be simulated for time `t` and error `ε` with
  `O(‖α‖₁ t + log(1/ε))` queries."

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers.** `N = 2^s`, `d = 2^a`, in the order of items `BLOCKENC` and `QUBITIZATION`: the
  ancilla first, the system last. The program acts on `1 + (1 + a) + s` qubits: the ancilla `b` of
  Theorem 4, the flag qubit of Lemma 10, the `a` qubits of `Ĝ`, the `s` qubits of `Ĥ`. That is
  `log₂ N + log₂ d + 2`, read off the program's type.
* **Oracles.** `Ĝ` and `Û` are the black boxes `QUBITIZATION.Box`, with the access of LC16
  Definition 1 (`QUBITIZATION.access`), any operators with `IsStandardForm H G U`, `Ĥ` Hermitian.
* **The simulation** is one run of the program, chosen before the oracles from `a, s, t, ε`: start
  in `|0⟩_{anc}|ψ⟩`, run, and measure all `2 + a` ancilla qubits in the computational basis
  (`CIRCUIT`). The state preparation and its inverse are inside the program and its counts.
  **Success** is the outcome `0`, which leaves `|0⟩ ⊗ B|ψ⟩` with `B = ⟨0|P|0⟩` (`BLOCKENC.block`).
* **Error and failure, with constants** (QUBSIM-2): `‖(B − e^{−iĤt})ψ‖ ≤ 8ε` and success probability
  at least `1 − 16ε`, for every unit `ψ`. No smallness of `ε` is assumed.
* **`e^{−iĤt}`** is `NormedSpace.exp ((-(I t)) • H)`, as in item `HAMSIM`.
* **`Θ(Q)`** (JA-6) is the program's own exact count: `2Q + 1` calls each of `Ĝ`, `Ĝ†`, `2Q` each of
  controlled-`Û`, controlled-`Û†`, and no other calls, so `8Q + 2` queries in all. Nothing is claimed
  about other programs: the optimality sentence after Theorem 1 cites a lower bound.
* **`Q`** is `degreeQ t ε`, the least `q ≥ 1` of Eq. (1), with the printed `|t|`.
  The second `O` of Eq. (1) is written with an explicit constant and an additive `1`, the first with
  `τ` read as `|t|`.
* **Eqs. (32), (34)** are corrected: the printed sign of `iC̃` is that of `e^{+iλt}` (QUBSIM-3,
  refuted in `Sanity`). `cTilde` has the minus sign.
* **Out of the target** (rule 5, issues in `ITEM.md`): the `O(Q log(d))` additional two-qubit gates
  (QUB-3); optimality and every lower bound (JA-6); "can be computed in classical `O(poly(Q))` time"
  (QSP-6); Corollary 15 (block `besparse`, not done); Corollary 17; Table 1's sharper scaling.

Auto-approved 2026-10-31 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.QUBSIM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.Query QCertBench.QUBITIZATION
open QCertBench.LCUEXACT
open scoped Nat

noncomputable section

/-! ## Eq. (1) -/

/-- The bound of **Eq. (1)** and **Eq. (33)**: `4|t|^q/(2^q q!)`. -/
def tailBound (t : ℝ) (q : ℕ) : ℝ :=
  4 * |t| ^ q / (2 ^ q * q !)

/-- **Eq. (1)**: `Q = min{q ∈ ℤ⁺ : ε ≥ 4|t|^q/(q! 2^q)}`. (`sInf` of a set of naturals is its least
element; `QSpec` shows that the set is not empty for `ε > 0`.) -/
def degreeQ (t ε : ℝ) : ℕ :=
  sInf {q : ℕ | 1 ≤ q ∧ tailBound t q ≤ ε}

/-! ## Eq. (34) -/

/-- **Eq. (34)**: `Ã(λ) = J₀(t) + 2 ∑_{k even>0, k ≤ q−1} (−1)^{k/2} J_k(t) T_k(λ)`. -/
def aTilde (t : ℝ) (q : ℕ) (l : ℝ) : ℝ :=
  JACOBIANGER.J 0 t + 2 * ∑ k ∈ (Finset.Ico 1 q).filter Even,
    (-1) ^ (k / 2) * JACOBIANGER.J k t * (Polynomial.Chebyshev.T ℝ k).eval l

/-- **Eq. (34), with the sign corrected** (QUBSIM-3):
`C̃(λ) = −2 ∑_{k odd>0, k ≤ q−1} (−1)^{(k−1)/2} J_k(t) T_k(λ)`. -/
def cTilde (t : ℝ) (q : ℕ) (l : ℝ) : ℝ :=
  -(2 * ∑ k ∈ (Finset.range q).filter Odd,
    (-1) ^ ((k - 1) / 2) * JACOBIANGER.J k t * (Polynomial.Chebyshev.T ℝ k).eval l)

/-! ## The simulation -/

/-- `e^{−iĤt}`, as in item `HAMSIM`. -/
def evolution {s : ℕ} (H : Op s) (t : ℝ) : Op s :=
  NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)

/-- One run of an operator `M` on `n + s` qubits simulates `e^{−iĤt}` with error `8ε` and failure
probability `16ε`: for every unit `ψ`, on the input `|0⟩|ψ⟩`, the outcome `0` of the `n` ancilla
qubits leaves `|0⟩ ⊗ B|ψ⟩` with `B = ⟨0|M|0⟩`; it has probability at least `1 − 16ε`; and
`‖(B − e^{−iĤt})ψ‖ ≤ 8ε`. -/
def Simulates {n s : ℕ} (M : Op (n + s)) (H : Op s) (t ε : ℝ) : Prop :=
  ∀ ψ : State s, ‖ψ‖ = 1 →
    measProj (Fin.castAddEmb s) (0 : Qubits n) (act M (tensor (ket 0) ψ)) =
      tensor (ket 0) (act (block M) ψ) ∧
    1 - 16 * ε ≤ prob (measProj (Fin.castAddEmb s)) (act M (tensor (ket 0) ψ)) (0 : Qubits n) ∧
    ‖act (block M - evolution H t) ψ‖ ≤ 8 * ε

/-- The program's exact calls: `2Q + 1` each to `Ĝ` and `Ĝ†`, `2Q` each to controlled-`Û` and
controlled-`Û†`, and none of any other kind. -/
def simCalls (Q : ℕ) : Box → Call → ℕ
  | .G, .fwd => 2 * Q + 1
  | .G, .inv => 2 * Q + 1
  | .U, .ctrl => 2 * Q
  | .U, .ctrlInv => 2 * Q
  | _, _ => 0

/-! ## The claims -/

/-- **Eq. (1), `Q` is well defined**: for `ε > 0`, `degreeQ t ε` is the least `q ≥ 1` with
`ε ≥ 4|t|^q/(q! 2^q)`. -/
def QSpec : Prop :=
  ∀ t ε : ℝ, 0 < ε →
    1 ≤ degreeQ t ε ∧ tailBound t (degreeQ t ε) ≤ ε ∧
      ∀ q : ℕ, 1 ≤ q → tailBound t q ≤ ε → degreeQ t ε ≤ q

/-- **Eqs. (1), (33), the `O`s**, with explicit constants: `Q ≤ C(|t| + log(1/ε) + 1)` for
`0 < ε < 1`, one `C` chosen first, and `4|t|^q/(2^q q!) ≤ 4(e|t|/(2q))^q`. -/
def QBound : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ t ε : ℝ, 0 < ε → ε < 1 →
    (degreeQ t ε : ℝ) ≤ C * (|t| + Real.log (1 / ε) + 1)) ∧
  ∀ (t : ℝ) (q : ℕ), 1 ≤ q → tailBound t q ≤ 4 * (Real.exp 1 * |t| / (2 * q)) ^ q

/-- **Eqs. (32)–(34), with the sign corrected**: the truncation at `k ≤ q − 1` is within
`4|t|^q/(2^q q!)` of `e^{−iλt}` on `[−1, 1]`, when `|t| ≤ q + 1`. -/
def Truncation : Prop :=
  ∀ (t : ℝ) (q : ℕ), 1 ≤ q → |t| ≤ q + 1 → ∀ l ∈ Set.Icc (-1 : ℝ) 1,
    ‖((aTilde t q l : ℝ) : ℂ) + Complex.I * ((cTilde t q l : ℝ) : ℂ) -
      Complex.exp (-(Complex.I * ((l * t : ℝ) : ℂ)))‖ ≤ tailBound t q

/-- **LC16 Theorem 1**, without its gate count (QUB-3) and without optimality (JA-6), with the
constants of QUBSIM-2. For all `a, s, t` and `ε > 0` there is a program on `1 + (1 + a) + s` qubits,
fixed before the oracles, with exactly the calls `simCalls Q` for `Q = degreeQ t ε`, such that for
every Hermitian `Ĥ` encoded in standard form by `Ĝ, Û`, one run simulates `e^{−iĤt}`. -/
def Theorem1 : Prop :=
  ∀ (a s : ℕ) (t ε : ℝ), 0 < ε →
    ∃ P : Program Box (size a s) access (1 + (1 + a) + s),
      (∀ i c, P.calls i c = simCalls (degreeQ t ε) i c) ∧ P.queries = 8 * degreeQ t ε + 2 ∧
      ∀ (H : Op s) (G : Op a) (U : Op (a + s)), IsStandardForm H G U → H.IsHermitian →
        Simulates (P.eval (boxes G U)) H t ε

/-- **LC16 Corollary 16**: Theorem 1 for `Ĥ = ∑_j α_j Û_j` with the oracles of Eq. (9), as item
`LCUEXACT` states them on an index register of `b` qubits, `m ≤ 2^b`. The program is chosen from
`b, s, ‖α‖₁, t, ε`; its count is that of Theorem 1 at the time `‖α‖₁ t`, so `QBound` gives
`O(‖α‖₁ t + log(1/ε) + 1)` queries. -/
def Corollary16 : Prop :=
  ∀ (b s : ℕ) (w t ε : ℝ), 0 < ε →
    ∃ P : Program Box (size b s) access (1 + (1 + b) + s),
      (∀ i c, P.calls i c = simCalls (degreeQ (w * t) ε) i c) ∧
      P.queries = 8 * degreeQ (w * t) ε + 2 ∧
      ∀ (m : ℕ) (α : Fin m → ℝ) (V : Fin m → Op s) (A : Op b),
        m ≤ 2 ^ b → (∀ i, 0 ≤ α i) → α ≠ 0 → (∀ i, V i ∈ unitaryGroup (Qubits s) ℂ) →
        A ∈ unitaryGroup (Qubits b) ℂ → act A (ket 0) = prepState b α → normOne α = w →
        (lcu α V).IsHermitian →
        Simulates (P.eval (boxes A (select b V))) (lcu α V) t ε

/-- The statement of item `QUBSIM`. -/
def Statement : Prop :=
  QSpec ∧ QBound ∧ Truncation ∧ Theorem1 ∧ Corollary16

end

end QCertBench.QUBSIM
