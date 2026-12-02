import QCertBench.AA.Query
import QCertBench.LCUEXACT.Model
import QCertBench.DENSITY.Model
import QCertBench.TRACEDIST.Model
import QCertBench.DYSONTRUNC.Statement

/-!
# TAYLORSIM: Hamiltonian simulation by a truncated Taylor series, BCCKS15 (statement)

Item `TAYLORSIM` (`items/TAYLORSIM/ITEM.md`), library block `taylorsim`, the target of family TAYLOR,
which uses `lcuexact`, `roaa`, `matexp` and `hybrid`. This file defines and states; it proves nothing.
`QCertBench.TAYLORSIM.Main` proves `statement : Statement`.

## Source

D. W. Berry, A. M. Childs, R. Cleve, R. Kothari, R. D. Somma, *Simulating Hamiltonian dynamics with a
truncated Taylor series*, PRL 114, 090502 (2015), arXiv:1412.4687v1, the only arXiv version (library
source `BCCKS15`, registry key `arxiv:1412.4687`). A four-page letter with no numbered theorem. Formulas
checked on rendered PDF pages 1–4.

* (1) `H = ∑_{ℓ=1}^L α_ℓ H_ℓ`, "where each `H_ℓ` is unitary and a mechanism is available for
  implementing that unitary"; (5) "without loss of generality, we can set each `α_ℓ > 0`".
* (2)–(3) `U := exp(−iHt)`; `r` segments of length `t/r`;
  `U_r := exp(−iHt/r) ≈ ∑_{k=0}^K (1/k!)(−iHt/r)^k`.
* (5)–(6), (17), (20) `β_{(k,ℓ₁,…,ℓ_k)} := [(t/r)^k/k!] α_{ℓ₁}⋯α_{ℓ_k}`,
  `V_{(k,ℓ₁,…,ℓ_k)} := (−i)^k H_{ℓ₁}⋯H_{ℓ_k}`, `Ũ = ∑_{j∈J̃} β_j V_j`, `β_j > 0`.
* (7)–(9), (21) `select(V)|j⟩|ψ⟩ = |j⟩V_j|ψ⟩`, `B|0⟩ = s^{−1/2} ∑_j √β_j |j⟩`,
  `W := (B† ⊗ 𝟙)(select(V))(B ⊗ 𝟙)`; `A := −WRW†RW`, `R := 𝟙 − 2P` (item `ROAA`).
* p. 3: "Taking `r` such that `T/r = ln(2)`, we obtain `∑_{j∈J} β_j = 2`. If `T` is not a multiple of
  `ln(2)`, then we can take `r = ⌈T/ln(2)⌉`, in which case the final segment has `s < 2`. We can
  compensate for this using an ancilla qubit as in [18]."
* (18)–(19) `K = O(log(T/ε)/log log(T/ε))` so that `∑_{k=K+1}^∞ ln(2)^k/k! ≤ ε/r`; "Our choice of `K`
  implies `|s − 2| ≤ ε/r`." (4): `K = O(log(r/ε)/log log(r/ε))`.
* p. 3: "At each step, the `m`-dimensional ancilla is initialized in `|0⟩`, then `A` is implemented, and
  the ancilla is discarded. The initial state is `|0⟩|ψ⟩`. To show that the overall error is `≤ ε`, it
  suffices to show that the final state, after tracing out the ancillas, is `ε`-close to `U|ψ⟩` …
  Using subadditivity and appropriately selecting constants, the final error is `≤ ε`."
* p. 3: "the cost of `A` is the cost of two instances of `select(V)`, one of `select(V)†`, and three
  each of `B` and of `B†`"; p. 4: `select(V)` "may be implemented using `K` controlled-select(`H`)
  operations that map … `|b⟩|ℓ⟩|ψ⟩` to `|b⟩|ℓ⟩(−iH_ℓ)^b|ψ⟩`".
* (22) the unary register (`K` qubits) and `K` registers of `log(L)` qubits:
  `O(log(L) log(T/ε)/log log(T/ε))` ancilla qubits.
* The block: `O(T log(T/ε)/log log(T/ε))` uses of the `H_ℓ`.

## Model (each point is a reading choice in `ITEM.md`)

* **Registers.** CIRCUIT's, ancillas first and the `n` system wires last, as in BLOCKENC. Labels `ℓ` run
  over `Fin L` (the source's `1, …, L` shifted to `0, …, L−1`), on `⌈log₂ L⌉ = Nat.clog 2 L` wires.
* **The oracle.** One black box `select(H)` on `⌈log₂ L⌉ + n` qubits, in the Query model of item `AA`: a
  universally quantified unitary `O`, never implemented, with `O|ℓ⟩|ψ⟩ = |ℓ⟩H_ℓ|ψ⟩` on every label
  `ℓ < L` (`IsSelectH`); unused labels are free, a weaker promise than any padded form. For `L = 2^d` it is
  exactly LCUEXACT's `select` (`OracleForm`). A **use of the `H_ℓ`** is one call of this box.
* **Access.** Controlled calls are the source's controlled-select(`H`); the factor `(−i)^b` is an
  elementary phase gate. Inverse calls are the source's own use (`select(V)†` in the cost of `A`), at unit
  cost. `access` grants both. The theorem pins what is used: per segment `2K` controlled calls of
  `select(H)` and `K` controlled calls of `select(H)†`, nothing else (`segCalls`).
* **`H` is Hermitian.** The source says "Hamiltonian"; with unitary `H_ℓ` alone `H` need not be Hermitian,
  and then `exp(−iHt)` is not unitary. It is a hypothesis.
* **The algorithm and its semantics.** The source's algorithm is a sequence of segments; before each the
  ancilla register is initialized in `|0⟩`, after it the ancilla register is discarded. So an algorithm
  is a list of programs on `m + n` qubits (`m` ancillas), and its output on a system state `ρ` applies the
  channel `ρ ↦ Tr_anc(A(|0⟩⟨0| ⊗ ρ)A†)` of each program's unitary `A` in list order (`segChannel`,
  `output`). Its cost is computed from the same list: the calls of every program.
* **Success.** For every unit `ψ`, the final state after tracing out the ancillas is within `ε` of
  `U|ψ⟩⟨ψ|U†` in trace distance `½‖·‖₁` (TRACEDIST's `traceDist`), the norm item `ROAA` reads in (16).
  The algorithm is deterministic; there is no failure event.
* **Segments.** `r = ⌈T/ln 2⌉` (`numSeg`), `T = (∑_ℓ α_ℓ)t` with `t ≥ 0`. The theorem fixes the number of
  segment programs, not their lengths; the proof follows the source (full segments with `T/r = ln 2`, a
  final shorter one compensated by one rotation qubit, issue TAYLOR-2).
* **`K` and the error budget.** Each segment's error is at most `28δ` (item `ROAA`, Eq. (16) for the
  discarded ancilla), so `δ = ε/(28r)` (`stepError`). `K = order T ε` is DYSONTRUNC's `correctedK`, whose
  proof bounds exactly the tail of (19) for `x ≤ ln 2`, at `min(2δ, 2^{1−e})`.
* **Qubits.** `ancillas L K = 1 + (K + K⌈log₂ L⌉)`: one rotation qubit, the `K` unary qubits and the `K`
  label registers of (22). The program's type has `ancillas L K + n` wires.
* **`O(·)` with explicit constants**, chosen first, on the range where the printed formulas are
  meaningful: `T ≥ ln 2` (at least one full segment) and `T > eε` (so `log log(T/ε) > 0`). (22) is read
  with `log₂ L + 1`: at `L = 1` the printed `log(L) = 0`, while `K` unary qubits are needed.
* **Order of choice.** The constants first; then `n, L, α, t, ε`, all public; then the algorithm; then the
  `H_ℓ`, the oracle `O` and the state `ψ`.
* **Excluded (rule 5, or outside the block).** The gate counts (23)–(25), which rest on the cited [22],
  [23] and on the sparse-oracle scenario; the time-dependent part (26)–(28). (10)'s coefficient is item
  `ROAA`'s issue ROAA-2.

Auto-approved 2026-11-09 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.TAYLORSIM

open Matrix QCertBench.CIRCUIT QCertBench.Query QCertBench.DENSITY QCertBench.TRACEDIST
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

/-! ## The oracle -/

/-- The single black box of the algorithm, `select(H)`. -/
inductive Box
  /-- `select(H) = ∑_ℓ |ℓ⟩⟨ℓ| ⊗ H_ℓ`. -/
  | selH
  deriving DecidableEq

/-- `select(H)` acts on `d + n` qubits: the label register (`d` wires), then the system. -/
def size (d n : ℕ) : Box → ℕ := fun _ => d + n

/-- Controlled calls (the source's controlled-select(`H`)) and inverse calls (the source's
`select(V)†`). -/
def access : Box → Access := fun _ => ⟨true, true⟩

/-- The box's unitary is `O`. -/
def boxes {d n : ℕ} (O : Op (d + n)) : ∀ i, Op (size d n i) := fun _ => O

/-- **BCCKS15 (1), (7) for `select(H)`**: `O` is unitary and `O|ℓ⟩|ψ⟩ = |ℓ⟩H_ℓ|ψ⟩` for every label
`ℓ < L` of the `d`-qubit label register and every `ψ`. Labels `ℓ ≥ L` are left free. -/
def IsSelectH {d n L : ℕ} (Hs : Fin L → Op n) (O : Op (d + n)) : Prop :=
  O ∈ unitaryGroup (Qubits (d + n)) ℂ ∧
    ∀ (x : Qubits d) (hx : toNat x < L) (ψ : State n),
      act O (tensor (ket x) ψ) = tensor (ket x) (act (Hs ⟨toNat x, hx⟩) ψ)

/-! ## The Hamiltonian and its evolution -/

/-- **BCCKS15 (1)**: `H = ∑_ℓ α_ℓ H_ℓ`. -/
def ham {n L : ℕ} (α : Fin L → ℝ) (Hs : Fin L → Op n) : Op n :=
  ∑ ℓ, (α ℓ : ℂ) • Hs ℓ

/-- `T = (α₁ + ⋯ + α_L)t`. -/
def bigT {L : ℕ} (α : Fin L → ℝ) (t : ℝ) : ℝ :=
  (∑ ℓ, α ℓ) * t

/-- **BCCKS15 (2)**: `exp(−iHt)`, Mathlib's exponential of the matrix `−itH`. -/
def evol {n : ℕ} (H : Op n) (t : ℝ) : Op n :=
  NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)

/-- **BCCKS15 (3)**: the truncated Taylor series `∑_{k=0}^K (1/k!)(−iHτ)^k` (with `τ = t/r`). -/
def taylor {n : ℕ} (H : Op n) (τ : ℝ) (K : ℕ) : Op n :=
  ∑ k ∈ Finset.range (K + 1), ((k ! : ℂ)⁻¹) • ((-(Complex.I * (τ : ℂ))) • H) ^ k

/-- **BCCKS15 (17)**: `β_{(k,ℓ₁,…,ℓ_k)} = [τ^k/k!] α_{ℓ₁}⋯α_{ℓ_k}` (with `τ = t/r`). -/
def beta {L : ℕ} (α : Fin L → ℝ) (τ : ℝ) (k : ℕ) (ℓ : Fin k → Fin L) : ℝ :=
  τ ^ k / k ! * ∏ i, α (ℓ i)

/-- **BCCKS15 (17)**: `V_{(k,ℓ₁,…,ℓ_k)} = (−i)^k H_{ℓ₁}⋯H_{ℓ_k}`. -/
def vOp {n L : ℕ} (Hs : Fin L → Op n) (k : ℕ) (ℓ : Fin k → Fin L) : Op n :=
  (-Complex.I) ^ k • (List.ofFn fun i => Hs (ℓ i)).prod

/-! ## The parameters -/

/-- The number of segments, `r = ⌈T/ln 2⌉`. -/
def numSeg (T : ℝ) : ℕ :=
  ⌈T / Real.log 2⌉₊

/-- The error budget of one segment, `δ = ε/(28r)` (`r ≥ 1` in the denominator, so that `T = 0` is
defined): `28δ` is item `ROAA`'s bound for one segment with the ancilla discarded. -/
def stepError (T ε : ℝ) : ℝ :=
  ε / (28 * max (numSeg T : ℝ) 1)

/-- The truncation order `K`: DYSONTRUNC's `correctedK` at `min(2δ, 2^{1−e})`, which gives
`∑_{k>K} x^k/k! ≤ δ` for `0 ≤ x ≤ ln 2`. -/
def order (T ε : ℝ) : ℕ :=
  DYSONTRUNC.correctedK (min (2 * stepError T ε) ((2 : ℝ) ^ (1 - Real.exp 1)))

/-- The ancilla qubits of one segment: one rotation qubit (the compensation of p. 3), the `K` qubits of
the unary register and `K` label registers of `⌈log₂ L⌉` qubits each (22). -/
def ancillas (L K : ℕ) : ℕ :=
  1 + (K + K * Nat.clog 2 L)

/-- The calls of one segment: `2K` controlled `select(H)` and `K` controlled `select(H)†`, none other. -/
def segCalls (K : ℕ) : Box → Call → ℕ
  | .selH, .ctrl => 2 * K
  | .selH, .ctrlInv => K
  | _, _ => 0

/-! ## The algorithm: segments with the ancillas re-initialized -/

/-- One segment: the `m` ancillas initialized in `|0⟩`, the unitary `A` applied, the ancillas discarded:
`ρ ↦ Tr_anc(A(|0⟩⟨0| ⊗ ρ)A†)`. -/
def segChannel {m n : ℕ} (A : Op (m + n)) (ρ : Op n) : Op n :=
  trA (A * kron (ketbra (ket (0 : Qubits m))) ρ * Aᴴ)

/-- The output of a list of segment programs on the system state `ρ`, the first program first, when the
box is `U`. -/
def output {d m n : ℕ} (U : ∀ i, Op (size d n i)) (S : List (Program Box (size d n) access (m + n)))
    (ρ : Op n) : Op n :=
  S.foldl (fun σ P => segChannel (P.eval U) σ) ρ

/-- The uses of the box by a list of segment programs. -/
def totalQueries {d m n : ℕ} (S : List (Program Box (size d n) access (m + n))) : ℕ :=
  (S.map Program.queries).sum

/-! ## The claims -/

/-- **BCCKS15 (7) for `select(H)`.** The oracle exists for every `L` (LCUEXACT's `select`, the identity on
unused labels), and for `L = 2^d` it is the only one. -/
def OracleForm : Prop :=
  ∀ (d n L : ℕ) (Hs : Fin L → Op n), (∀ ℓ, Hs ℓ ∈ unitaryGroup (Qubits n) ℂ) → L ≤ 2 ^ d →
    IsSelectH Hs (LCUEXACT.select d Hs) ∧
      (L = 2 ^ d → ∀ O : Op (d + n), IsSelectH Hs O ↔ O = LCUEXACT.select d Hs)

/-- **BCCKS15 (5), (6), (17), (20), (21) and "`∑_{j∈J} β_j = 2`".** For every `τ`: the truncated series is
`∑_{j∈J̃} β_j V_j`; `s = ∑_{j∈J̃} β_j = ∑_{k≤K} (∑α_ℓ τ)^k/k!`; `β_j > 0` when all `α_ℓ > 0` and `τ > 0`;
each `V_j` is unitary when every `H_ℓ` is; and when `(∑_ℓ α_ℓ)τ = ln 2`, the sum over all of `J` is `2`. -/
def Expansion : Prop :=
  ∀ (n L K : ℕ) (α : Fin L → ℝ) (Hs : Fin L → Op n) (τ : ℝ),
    taylor (ham α Hs) τ K =
        ∑ k ∈ Finset.range (K + 1), ∑ ℓ : Fin k → Fin L, (beta α τ k ℓ : ℂ) • vOp Hs k ℓ ∧
      ∑ k ∈ Finset.range (K + 1), ∑ ℓ : Fin k → Fin L, beta α τ k ℓ =
        ∑ k ∈ Finset.range (K + 1), ((∑ i, α i) * τ) ^ k / k ! ∧
      ((∀ i, 0 < α i) → 0 < τ → ∀ k (ℓ : Fin k → Fin L), 0 < beta α τ k ℓ) ∧
      ((∀ i, Hs i ∈ unitaryGroup (Qubits n) ℂ) →
        ∀ k (ℓ : Fin k → Fin L), vOp Hs k ℓ ∈ unitaryGroup (Qubits n) ℂ) ∧
      ((∑ i, α i) * τ = Real.log 2 → HasSum (fun k => ∑ ℓ : Fin k → Fin L, beta α τ k ℓ) 2)

/-- **BCCKS15 (19) and "`|s − 2| ≤ ε/r`"**, for `K = order T ε`, `r = numSeg T ≥ 1`, and the
normalization `s = ∑_{k≤K} ln(2)^k/k!` of a segment with `T/r = ln 2`. -/
def Eq19 : Prop :=
  ∀ T ε : ℝ, 0 < T → 0 < ε →
    ∑' k : ℕ, Real.log 2 ^ (k + (order T ε + 1)) / ((k + (order T ε + 1))! : ℝ) ≤ ε / numSeg T ∧
      |∑ k ∈ Finset.range (order T ε + 1), Real.log 2 ^ k / (k ! : ℝ) - 2| ≤ ε / numSeg T

/-- **The algorithm of BCCKS15**, with its cost. For all `n, L`, coefficients `α_ℓ > 0`, `t ≥ 0` and
`ε > 0` there is a list of `r = ⌈T/ln 2⌉` segment programs on `ancillas L K + n` qubits, fixed before the
oracle, each with exactly `2K` controlled `select(H)` and `K` controlled `select(H)†` calls, so `3Kr`
uses of the `H_ℓ`, such that for all unitary `H_ℓ` with `H = ∑ α_ℓ H_ℓ` Hermitian, every `select(H)`
oracle and every unit `ψ`, the final state after tracing out the ancillas is a density operator within
trace distance `ε` of `exp(−iHt)|ψ⟩⟨ψ|exp(iHt)`. -/
def Simulation : Prop :=
  ∀ (n L : ℕ) (α : Fin L → ℝ) (t ε : ℝ), (∀ i, 0 < α i) → 0 ≤ t → 0 < ε →
    ∃ S : List (Program Box (size (Nat.clog 2 L) n) access
        (ancillas L (order (bigT α t) ε) + n)),
      S.length = numSeg (bigT α t) ∧
      (∀ P ∈ S, ∀ i c, P.calls i c = segCalls (order (bigT α t) ε) i c) ∧
      totalQueries S = 3 * order (bigT α t) ε * numSeg (bigT α t) ∧
      ∀ (Hs : Fin L → Op n) (O : Op (Nat.clog 2 L + n)),
        (∀ i, Hs i ∈ unitaryGroup (Qubits n) ℂ) → (ham α Hs).IsHermitian → IsSelectH Hs O →
        ∀ ψ : State n, ‖ψ‖ = 1 →
          IsDensity (output (boxes O) S (ketbra ψ)) ∧
            traceDist (output (boxes O) S (ketbra ψ)) (ketbra (act (evol (ham α Hs) t) ψ)) ≤ ε

/-- **BCCKS15 (18), and (4)**, with one explicit constant chosen first: `K ≤ C log(T/ε)/log log(T/ε)` for
`T ≥ ln 2` and `T > eε`; and `K ≤ C log(r/ε)/log log(r/ε)` for `T > 0` and `r > eε`. -/
def OrderBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T ε : ℝ, 0 < ε →
    (Real.log 2 ≤ T → Real.exp 1 * ε < T →
      (order T ε : ℝ) ≤ C * (Real.log (T / ε) / Real.log (Real.log (T / ε)))) ∧
    (0 < T → Real.exp 1 * ε < numSeg T →
      (order T ε : ℝ) ≤ C * (Real.log (numSeg T / ε) / Real.log (Real.log (numSeg T / ε))))

/-- **The block's cost, `O(T log(T/ε)/log log(T/ε))` uses of the `H_ℓ`**, one constant chosen first:
`3Kr ≤ C T log(T/ε)/log log(T/ε)` for `T ≥ ln 2` and `T > eε`. -/
def QueryBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T ε : ℝ, Real.log 2 ≤ T → 0 < ε → Real.exp 1 * ε < T →
    ((3 * order T ε * numSeg T : ℕ) : ℝ) ≤ C * T * (Real.log (T / ε) / Real.log (Real.log (T / ε)))

/-- **BCCKS15 (22)**, read with `log₂ L + 1`, one constant chosen first: the ancilla qubits of a segment
are at most `C (log₂ L + 1) log(T/ε)/log log(T/ε)` for `L ≥ 1`, `T ≥ ln 2` and `T > eε`. -/
def QubitBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (T ε : ℝ), 0 < L → Real.log 2 ≤ T → 0 < ε → Real.exp 1 * ε < T →
    (ancillas L (order T ε) : ℝ) ≤
      C * (Real.logb 2 L + 1) * (Real.log (T / ε) / Real.log (Real.log (T / ε)))

/-- The statement of item `TAYLORSIM`. -/
def Statement : Prop :=
  OracleForm ∧ Expansion ∧ Eq19 ∧ Simulation ∧ OrderBound ∧ QueryBound ∧ QubitBound

end

end QCertBench.TAYLORSIM
