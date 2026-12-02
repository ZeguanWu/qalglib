import QCertBench.DYSONSIM.Statement
import QCertBench.INTPIC.Statement

/-!
# INTPICSIM: simulation in the interaction picture, Low–Wiebe Lemma 6 (statement)

Item `INTPICSIM` (`items/INTPICSIM/ITEM.md`), library block `intpicsim`, a target of family DYSON,
which uses `dysonsim`, `intpic` and `hybrid`. This file defines and states; it proves nothing.
`QCertBench.INTPICSIM.Main` proves `statement : Statement`.

## Source

G. H. Low, N. Wiebe, *Hamiltonian simulation in the interaction picture*, arXiv:1805.00675v2
(library source `LW18`, registry key `arxiv:1805.00675`). Formulas checked on the rendered PDF
pages 5, 6 and 7.

* **Lemma 6** (p. 7). "Let `A ∈ ℂ^{2^{n_s}×2^{n_s}}`, `B ∈ ℂ^{2^{n_s}×2^{n_s}}`, let `α_A` and `α_B` be
  known constants such that `‖A‖ ≤ α_A` and `‖B‖ ≤ α_B`. Assume the existence of a unitary oracle that
  implements the Hamiltonian within the interaction picture, denoted `HAM-T ∈ ℂ^{2^{n_s+n_a}×2^{n_s+n_a}}`
  which implicitly depends on the time-step size `τ ∈ O(α_B⁻¹)` and number of time-steps
  `M ∈ O((t/ε)(α_A + α_B))`, such that
  `(⟨0|_a ⊗ 𝟙_s) HAM-T (|0⟩_a ⊗ 𝟙_s) = ∑_{m=0}^{M−1} |m⟩⟨m| ⊗ e^{iAτm/M} B e^{−iAτm/M}/α_B`, (20)
  For all `t ≥ 2α_Bτ`, the time-evolution operator `e^{−i(A+B)t}` may be approximated to error `ε` with
  the following cost. 1. Simulations of `e^{−iAτ}`: `O(α_B t)`, 2. Queries to HAM-T:
  `O(α_B t log(α_B t/ε)/log log(α_B t/ε))`, 3. Qubits: `n_s + O(n_a + log((t/ε)(α_A + α_B)))`,
  4. Primitive gates: `O(α_B t (n_a + log((t/ε)(α_A + α_B))) log(α_B t/ε)/log log(α_B t/ε))`."
* **Its proof** (p. 7). "According to Corollary 4, the maximum time duration of simulation `τ` in each
  segment of Eq. (19) is limited to `τ ∈ O(α_B⁻¹)`. Thus there are `L ∈ O(α_B t)` segments. Each segment
  also requires one application of `e^{−iAτ}`, thus the query complexity to `e^{−iAτ}` is `L`. … Each
  segment also requires one application of `𝒯[e^{−i∫₀^τ H_I(s)ds}]`, which we approximate with TDS from
  Theorem 3. By a triangle inequality, it suffices to simulate each segment with error `δ = O(ε/L)` in
  order to obtain a total error `ε`." Then (21): "`M ∈ O((α_B tτ²/ε)(⟨‖Ḣ‖⟩ + max_s ‖H(s)‖²)) ⊆
  O((t/ε)(‖A‖‖B‖/α_B + α_B)) ⊆ O((t/ε)(α_A + α_B))`", from "`max_s ‖H_I(s)‖ ≤ ‖B‖`,
  `⟨‖Ḣ‖⟩ = ‖[A, B]‖ ≤ 2‖A‖‖B‖`, and `τ ∈ O(α_B⁻¹)`".
* **Eq. (19)** (p. 7): `(e^{−i(A+B)τ})^L = (e^{−iAτ}𝒯[e^{−i∫₀^τ H_I(s)ds}])^L` with `τ = t/L`. It is
  item INTPIC's `Eq19`.
* **Corollary 4's proof** (pp. 5–6), which Lemma 6's proof follows: `τ = t/⌈2αt⌉`; each segment is a
  circuit `V_j` with `W_j = (⟨0| ⊗ 𝟙_s)V_j(|0⟩ ⊗ 𝟙_s)` within `δ` of its evolution (11); for bounded
  operators and a sub-multiplicative norm, `‖∏A_j − ∏B_j‖ ≤ ∑_k (∏_{j<k}‖A_j‖)‖A_k − B_k‖(∏_{j>k}‖B_j‖)`
  (12), so `‖∏W_j − 𝒯[⋯]‖ ≤ Lδ` (13); "`W_j` is obtained by applying `V_j` on the `|0⟩` state in the
  ancilla register followed by a projection back onto `⟨0|`", each with failure probability at most
  `2δ` (14), and "`W = W_L ⋯ W_1`".

## Model (each point is a reading choice in `ITEM.md`)

* **Registers and `HAM-T`** are item DYSONSIM's: `n_a = a` ancillas of `HAM-T`, a time register of
  `d = ⌈log₂ M⌉` wires, `n_s = s` system wires, and `DYSONSIM.IsHamT` for the function
  `H_I(s) = e^{iAs}Be^{−iAs}` (INTPIC's `interactionH`) on `[0, τ]` with `α = α_B`. Its block identity on
  the label `m` is `e^{iAτm/M}Be^{−iAτm/M}/α_B`, which is (20). The printed size `2^{n_s+n_a}` leaves out
  the time register that (20)'s `|m⟩⟨m|` needs.
* **`e^{−iAτ}`** is a second black box on the `s` system qubits, called forward only, whose unitary is
  exactly `e^{−iAτ}` (INTPIC's `schr A τ`). Its uses are counted, as the lemma's item 1 counts them.
* **Segments.** `t = Lτ` with `L ≥ 1` segments and `α_B τ ≤ 1/2`, Theorem 3's range for each segment.
  `Lemma6` holds for every such `L`. The cost claims use Corollary 4's `L = ⌈2α_B t⌉` (`segments`).
* **A round** runs one program `Q` on the `ancillas a M K + s` qubits of item DYSONSIM's segment
  program, starting with the ancillas in `|0⟩`: in the proof, DYSONSIM's program at error `ε/L`, then
  `e^{−iAτ}` on the system wires. Then all ancillas are measured; outcome `0` continues, with the ancillas back in `|0⟩`.
  `L` rounds make one run, which succeeds if every outcome is `0`. This is Corollary 4's "applying `V_j`
  … followed by a projection back onto `⟨0|`", with the ancillas reused, as the printed qubit count needs.
  `roundsProb` is the probability that all outcomes are `0` (the product of the conditional
  probabilities, CIRCUIT's Born rule `prob`), and `roundsOut` the state left (CIRCUIT's `post`).
* **Success** (`SimulatesInRounds`): `W = (block Q)^L = W_L ⋯ W_1` with `‖W − e^{−i(A+B)t}‖ ≤ ε`; after a
  successful run the state is `|0⟩ ⊗ Wψ/‖Wψ‖`, and the run succeeds with probability at least `1 − 2ε`,
  for every unit `ψ`. This is item DYSONSIM's `Simulates`, run `L` times.
* **`A`, `B` Hermitian.** Lemma 6 says only `A, B ∈ ℂ^{2^{n_s}×2^{n_s}}`; item DYSONSIM needs the segment
  Hamiltonian `H_I` Hermitian (its DSIM-4), and INTPIC states (18)–(19) for Hermitian `A`, `B`.
* **`K` and `ε`.** Each segment calls DYSONSIM's Theorem 3 at error `ε/L` (the proof's `δ = O(ε/L)`), so
  `K = DYSONSIM.order (ε/L)`, and the per-segment step error is `DYSONSIM.stepError (ε/L)`.
* **`M`** is public data. Its hypothesis is DYSONTRUNC's Lemma 5 bound for `H_I` with the two facts (21)
  uses, `⟨‖Ḣ_I‖⟩ ≤ 2α_Aα_B` and `max‖H_I‖ ≤ α_B`, so it is computed from the public `α_A, α_B, τ, ε, L`
  (`mLower`). `MBoundScale` is (21): `mLower ∈ O((t/ε)(α_A + α_B))`.
* **Order of choice.** Each `C` first. Then `a, s, M, L, α_A, α_B, t, ε`, all public. Then the program.
  Then `A`, `B` and the two oracles.
* **Costs.** One round makes exactly `2K` controlled `HAM-T` calls, `K` controlled `HAM-T†` calls and one
  call of `e^{−iAτ}` (`roundCalls`), so `L` rounds make `L` uses of `e^{−iAτ}` and `3KL` `HAM-T` queries.
  The `O(·)` have explicit constants, on `2α_B t ≥ 1` (at least one full segment; the printed
  `t ≥ 2α_Bτ` is not dimensionally consistent) and `α_B t/ε > e` (where `log log(α_B t/ε) > 0`). Qubits are
  read from the program's type, `DYSONSIM.ancillas a M K + s`.
* **Excluded (rule 5; item DYSONSIM's DSIM-1).** The primitive-gate count, item 4: it adds up Theorem 3's
  gate count, which item DYSONSIM excludes because its tally asserts costs without proof.

Auto-approved 2026-11-10 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.INTPICSIM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.Query
open QCertBench.INTPIC (interactionH schr)
open QCertBench.DYSONSIM (IsHamT stepError order ancillas)
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## The oracles -/

/-- The two black boxes of a round: `HAM-T` and `e^{−iAτ}`. -/
inductive Box
  /-- `HAM-T`. -/
  | hamT
  /-- `e^{−iAτ}`. -/
  | expA
  deriving DecidableEq

/-- `HAM-T` acts on `a + (d + s)` qubits, as in item DYSONSIM; `e^{−iAτ}` on the `s` system qubits. -/
def size (a d s : ℕ) : Box → ℕ
  | .hamT => a + (d + s)
  | .expA => s

/-- `HAM-T` with item DYSONSIM's access (inverse and controlled calls); `e^{−iAτ}` forward only. -/
def access : Box → Access
  | .hamT => ⟨true, true⟩
  | .expA => ⟨false, false⟩

/-- The boxes' unitaries: `OH` for `HAM-T`, `OA` for `e^{−iAτ}`. -/
def boxes {a d s : ℕ} (OH : Op (a + (d + s))) (OA : Op s) : ∀ i, Op (size a d s i)
  | .hamT => OH
  | .expA => OA

/-! ## The parameters -/

/-- The truncation order of each segment: item DYSONSIM's `K` at the segment error `ε/L`. -/
def segOrder (ε : ℝ) (L : ℕ) : ℕ :=
  order (ε / L)

/-- The calls of one round: `2K` of controlled `HAM-T`, `K` of controlled `HAM-T†`, one of `e^{−iAτ}`. -/
def roundCalls (K : ℕ) : Box → Call → ℕ
  | .hamT, .ctrl => 2 * K
  | .hamT, .ctrlInv => K
  | .expA, .fwd => 1
  | _, _ => 0

/-- The lower bound on `M`: DYSONTRUNC's `max{(16τ²/δ)(⟨‖Ḣ‖⟩ + max‖H‖²), K²}` for `H = H_I` on `[0, τ]`, at
item DYSONSIM's step error `δ = stepError (ε/L)` and `K = segOrder ε L`, with (21)'s
`⟨‖Ḣ_I‖⟩ ≤ 2α_Aα_B` and `max‖H_I‖ ≤ α_B`. -/
def mLower (αA αB τ ε : ℝ) (L : ℕ) : ℝ :=
  max (16 * τ ^ 2 / stepError (ε / L) * (2 * αA * αB + αB ^ 2)) ((segOrder ε L : ℝ) ^ 2)

/-- Corollary 4's number of segments `L = ⌈2αt⌉`, with `α = α_B`, and at least one. -/
def segments (αB t : ℝ) : ℕ :=
  max 1 ⌈2 * αB * t⌉₊

/-- The smallest `M` above `mLower` for Corollary 4's `L`. -/
def minM (αA αB t ε : ℝ) : ℕ :=
  ⌈mLower αA αB (t / segments αB t) ε (segments αB t)⌉₊

/-! ## Rounds -/

section Rounds

variable {n s : ℕ}

/-- One round on `n` ancilla and `s` system qubits: apply `Q`, then measure the `n` ancillas; the
probability of outcome `0` (CIRCUIT's Born rule). -/
def roundProb (Q : Op (n + s)) (φ : State (n + s)) : ℝ :=
  prob (measProj (Fin.castAddEmb s)) (act Q φ) (0 : Qubits n)

/-- The state one round leaves after outcome `0` (CIRCUIT's `post`), the ancillas in `|0⟩` again. -/
def roundPost (Q : Op (n + s)) (φ : State (n + s)) : State (n + s) :=
  post (measProj (Fin.castAddEmb s)) (act Q φ) (0 : Qubits n)

/-- The probability that `L` rounds all give outcome `0`: the product of the conditional
probabilities. -/
def roundsProb (Q : Op (n + s)) : ℕ → State (n + s) → ℝ
  | 0, _ => 1
  | L + 1, φ => roundProb Q φ * roundsProb Q L (roundPost Q φ)

/-- The state left after `L` rounds that all give outcome `0`. -/
def roundsOut (Q : Op (n + s)) : ℕ → State (n + s) → State (n + s)
  | 0, φ => φ
  | L + 1, φ => roundsOut Q L (roundPost Q φ)

/-- `L` rounds of the unitary `Q` implement `W = ((⟨0| ⊗ 𝟙)Q(|0⟩ ⊗ 𝟙))^L` with `‖W − V‖ ≤ ε`: on input
`|0⟩|ψ⟩`, `‖ψ‖ = 1`, a run whose outcomes are all `0` leaves `|0⟩ ⊗ Wψ/‖Wψ‖`, and all outcomes are `0`
with probability at least `1 − 2ε`. -/
def SimulatesInRounds (Q : Op (n + s)) (L : ℕ) (V : Op s) (ε : ℝ) : Prop :=
  Q ∈ unitaryGroup (Qubits (n + s)) ℂ ∧ ‖block Q ^ L - V‖ ≤ ε ∧
    ∀ ψ : State s, ‖ψ‖ = 1 →
      roundsOut Q L (tensor (ket 0) ψ) =
          ((‖act (block Q ^ L) ψ‖ : ℂ))⁻¹ • tensor (ket 0) (act (block Q ^ L) ψ) ∧
        1 - 2 * ε ≤ roundsProb Q L (tensor (ket 0) ψ)

end Rounds

/-! ## The claims -/

/-- **LW18 Lemma 6**, without its gate count (DSIM-1), with `L` segments of length `τ = t/L`,
`α_B τ ≤ 1/2`. For all `a, s, M > 0, L ≥ 1, α_A, α_B > 0, t ≥ 0` and `ε > 0` there is a round program
on `ancillas a M K + s` qubits, `K = segOrder ε L`, fixed before `A`, `B` and the oracles, with exactly
the calls `roundCalls K`, such that for all Hermitian `A`, `B` with `‖A‖ ≤ α_A`, `‖B‖ ≤ α_B`, every `M`
above `mLower`, every `HAM-T` for `H_I` on `[0, τ]` (20) and the box `e^{−iAτ}`, `L` rounds simulate
`e^{−i(A+B)t}` with error `ε` and failure probability at most `2ε`. -/
def Lemma6 : Prop :=
  ∀ (a s M L : ℕ) (αA αB t ε : ℝ), 0 < M → 0 < L → 0 < αB → 0 ≤ t → αB * (t / L) ≤ 1 / 2 →
    0 < ε →
    ∃ Q : Program Box (size a (Nat.clog 2 M) s) access (ancillas a M (segOrder ε L) + s),
      (∀ i c, Q.calls i c = roundCalls (segOrder ε L) i c) ∧ Q.queries = 3 * segOrder ε L + 1 ∧
      ∀ (A B : Op s) (OH : Op (a + (Nat.clog 2 M + s))) (OA : Op s),
        A.IsHermitian → B.IsHermitian → ‖A‖ ≤ αA → ‖B‖ ≤ αB → mLower αA αB (t / L) ε L ≤ M →
        IsHamT M αB (t / L) (interactionH A B) OH → OA = schr A (t / L) →
        SimulatesInRounds (Q.eval (boxes OH OA)) L (schr (A + B) t) ε

/-- **Lemma 6, item 1, and Corollary 4's segments**: `L = ⌈2α_B t⌉` segments satisfy Theorem 3's
`α_B τ ≤ 1/2`, and `L ≤ 4α_B t` when `2α_B t ≥ 1`. `L` rounds call `e^{−iAτ}` `L` times. -/
def SegmentBound : Prop :=
  ∀ αB t : ℝ, 0 < αB → 0 ≤ t →
    0 < segments αB t ∧ αB * (t / segments αB t) ≤ 1 / 2 ∧
      (1 ≤ 2 * αB * t → (segments αB t : ℝ) ≤ 4 * αB * t)

/-- **Lemma 6, item 2, the `O(·)`**: with `L = ⌈2α_B t⌉`, the `3KL` queries to `HAM-T` of a run are at most
`C α_B t log(α_B t/ε)/log log(α_B t/ε)`, for `2α_B t ≥ 1` and `α_B t/ε > e`, one `C` chosen first. -/
def QueryBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ αB t ε : ℝ, 0 < αB → 0 < ε → 1 ≤ 2 * αB * t → Real.exp 1 < αB * t / ε →
    ((segments αB t * (3 * segOrder ε (segments αB t)) : ℕ) : ℝ) ≤
      C * (αB * t) * (Real.log (αB * t / ε) / Real.log (Real.log (αB * t / ε)))

/-- **LW18 (21)**: with `L = ⌈2α_B t⌉`, the lower bound on `M` is at most `C(t/ε)(α_A + α_B)`, for
`2α_B t ≥ 1` and `α_B t/ε > e`, one `C` chosen first. -/
def MBoundScale : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ αA αB t ε : ℝ, 0 ≤ αA → 0 < αB → 0 < ε → 1 ≤ 2 * αB * t →
    Real.exp 1 < αB * t / ε →
    mLower αA αB (t / segments αB t) ε (segments αB t) ≤ C * (t / ε * (αA + αB))

/-- **Lemma 6, item 3, the `O(·)`**: with `L = ⌈2α_B t⌉` and the smallest admissible `M`, the ancillas of
the round program number at most `C(n_a + log₂((t/ε)(α_A + α_B)) + 1)`, for `2α_B t ≥ 1` and
`α_B t/ε > e`, one `C` chosen first. -/
def QubitBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ) (αA αB t ε : ℝ), 0 ≤ αA → 0 < αB → 0 < ε → 1 ≤ 2 * αB * t →
    Real.exp 1 < αB * t / ε →
    (ancillas a (minM αA αB t ε) (segOrder ε (segments αB t)) : ℝ) ≤
      C * ((a : ℝ) + Real.logb 2 (t / ε * (αA + αB)) + 1)

/-- The statement of item `INTPICSIM`. -/
def Statement : Prop :=
  Lemma6 ∧ SegmentBound ∧ QueryBound ∧ MBoundScale ∧ QubitBound

end

end QCertBench.INTPICSIM
