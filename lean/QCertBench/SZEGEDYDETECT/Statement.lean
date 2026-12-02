import QCertBench.SZEGEDYSPEC.Statement
import QCertBench.BACKTRACK.Statement

/-!
# SZEGEDYDETECT: detecting marked states with a quantized walk (Szegedy Theorem 2) (statement)

Item `SZEGEDYDETECT` (`items/SZEGEDYDETECT/ITEM.md`), library block `szegedydetect`, the second
target of the family `SZEGEDY`. This file defines and states; it proves nothing.
`QCertBench.SZEGEDYDETECT.Main` states `statement : Statement`, which step 3 proves.

## The block

"Let `P` be a symmetric Markov chain on `[n]` with eigenvalue gap `δ`, and let marked states `G` be
given by an oracle. For a random `K ∈ [1, 1000/√(δε)]`, the procedure FindMarked`(K)`, which runs
`K` steps of the walk of the absorbing chain `P'` and tests whether the state moved, outputs 0 with
certainty if `G = ∅` and outputs 1 with probability at least `1/1000` if `|G| ≥ εn`. So detection
costs `O(1/√(δε))` walk steps, the square root of the classical hitting time."

## Source (reading choice R1 in `ITEM.md`; formulas checked on rendered pages)

M. Szegedy, *Spectra of quantized walks and a √δε rule*, arXiv:quant-ph/0401053**v1** (`Sze04`):
§6 (p. 8, **Lemma 1** and its proof (7)–(9)); §7 (pp. 8–11: the absorbing chain `P'`, `u`, the
quantum **Algorithm FindMarked(K)**); §8 (pp. 11–16: **Theorem 2**, its proof (11)–(19), **Lemma 2**
and **Lemma 3** with their proofs). The classical half of the last sentence ("the square root of the
classical hitting time") is the comparison with Expression (10), which §7 asserts without proof; it
is not stated here (R11).

## Model (each point is a reading choice in `ITEM.md`)

* **The chain** (R2). A Markov chain is a row-stochastic real matrix `P` on a finite nonempty type `X`
  (Sze04's `[n]`, `n ≥ 1`), symmetric (`Pᵀ = P`). "Eigenvalue gap `δ`" is read as item MARKOV's
  `eigGap` with `P` ergodic and `0 < δ ≤ eigGap P` (`DetectHyps`): the proof of Lemma 2 uses only
  "the eigenvalue gap of `P` is at least `δ`", counted over a complete orthogonal eigenbasis
  `{a} ∪ {a_k}`: `|λ_k| ≤ 1 − δ` for every `a_k ⊥ a`. For a symmetric chain and `δ > 0` this is
  `P` ergodic with `δ ≤ eigGap P` (`Sanity.lean` proves both directions). `0 < ε ≤ 1`.
* **The marked set** `G` is any `Finset X`. The absorbing chain `P'` is `absorb P G`: the rows of
  `G` replaced by the identity rows (p. 9: "if `i ∈ G` then map `i` into itself with probability 1").
* **The walks** (R3). `μ` and `ν` are item SZEGEDYSPEC's `walkOp (walkA ·) (walkB ·)` of `P` and of
  `P'`: Szegedy's quantization of the bipartite walk `(P, P)` (§3, §6), `ref_A` acting first.
* **The vectors** (R4). `u = ∑_{i,j} √(P[i, j]/n) |i⟩|j⟩` (`startVec`, p. 10) and
  `u' = ∑_{i ∉ G, j} √(P[i, j]/n) |i⟩|j⟩` (`startVecOff`, p. 13); `amp_K = ‖u' + ν^K u'‖²` (p. 14).
  `P₁` is the `[n] ∖ G` block of `P` (`offBlock`, p. 10); its spectral radius is the largest modulus
  of a complex eigenvalue (`spectrum ℂ`).
* **The box** (R5). `ν` depends on the unknown `G`, so the program sees it only as a black box of
  item AA's query model: a unitary `U` on `q` qubits that acts as `ν` on the walk register
  `ℂ^{X × X}` encoded by any injection `enc` (BACKTRACK's `encode` and `IsReflBox`, whose
  definitions are generic in the operator), with any action on unused codes. FindMarked calls `ν`
  only controlled by the control register, so the access is controlled only, not inverse. §7's
  PerturbedWalk, which builds `ν` from `IsMarked` and `2C − I`, `2R − I`, is not the walk of `P'` on
  the marked rows (issue SZD-1), so it and §7's price `O(℘₀ + K(℘₁ + ℘₂))` are not stated.
* **The program** (R6). FindMarked(`K`) on `1 + q` qubits, control on wire `0`, walk register on
  wires `1, …, q`: `H` on the control, `K` controlled calls of the box, `H⁻¹ = H` on the control
  (`findMarked`). It starts on `|0⟩|u⟩`: "Put the pair of walk registers into the state `u`" is one
  preparation, the program's input (`℘₀` in Sze04's price).
* **The output** (R7). All `1 + q` wires are measured (`|b⟩|i⟩|j⟩`), and the output is `1` (`true`)
  when `b = 1` or `i ∈ G`, the latter one classical `IsMarked` call on the measured `i`. A code
  outside the range of `enc` (probability `0`) outputs `b`.
* **The random `K`** (R8). "A randomly picked `K ∈ [1, 1000/√(δε)]`" is `K` uniform on the integers
  `1, …, ⌊1000/√(δε)⌋` (`kMax`). "The probabilities are both over `K` and the output": the
  probability of an output is the average over `K` of its Born probability (`detectProb`).
* **The cost** (R9). Walk steps are the box calls of the same program, counted by the query model
  (`Program.queries`): `K` controlled calls, so every run makes at most `1000/√(δε)` walk steps. The
  constant `1000` of "`O(1/√(δε))`" is Sze04's own. Each run also makes one preparation of `u` and
  one `IsMarked` call (R7).
-/

namespace QCertBench.SZEGEDYDETECT

open scoped InnerProductSpace
open Matrix QCertBench.CIRCUIT QCertBench.Query
open QCertBench.SZEGEDYSPEC (walkA walkB walkOp halfDiscr)
open QCertBench.BACKTRACK (encode IsReflBox)

noncomputable section

universe u

section Chain

variable {X : Type u} [Fintype X] [DecidableEq X]

/-- The hypotheses of Sze04 Theorem 2 on the chain and the parameters (R2): `P` is a symmetric
Markov chain, ergodic with eigenvalue gap at least `δ > 0` (item MARKOV's `IsErgodic` and `eigGap`),
and `0 < ε ≤ 1`. Item MARKOV's `SymmetricHyps P δ ε G` is this together with the promise
"`G = ∅` or `|G| ≥ εn`" of Sze04 §7 (`Sanity.lean`). -/
structure DetectHyps (P : Matrix X X ℝ) (δ ε : ℝ) : Prop where
  stochastic : P ∈ rowStochastic ℝ X
  symmetric : Pᵀ = P
  ergodic : MARKOV.IsErgodic P
  δ_pos : 0 < δ
  δ_le : δ ≤ MARKOV.eigGap P
  ε_pos : 0 < ε
  ε_le : ε ≤ 1

/-- **The absorbing chain** `P'` (Sze04 §7, p. 9): "if `i ∉ G` use map `P` on `i`; if `i ∈ G` then
map `i` into itself with probability 1", that is `P' = [[P₁, P₂], [0, I]]` (p. 10). -/
def absorb (P : Matrix X X ℝ) (G : Finset X) : Matrix X X ℝ :=
  Matrix.of fun i j => if i ∈ G then (if i = j then 1 else 0) else P i j

/-- `μ`, "the quantum walk associated with `P`" (p. 10): item SZEGEDYSPEC's walk of `P`. -/
def mu (P : Matrix X X ℝ) : EuclideanSpace ℂ (X × X) →L[ℂ] EuclideanSpace ℂ (X × X) :=
  walkOp (walkA P) (walkB P)

/-- `ν`, "the quantum walk associated with `P'`" (p. 10): item SZEGEDYSPEC's walk of `P'`. -/
def nu (P : Matrix X X ℝ) (G : Finset X) :
    EuclideanSpace ℂ (X × X) →L[ℂ] EuclideanSpace ℂ (X × X) :=
  walkOp (walkA (absorb P G)) (walkB (absorb P G))

/-- `u = ∑_{1 ≤ i, j ≤ n} √(P[i, j]/n) |i⟩|j⟩` (p. 10). -/
def startVec (P : Matrix X X ℝ) : EuclideanSpace ℂ (X × X) :=
  ∑ i, ∑ j, (Real.sqrt (P i j / Fintype.card X) : ℂ) • EuclideanSpace.single (i, j) (1 : ℂ)

/-- `u' = ∑_{i ∈ [n] ∖ G, j ∈ [n]} √(P[i, j]/n) |i⟩|j⟩` (p. 13). -/
def startVecOff (P : Matrix X X ℝ) (G : Finset X) : EuclideanSpace ℂ (X × X) :=
  ∑ i ∈ Finset.univ.filter (· ∉ G), ∑ j,
    (Real.sqrt (P i j / Fintype.card X) : ℂ) • EuclideanSpace.single (i, j) (1 : ℂ)

/-- `amp_K = |u' + ν^K u'|²` (p. 14). -/
def amp (P : Matrix X X ℝ) (G : Finset X) (K : ℕ) : ℝ :=
  ‖startVecOff P G + (nu P G ^ K) (startVecOff P G)‖ ^ 2

/-- `P₁`, the `[n] ∖ G` block of `P` (p. 10). -/
def offBlock (P : Matrix X X ℝ) (G : Finset X) : Matrix {x // x ∉ G} {x // x ∉ G} ℝ :=
  P.submatrix Subtype.val Subtype.val

/-- The number of values of the random `K`: the integers in `[1, 1000/√(δε)]` are
`1, …, ⌊1000/√(δε)⌋` (R8). -/
def kMax (δ ε : ℝ) : ℕ :=
  ⌊1000 / Real.sqrt (δ * ε)⌋₊

end Chain

/-! ## The program -/

/-- The alphabet of FindMarked's programs: elementary gates and the one box (`ν`), on `q` qubits,
callable controlled only (R5). -/
abbrev WalkSym (q : ℕ) : ℕ → Type :=
  QSym Unit (fun _ => q) (fun _ => ⟨false, true⟩)

/-- Programs on the control qubit (wire `0`) and the `q`-qubit walk register (wires `1, …, q`). -/
abbrev DetectProgram (q : ℕ) : Type :=
  Program Unit (fun _ => q) (fun _ => ⟨false, true⟩) (1 + q)

/-- `H` on the control register (Sze04 p. 10: `H = (= H⁻¹) = (1/√2)[[1, 1], [1, −1]]`). -/
def hControl (q : ℕ) : Instr (WalkSym q) (1 + q) :=
  ⟨Sum.inl Gate.H, Fin.castAddEmb q⟩

/-- "If ( the Control register is `|1⟩` ) { apply `ν` on the pair of walk registers; }": one
controlled call of the box, control on wire `0`, the box on wires `1, …, q`. -/
def ctrlStep (q : ℕ) : Instr (WalkSym q) (1 + q) :=
  ⟨Sum.inr ⟨(), BoxSym.ctrl rfl⟩, Function.Embedding.refl _⟩

/-- **Algorithm FindMarked(`K`) (Quantum)** (Sze04 p. 10), after the walk registers are put into
`u`: apply `H` on the control register; do `K` times the controlled walk step; apply `H⁻¹` on the
control register. -/
def findMarked (q K : ℕ) : DetectProgram q :=
  [hControl q] ++ List.replicate K (ctrlStep q) ++ [hControl q]

/-- The control bit `b` of a measured label `|b⟩|i⟩|j⟩`. -/
def controlBit {q : ℕ} (a : Qubits (1 + q)) : Fin 2 :=
  a (Fin.castAdd q 0)

/-- The walk-register part of a measured label. -/
def walkLabel {q : ℕ} (a : Qubits (1 + q)) : Qubits q :=
  fun k => a (Fin.natAdd 1 k)

section Output

variable {X : Type u} [Fintype X] [DecidableEq X]

/-- "If ( `b = 1` or `i ∈ G` ) output 1, else output 0" (p. 10), with output `1` as `true` (R7). -/
def output {q : ℕ} (enc : X × X ↪ Qubits q) (G : Finset X) (a : Qubits (1 + q)) : Bool :=
  decide (controlBit a = 1 ∨ ∃ x : X × X, enc x = walkLabel a ∧ x.1 ∈ G)

/-- The box `U` is `ν` on the encoded walk register (R5). -/
def IsWalkBox (P : Matrix X X ℝ) (G : Finset X) {q : ℕ} (enc : X × X ↪ Qubits q) (U : Op q) :
    Prop :=
  IsReflBox (nu P G) enc U

/-- The probability that FindMarked(`K`), started on `|0⟩|u⟩` with the box `U`, outputs `o`: the
Born probabilities of the measured labels `a` with `output a = o` (R7). -/
def runProb {q : ℕ} (K : ℕ) (enc : X × X ↪ Qubits q) (G : Finset X) (U : Op q)
    (u : EuclideanSpace ℂ (X × X)) (o : Bool) : ℝ :=
  ∑ a : Qubits (1 + q), if output enc G a = o then
    prob (measProj (Function.Embedding.refl (Fin (1 + q))))
      ((findMarked q K).run (fun _ => U) (tensor (ket ![0]) (encode enc u))) a
  else 0

/-- The probability of the output `o` for `K` uniform on `1, …, kMax δ ε`: "both over `K` and the
output of FindMarked(`K`)" (R8). -/
def detectProb {q : ℕ} (δ ε : ℝ) (enc : X × X ↪ Qubits q) (G : Finset X) (U : Op q)
    (u : EuclideanSpace ℂ (X × X)) (o : Bool) : ℝ :=
  (∑ K ∈ Finset.Icc 1 (kMax δ ε), runProb K enc G U u o) / kMax δ ε

end Output

/-! ## The claims -/

/-- **Sze04 Lemma 1** with (7)–(9): for a symmetric Markov chain `P` on `[n]`, `u = ã = b̃` for
`a = b = (1/√n, …, 1/√n)`, `u` is a unit vector, and `μu = u`. -/
def Lemma1 : Prop :=
  ∀ (X : Type u) [Fintype X] [DecidableEq X] [Nonempty X] (P : Matrix X X ℝ),
    P ∈ rowStochastic ℝ X → Pᵀ = P →
      startVec P = ∑ i, (((Real.sqrt (Fintype.card X))⁻¹ : ℝ) : ℂ) • walkA P i ∧
      startVec P = ∑ j, (((Real.sqrt (Fintype.card X))⁻¹ : ℝ) : ℂ) • walkB P j ∧
      ‖startVec P‖ = 1 ∧ mu P (startVec P) = startVec P

/-- **The absorbing chain** (Sze04 pp. 9–10, 12): `P'` is a Markov chain, `P' = P` if `G = ∅`, and
for symmetric `P` its half discriminant is `D = √(P' ∘ P'ᵀ) = [[P₁, 0], [0, I]]`. -/
def AbsorbingChain : Prop :=
  ∀ (X : Type u) [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (G : Finset X),
    P ∈ rowStochastic ℝ X → Pᵀ = P →
      absorb P G ∈ rowStochastic ℝ X ∧ (G = ∅ → absorb P G = P) ∧
      ∀ i j, halfDiscr (absorb P G) i j =
        if i ∈ G ∨ j ∈ G then (if i = j then 1 else 0) else ((P i j : ℝ) : ℂ)

/-- **Sze04 Lemma 2**: "The spectral radius of `P₁` is at most `1 − δε/2`", for `|G| ≥ εn`. -/
def Lemma2 : Prop :=
  ∀ (X : Type u) [Fintype X] [DecidableEq X] [Nonempty X] (P : Matrix X X ℝ) (δ ε : ℝ)
    (G : Finset X), DetectHyps P δ ε → ε * Fintype.card X ≤ G.card →
      ∀ z ∈ spectrum ℂ ((offBlock P G).map (algebraMap ℝ ℂ)), ‖z‖ ≤ 1 - δ * ε / 2

/-- **Sze04 Lemma 3**: "The probability that for a random `K ∈ [1, 1000/√(δε)]` the value of
`amp_K` is at most 3 is at least `1/6`", for `|G| ≥ εn`. -/
def Lemma3 : Prop :=
  ∀ (X : Type u) [Fintype X] [DecidableEq X] [Nonempty X] (P : Matrix X X ℝ) (δ ε : ℝ)
    (G : Finset X), DetectHyps P δ ε → ε * Fintype.card X ≤ G.card →
      (1 / 6 : ℝ) ≤
        (((Finset.Icc 1 (kMax δ ε)).filter fun K => amp P G K ≤ 3).card : ℝ) / kMax δ ε

/-- **The run of FindMarked(`K`)** (Sze04 (11)–(14)): on `|0⟩|u⟩`, for any vector `u` of the walk
register and any box for `ν`, the program ends in `|0⟩(u + ν^K u)/2 + |1⟩(u − ν^K u)/2`. -/
def FinalState : Prop :=
  ∀ (X : Type u) [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (G : Finset X) (q : ℕ)
    (enc : X × X ↪ Qubits q) (U : Op q), IsWalkBox P G enc U →
      ∀ (u : EuclideanSpace ℂ (X × X)) (K : ℕ),
        (findMarked q K).run (fun _ => U) (tensor (ket ![0]) (encode enc u)) =
          tensor (ket ![0]) (encode enc ((1 / 2 : ℂ) • (u + (nu P G ^ K) u))) +
            tensor (ket ![1]) (encode enc ((1 / 2 : ℂ) • (u - (nu P G ^ K) u)))

/-- **The walk steps** (R9): FindMarked(`K`) calls the box `K` times, each time controlled, and makes
no other call. -/
def WalkSteps : Prop :=
  ∀ q K : ℕ, (findMarked q K).queries = K ∧ (findMarked q K).calls () Call.ctrl = K

/-- **Sze04 Theorem 2**, with the block's cost sentence. For every symmetric ergodic chain `P` on
`[n]` with eigenvalue gap at least `δ > 0`, every `0 < ε ≤ 1` and every encoding of the walk
register, the range of `K` is not empty and every run makes at most `1000/√(δε)` walk steps; and
for every marked set `G` and every box for its walk `ν`, with `K` uniform on the range:
1. if `G = ∅`, FindMarked(`K`) outputs `0` with probability `1`;
2. if `|G| ≥ εn`, it outputs `1` with probability at least `1/1000`. -/
def Theorem2 : Prop :=
  ∀ (X : Type u) [Fintype X] [DecidableEq X] [Nonempty X] (P : Matrix X X ℝ) (δ ε : ℝ),
    DetectHyps P δ ε → ∀ (q : ℕ) (enc : X × X ↪ Qubits q),
      1 ≤ kMax δ ε ∧
      (∀ K ∈ Finset.Icc 1 (kMax δ ε), ((findMarked q K).queries : ℝ) ≤ 1000 / Real.sqrt (δ * ε)) ∧
      ∀ (G : Finset X) (U : Op q), IsWalkBox P G enc U →
        (G = ∅ → detectProb δ ε enc G U (startVec P) false = 1) ∧
        (ε * Fintype.card X ≤ G.card → 1 / 1000 ≤ detectProb δ ε enc G U (startVec P) true)

/-- **The statement of item SZEGEDYDETECT**: Sze04 Theorem 2 with its cost, Lemmas 1–3, the
absorbing chain, the run (11)–(14) and the walk-step count. -/
def Statement : Prop :=
  Theorem2.{u} ∧ Lemma1.{u} ∧ Lemma2.{u} ∧ Lemma3.{u} ∧ AbsorbingChain.{u} ∧ FinalState.{u} ∧
    WalkSteps

end

end QCertBench.SZEGEDYDETECT
