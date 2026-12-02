import QCertBench.EFFGAP.Statement
import QCertBench.MARKOV.Statement2
import QCertBench.QPE.Defs

/-!
# ELECWALK: detecting a marked vertex in `O(√(RW))` walk steps (statement)

Item `ELECWALK` (`items/ELECWALK/ITEM.md`), library block `elecwalk`, the target of the family
`ELECNET`. This file defines and states; it proves nothing. `QCertBench.ELECWALK.Main` states
`statement : Statement`, which step 3 proves.

## Source

A. Belovs, *Quantum walks and electric networks*, arXiv:1302.3143v1 (`Bel13`): §2.1, §3 with
Eq. (3), Algorithm 1 and Theorem 4 with its proof (pp. 2–4). Every formula was checked against
rendered pages of the PDF on 2026-11-02.

## Model (each point is a reading choice in `ITEM.md`)

* **The network** (R1, R2). §3 assumes `G` bipartite with parts `A`, `B`, and `σ` supported in `A`.
  `IsNetwork` says: symmetric, non-negative weights, with an edge only across the parts. A zero weight
  is no edge (MARKOV's reading, issue MKV-3). `G` need not be connected and may have one vertex: this
  is wider than MARKOV's graphs (`Sanity.lean`). The double cover for a non-bipartite `G`, with its
  `W' = 2W`, `R' ≤ R`, is printed without proof and stays out (rule 5; issue ELECWALK-1).
* **The resistance promise** (R3). `R_{σ,M}` exists only when a flow does. The positive case is the
  proof's first line, "a flow from `σ` to `M` with energy at most `R`"; on MARKOV's graphs it is also
  stated as printed, `effRes w σ M ≤ R`. MARKOV's `IsFlow` and `energy` are reused. No flow exists for
  `M = ∅`, so the two cases exclude each other (`Sanity.lean`).
* **The space of the walk** (R4). The basis is `{|u⟩ : u ∈ S} ∪ {|e⟩ : e ∈ E}`, with `S` the support of
  `σ` and each edge oriented from `A` to `B` (`Site`). It is encoded in `q` qubits by any injection
  `enc` (`encode`), because QPE's program runs on qubits.
* **The star states and reflections** (R5). `starState … s u` is Eq. (3) with `s = C₁R`. `R_A` and `R_B` are
  `refl Π_A` and `refl Π_B`, where `Π_A`, `Π_B` project on the orthogonal complement of the star states
  of the unmarked vertices of the part. `Sanity.lean` proves this is the source's `⊕ D_u`.
  `R_B R_A` is JORDANROT's `reflProd`, `R_A` first.
* **The boxes** (R6). The walk depends on the unknown `M`, so the program sees it only as a black box
  of AA's query model. `IsWalkBox` says that a unitary `U` on `q` qubits acts as `R_B R_A` on the
  encoded space, with any action on unused codes. The access is controlled only (`Bel13` Theorem 3:
  "controlled applications of `U`"), not inverse. Step 2 of Algorithm 1 is a second box (`IsCheckBox`),
  which computes the marked bit for `u ∈ S`, the only vertices Step 2 asks about.
* **The step count** (R7) is the query count of the phase-estimation program, each controlled walk
  step counted once, and `U^{2^j}` as `2^j` calls. The block has no gate count, and none is stated.
  The check is not a walk step: its single call is stated apart.
* **The input** (R8). `ς = ∑_u √σ_u |u⟩` is given, one copy; its preparation is not counted (§3:
  "We assume the quantum walk starts in the state `ς`").
* **The constants** (R9). `C₁ = 2` and `C = 37` are fixed, chosen before the data, as "some constant"
  of §3 and "specified later" of Algorithm 1. The bound is `∃ C`, chosen first.
* **Precision** (R10). `m = ⌈log₂(37√(RW))⌉`, so `2^{-m} ≤ 1/(37√(RW))`, Step 5's precision.
* **Small `RW`** (R11). If `9RW < 1` the program makes no walk step: Steps 5–8 are skipped and the answer
  is "no marked vertices". `O(√(RW))` forces this for small `RW`, and Step 5's printed precision
  carries no information there. The printed algorithm does not say this.
* **"The eigenvalue is 1"** (R12) means the estimate register reads `0^m`, the outcome that a
  1-eigenvector gives with certainty.
* **"Detects … with probability at least 2/3"** (R13): the answer "marked vertices exist" has probability
  at least `2/3` in the positive case and at most `1/3` when `M = ∅`.
* **The walk keeps `σ` after Step 3** (R14). The algorithm does not know `M`, so `σ` and `R` in the star
  states stay as they are; the printed reduction "we further assume `S` is disjoint from `M`" changes
  them (issue ELECWALK-2).
-/

namespace QCertBench.ELECWALK

open scoped InnerProductSpace Classical
open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT QCertBench.QPE QCertBench.JORDANROT
open QCertBench.MARKOV Matrix

universe u

noncomputable section

section Walk

variable {V : Type u} [Fintype V]

/-- `Bel13` §2.1 and §3: a bipartite weighted graph with parts `A = partA` and `B = partAᶜ`: symmetric
non-negative weights, with an edge only between the parts. A zero weight is no edge. `w u u = 0`
follows. -/
structure IsNetwork (w : V → V → ℝ) (partA : Finset V) : Prop where
  symm : ∀ u v, w u v = w v u
  nonneg : ∀ u v, 0 ≤ w u v
  bipartite : ∀ u v, 0 < w u v → (u ∈ partA ↔ v ∉ partA)

/-- `Bel13` §2.1 and §3: `σ` is a probability distribution supported in `A`. -/
structure IsInitial (σ : V → ℝ) (partA : Finset V) : Prop where
  nonneg : ∀ u, 0 ≤ σ u
  sum_one : ∑ u, σ u = 1
  supp : ∀ u, σ u ≠ 0 → u ∈ partA

/-- `Bel13` §3: the edges, each oriented from `A` to `B`. -/
abbrev Edge (w : V → V → ℝ) (partA : Finset V) : Type u :=
  {e : V × V // e.1 ∈ partA ∧ 0 < w e.1 e.2}

/-- `Bel13` §3: the computational basis of the walk, `{|u⟩ : u ∈ S} ∪ {|e⟩ : e ∈ E}`. -/
abbrev Site (w : V → V → ℝ) (σ : V → ℝ) (partA : Finset V) : Type u :=
  {u : V // σ u ≠ 0} ⊕ Edge w partA

/-- The vector space of the walk. -/
abbrev WalkSpace (w : V → V → ℝ) (σ : V → ℝ) (partA : Finset V) : Type u :=
  EuclideanSpace ℂ (Site w σ partA)

variable (w : V → V → ℝ) (σ : V → ℝ) (partA : Finset V)

/-- `Bel13` Eq. (3) with `s = C₁R`: `ψ_u = √(σ_u/s) |u⟩ + ∑_{uv ∈ E} √(w_{uv}) |uv⟩`. For `u ∉ S` the
first term is absent. -/
def starState (s : ℝ) (u : V) : WalkSpace w σ partA :=
  WithLp.toLp 2 fun x => Sum.elim
    (fun y : {u : V // σ u ≠ 0} => if y.1 = u then ((Real.sqrt (σ u / s) : ℝ) : ℂ) else 0)
    (fun e : Edge w partA =>
      if e.1.1 = u ∨ e.1.2 = u then ((Real.sqrt (w e.1.1 e.1.2) : ℝ) : ℂ) else 0) x

/-- The projector on the orthogonal complement of the star states of the vertices in `T`. -/
def projOff (s : ℝ) (T : Set V) : WalkSpace w σ partA →L[ℂ] WalkSpace w σ partA :=
  ((Submodule.span ℂ (starState w σ partA s '' T))ᗮ).starProjection

/-- `Π_A`, with `R_A = refl Π_A`: the unmarked vertices of `A` reflect their star states, the marked
ones are the identity (`Bel13` §3). -/
def projA (s : ℝ) (M : Finset V) : WalkSpace w σ partA →L[ℂ] WalkSpace w σ partA :=
  projOff w σ partA s {u | u ∈ partA ∧ u ∉ M}

/-- `Π_B`, with `R_B = refl Π_B`. -/
def projB (s : ℝ) (M : Finset V) : WalkSpace w σ partA →L[ℂ] WalkSpace w σ partA :=
  projOff w σ partA s {u | u ∉ partA ∧ u ∉ M}

/-- `Bel13` §3: the step of the quantum walk, `R_B R_A`. -/
def walkStep (s : ℝ) (M : Finset V) : WalkSpace w σ partA →L[ℂ] WalkSpace w σ partA :=
  reflProd (projB w σ partA s M) (projA w σ partA s M)

/-- `Bel13` §3: the initial state `ς = ∑_u √σ_u |u⟩`. -/
def initState : WalkSpace w σ partA :=
  WithLp.toLp 2 fun x => Sum.elim
    (fun y : {u : V // σ u ≠ 0} => ((Real.sqrt (σ y.1) : ℝ) : ℂ)) (fun _ => 0) x

variable {w σ partA}

/-- The encoding of the walk space in `q` qubits: `|x⟩ ↦ |enc x⟩`. -/
def encode {q : ℕ} (enc : Site w σ partA ↪ Qubits q) (v : WalkSpace w σ partA) : State q :=
  ∑ x, v x • ket (enc x)

variable (w σ partA)

/-- The box `U` is the walk step on the encoded space (any action on the codes not in use). -/
def IsWalkBox (s : ℝ) (M : Finset V) {q : ℕ} (enc : Site w σ partA ↪ Qubits q) (U : Op q) : Prop :=
  U ∈ unitaryGroup (Qubits q) ℂ ∧
    ∀ v, act U (encode enc v) = encode enc (walkStep w σ partA s M v)

/-- `Bel13` Algorithm 1, Step 2, as a box on a flag qubit and the walk register:
`|b⟩|u⟩ ↦ |b ⊕ [u ∈ M]⟩|u⟩` for `u ∈ S`, any unitary action elsewhere. -/
def IsCheckBox (M : Finset V) {q : ℕ} (enc : Site w σ partA ↪ Qubits q) (Chk : Op (1 + q)) : Prop :=
  Chk ∈ unitaryGroup (Qubits (1 + q)) ℂ ∧
    ∀ (y : {u : V // σ u ≠ 0}) (b : Fin 2),
      act Chk (tensor (ket ![b]) (ket (enc (Sum.inl y)))) =
        tensor (ket ![b + if y.1 ∈ M then 1 else 0]) (ket (enc (Sum.inl y)))

end Walk

/-! ## The programs -/

/-- The walk box is on `q` qubits; a program may call it controlled, and not inverted. -/
abbrev WalkProgram (m q : ℕ) : Type :=
  Program Unit (fun _ => q) (fun _ => ⟨false, true⟩) (m + q)

/-- One controlled walk step, with its control on the wire of QPE's device `j`. -/
def ctrlWalk (m q : ℕ) (j : Fin m) :
    Instr (QSym Unit (fun _ => q) (fun _ => ⟨false, true⟩)) (m + q) :=
  ⟨Sum.inr ⟨(), BoxSym.ctrl rfl⟩, devWires m q j⟩

/-- `Bel13` Step 5: QPE's program with its device `j` written out as `2^j` controlled walk steps:
QPE's Hadamards, the controlled powers, QPE's inverse QFT. -/
def phaseProgram (m q : ℕ) : WalkProgram m q :=
  Program.ofCircuit (Circuit.mapWires (Fin.castAddEmb q) (hadamards m)) ++
    (List.finRange m).flatMap (fun j : Fin m => List.replicate (2 ^ (j : ℕ)) (ctrlWalk m q j)) ++
    Program.ofCircuit
      (Circuit.mapWires (Fin.castAddEmb q) ((qftCircuit m).inverse fun _ g => g.adjoint))

/-- `Bel13` Step 2: one call of the check box. The flag is the first wire. -/
def checkProgram (q : ℕ) : Program Unit (fun _ => 1 + q) (fun _ => ⟨false, false⟩) (1 + q) :=
  [⟨Sum.inr ⟨(), BoxSym.fwd⟩, Function.Embedding.refl _⟩]

/-- `C₁R`, with `C₁ = 2`. -/
def scale (R : ℝ) : ℝ := 2 * R

/-- Whether Steps 5–8 run: not when `9RW < 1` (reading R11). -/
def useWalk (R W : ℝ) : Prop := 1 ≤ 9 * R * W

/-- The number of estimate qubits for the precision `1/(37√(RW))` of Step 5. -/
def qpeBits (R W : ℝ) : ℕ := ⌈Real.logb 2 (37 * Real.sqrt (R * W))⌉₊

/-- The number of walk steps of the program, every run. -/
def walkSteps (R W : ℝ) (q : ℕ) : ℕ :=
  if useWalk R W then (phaseProgram (qpeBits R W) q).queries else 0

/-- The flag `0` part of a state, as a vector of the walk register (not normalized). -/
def notMarked {q : ℕ} (ξ : State (1 + q)) : State q :=
  WithLp.toLp 2 fun x => ξ (Fin.append ![0] x)

/-- The probability that Algorithm 1 outputs "marked vertices exist" on the input `ς`.
Step 2 measures the flag; outcome `1` (Steps 3–4) accepts. On outcome `0` the register holds
`notMarked ξ`, which has norm square the probability of outcome `0`, so the second term is the joint
probability of "not marked" and of the estimate `0^m` in Steps 5–7 (`Sanity.lean`). -/
def acceptProb (R W : ℝ) (q : ℕ) (U : Op q) (Chk : Op (1 + q)) (ς : State q) : ℝ :=
  let ξ := (checkProgram q).run (fun _ => Chk) (tensor (ket ![0]) ς)
  prob (measProj (Fin.castAddEmb q)) ξ ![1] +
    if useWalk R W then
      prob (measProj (Fin.castAddEmb q))
        ((phaseProgram (qpeBits R W) q).run (fun _ => U) (tensor (ket 0) (notMarked ξ))) 0
    else 0

/-- **`Bel13` Theorem 4** ("Algorithm 1 detects the presence of a marked vertex with probability at
least 2/3. The algorithm uses `O(√(RW))` steps of the quantum walk."). A constant `C` is chosen first.
Then for every bipartite network, every initial distribution, every public `R` and every encoding: the
program, fixed by `R`, `W` and `q` alone, makes one check call and at most `C√(RW)` walk steps in every
run; and for every `M` and every box pair for `M`:
1. if a flow from `σ` to `M` has energy at most `R`, it accepts with probability at least `2/3`;
2. the same for `effRes w σ M ≤ R`, as printed, on the graphs of item MARKOV;
3. if `M = ∅`, it accepts with probability at most `1/3`. -/
def Statement : Prop :=
  ∃ C : ℝ, ∀ (V : Type u) [Fintype V] (w : V → V → ℝ) (partA : Finset V) (σ : V → ℝ) (R : ℝ),
    IsNetwork w partA → IsInitial σ partA →
    ∀ (q : ℕ) (enc : Site w σ partA ↪ Qubits q),
      (checkProgram q).queries = 1 ∧
      (walkSteps R (totalWeight w) q : ℝ) ≤ C * Real.sqrt (R * totalWeight w) ∧
      ∀ (M : Finset V) (U : Op q) (Chk : Op (1 + q)),
        IsWalkBox w σ partA (scale R) M enc U → IsCheckBox w σ partA M enc Chk →
        let P := acceptProb R (totalWeight w) q U Chk (encode enc (initState w σ partA))
        ((∃ p, IsFlow w σ M p ∧ energy w p ≤ R) → 2 / 3 ≤ P) ∧
        (Nontrivial V → IsWeightedGraph w → M.Nonempty → effRes w σ M ≤ R → 2 / 3 ≤ P) ∧
        (M = ∅ → P ≤ 1 / 3)

end

end QCertBench.ELECWALK
