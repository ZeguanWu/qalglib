import QCertBench.JUNIV.Model
import QCertBench.FLOW.Model
import QCertBench.SIGNALSHIFT.Defs

/-!
# CIRCTOPATTERN: from circuits to patterns with flow (definitions)

Item `CIRCTOPATTERN` (`items/CIRCTOPATTERN/ITEM.md`), library block `circtopattern` (family MBUNIV).
This file only defines. `QCertBench.CIRCTOPATTERN.Statement` states the item's claims. Later items
(block `bkdepth`) build on these definitions, so they are part of the frozen statement.

## Sources

* A. Broadbent, E. Kashefi, *Parallelizing quantum circuits*, arXiv:0704.1736v1 (library source
  `BK09`), §7, pp. 16–18: the family `𝔘 = {∧Z, J(α)}`; the patterns `J(α) := X_2^{s_1} M_1^{−α} E_12`
  (13) and `∧Z := E_12` (14); Definition 7.1 ("The corresponding standard pattern `𝒫` is obtained by
  replacing each gate in `C` with its corresponding pattern given by equations (13) and (14), and then
  performing standardization and signal shifting"); Definition 7.2 (the labelled entanglement graph
  `G_C`, Steps 1–2, Figure 6); Proposition 7.3 with its proof; the paragraph after it ("one needs to
  add measurement commands with angles being the same angles of the `J(α)` gates. These angles are
  assigned to the qubits labelled Input in Step (1) … The dependency structure is the one obtained
  from the Flow Theorem"); Proposition 7.4 with its proof.
* V. Danos, E. Kashefi, P. Panangaden, *The measurement calculus*, arXiv:0704.1263v1 (`DKP07`): §4,
  Eqs. (7)–(8) (p. 13); §5.3, Theorem 3 (p. 17, the standard form).

Formulas checked against rendered PDF pages on 2026-11-12 (BK09 pp. 16–19; DKP07 p. 13).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Circuits** are item JUNIV's circuits over `{J(α), ∧Z}` on `n` wires (`Circuit JGate n`, item
  CIRCUIT's instruction lists, first instruction first). The wires are BK09's logical qubits.
* **Qubits** are natural numbers. Wire `k` starts on qubit `k` (`k < n`, the inputs); the `g`-th
  `J` gate of the circuit, counted from `0`, puts its output on the fresh qubit `n + g`.
* **The translation** (`translate`, Definition 7.1 before standardization) is built gate by gate
  (`TState.step`), keeping the current qubit of each wire (`cur`):
  * `J(α)` on wire `t`, current qubit `v`, fresh qubit `u`: item JGADGET's pattern `𝔍(α)` on
    `v, u`, the commands `E_vu`, `M_v^{−α}`, `X_u^{s_v}` (Eq. (13), run order); `u` becomes the
    current qubit of `t`.
  * `∧Z` on wires `a, b`: the command `E_{cur a, cur b}` (Eq. (14)).

  The pattern has computation space `{0, …, n + G₂ − 1}`, inputs `{0, …, n − 1}`, the final current
  qubits as outputs, and no preparation command (item PATTERN's `implicitPrep` prepares the fresh
  qubits in `|+⟩`, as for JGADGET's `𝔍(α)`). Definition 7.1's pattern is then item STANDARD's
  standard form of it (`RewritesStar` to a `Standard` pattern), signal shifted (item SIGNALSHIFT's
  `signalShift`).
* **The labelled entanglement graph `G_C`** (Definition 7.2), built in the same pass: its vertices are
  the qubits; each `J` gate on wire `t` adds the edge from the current vertex of `t` (labelled Input)
  to a new vertex (Output); each `∧Z` on wires `a, b` adds the edge between their current vertices.
  Step 2's contraction of consecutive vertices on a wire is the sharing of the current vertex: an
  Input/Output vertex of a `∧Z` is the current vertex of its wire, and the Output vertex of a `J`
  becomes the current vertex. The inputs are the first vertices of the wires, the outputs the last
  (`gcOpen`, item OPENGRAPH's `OpenGraph` on the vertex set).
* **The wires' successor** (`gcSucc`): a vertex that a `J` gate replaces is sent to the vertex it
  creates (the next vertex on the same wire). **The angles** (`gcAngle`): that vertex, labelled Input
  in Step 1, gets the angle `−α` of the `J(α)` gate's measurement `M^{−α}` (Eq. (13)).
-/

namespace QCertBench.CIRCTOPATTERN

open QCertBench.CIRCUIT QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.JUNIV
  QCertBench.JGADGET

noncomputable section

/-- The state of the translation after a prefix of the circuit. -/
structure TState (n : ℕ) where
  /-- The current qubit (vertex of `G_C`) of each wire. -/
  cur : Fin n → ℕ
  /-- The next fresh qubit. -/
  next : ℕ
  /-- The pattern's commands so far, in run order. -/
  cmds : List (Cmd ℕ)
  /-- The edges of `G_C` so far. -/
  edges : Finset (Sym2 ℕ)
  /-- The wires' successor so far: a replaced vertex goes to the vertex that replaced it. -/
  succ : ℕ → ℕ
  /-- The measurement angles so far, on the replaced vertices. -/
  angle : ℕ → ℝ

/-- Before any gate: wire `k` on qubit `k`, the fresh qubits from `n` on, nothing else. -/
def TState.init (n : ℕ) : TState n :=
  ⟨fun k => k, n, [], ∅, id, fun _ => 0⟩

/-- **One gate of the translation.** `J(α)` on wire `t` with current qubit `v` and fresh qubit `u`:
JGADGET's `𝔍(α)` on `v, u`, the edge `{v, u}`, `u` the new current qubit, `v ↦ u`, angle `−α` at `v`.
`∧Z` on wires `a, b`: `E` on their current qubits and that edge. (The two `else` branches are never
taken: the current qubits are distinct and below the fresh one.) -/
def TState.step {n : ℕ} (s : TState n) : Instr JGate n → TState n
  | ⟨.J α, w⟩ =>
    { cur := Function.update s.cur (w 0) s.next
      next := s.next + 1
      cmds := s.cmds ++
        (if h : s.cur (w 0) ≠ s.next then (jPattern (s.cur (w 0)) s.next h α).cmds else [])
      edges := insert s(s.cur (w 0), s.next) s.edges
      succ := Function.update s.succ (s.cur (w 0)) s.next
      angle := Function.update s.angle (s.cur (w 0)) (-α) }
  | ⟨.CZ, w⟩ =>
    { s with
      cmds := s.cmds ++
        (if h : s.cur (w 0) ≠ s.cur (w 1) then [Cmd.E (s.cur (w 0)) (s.cur (w 1)) h] else [])
      edges := insert s(s.cur (w 0), s.cur (w 1)) s.edges }

/-- The state after the whole circuit (first instruction first). -/
def run {n : ℕ} (C : Circuit JGate n) : TState n :=
  C.foldl TState.step (TState.init n)

/-- Whether an instruction is a `J` gate. -/
def isJGate {n : ℕ} : Instr JGate n → Bool
  | ⟨.J _, _⟩ => true
  | ⟨.CZ, _⟩ => false

/-- **`G₂`**: the number of `J` gates of the circuit (BK09 Proposition 7.4). -/
def numJ {n : ℕ} (C : Circuit JGate n) : ℕ :=
  C.countP isJGate

/-- **The translation** (BK09 Definition 7.1, before standardization): each gate replaced by its
pattern, Eqs. (13)–(14), on the qubits described above. -/
def translate {n : ℕ} (C : Circuit JGate n) : Pattern ℕ :=
  ⟨Finset.range (run C).next, Finset.range n, Finset.univ.image (run C).cur, (run C).cmds⟩

/-- The vertices of `G_C`: the qubits `0, …, n + G₂ − 1`. -/
def gcVerts {n : ℕ} (C : Circuit JGate n) : Finset ℕ :=
  Finset.range (run C).next

/-- The output vertices of `G_C`: the last vertex of each wire. -/
def gcOut {n : ℕ} (C : Circuit JGate n) : Finset ℕ :=
  Finset.univ.image (run C).cur

/-- The edges of `G_C` (BK09 Definition 7.2). -/
def gcEdges {n : ℕ} (C : Circuit JGate n) : Finset (Sym2 ℕ) :=
  (run C).edges

/-- The vertex type of `G_C`. -/
abbrev GV {n : ℕ} (C : Circuit JGate n) : Type :=
  {a : ℕ // a ∈ gcVerts C}

/-- **The labelled entanglement graph `G_C`** (BK09 Definition 7.2) as item OPENGRAPH's open graph:
`{a, b}` is an edge when it is one of `gcEdges C`; the inputs are the first vertices of the wires,
the outputs the last. -/
def gcOpen {n : ℕ} (C : Circuit JGate n) : OpenGraph (GV C) where
  G :=
    { Adj := fun a b => a ≠ b ∧ s(a.1, b.1) ∈ gcEdges C
      symm := ⟨fun a b h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  I := (Finset.range n).subtype (· ∈ gcVerts C)
  O := (gcOut C).subtype (· ∈ gcVerts C)

instance {n : ℕ} (C : Circuit JGate n) : DecidableRel (gcOpen C).G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ s(a.1, b.1) ∈ gcEdges C))

/-- **The wires' successor** on `G_C`: a vertex replaced by a `J` gate goes to the vertex the gate
creates, the next vertex on the same wire (an output is sent to itself; it is never used). -/
def gcSucc {n : ℕ} (C : Circuit JGate n) : GV C → GV C := fun a =>
  if h : (run C).succ a.1 ∈ gcVerts C then ⟨(run C).succ a.1, h⟩ else a

/-- **The measurement angles** on `G_C`: `−α` at the vertex labelled Input of each `J(α)` gate
(Eq. (13)'s `M_1^{−α}`), `0` at the outputs (never used). -/
def gcAngle {n : ℕ} (C : Circuit JGate n) : GV C → ℝ := fun a =>
  (run C).angle a.1

end

end QCertBench.CIRCTOPATTERN
