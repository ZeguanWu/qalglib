import QCertBench.PATTERNSEM.Model
import QCertBench.STANDARD.Statement

/-!
# SIGNALSHIFT: signal shifting (definitions)

Item `SIGNALSHIFT` (`items/SIGNALSHIFT/ITEM.md`), library block `signalshift` (family MCALC). This
file only defines; `QCertBench.SIGNALSHIFT.Statement` states the item's claims about these
definitions. Every definition below is part of the frozen statement.

## Sources

* V. Danos, E. Kashefi, P. Panangaden, *The measurement calculus*, arXiv:0704.1263v1 (library
  source `DKP07`): §3.1, p. 10 (the command `S_i^s : q, Γ ↦ q, Γ[Γ(i) + s_Γ/i]`, "shifting the
  measurement outcome at `i` by the amount `s_Γ`"; `|+_{α+π}⟩, |−_{α+π}⟩ = |−_α⟩, |+_α⟩`;
  Eq. (6) `ᵗ[M_i^α]ˢ = S_i^t ⁰[M_i^α]ˢ`); §5.4, p. 19 (the rules `⇒_S`, "`s[t/s_i]` denotes the
  substitution of `s_i` with `t` in `s`", "when we write a `t` explicitly on the upper left of an
  `M`, we mean that `t ≠ 0`", "Clearly one can dispose of `S_i^t` when it hits the end of the
  pattern command sequence", "we always apply first the standardization rules and then signal
  shifting").
* A. Broadbent, E. Kashefi, *Parallelizing quantum circuits*, arXiv:0704.1736v1 (library source
  `BK09`): §2.2, Eqs. (5)–(8), p. 5 ("we refer to signal shifting as the procedure of applying the
  signal shifting rules until no further rules are applicable"; standard form: preparation,
  entanglement, measurement, correction, p. 4); §3.2, Definitions 3.2 and 3.3, pp. 7–8 (the
  execution digraph and the quantum computation depth); §5, Theorem 5.1 and its proof, pp. 10–11.

Formulas checked against rendered PDF pages on 2026-11-12 (DKP07 pp. 10, 19–20; BK09 pp. 4–5,
7–8, 10–11).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Run order.** Item `PATTERN` stores commands in run order (first command first); a printed rule
  `L ⇒ R` of DKP07 or BK09 appears here as `reverse L ⇒ reverse R` (item `STANDARD`'s convention).
* **The substitution** `s[t + s_i/s_i]` (`shiftSig`): in item `PATTERN`'s normal form a signal is a
  constant plus `Σ_{k ∈ dom} s_k` over `ℤ₂`, so replacing `s_i` by `t + s_i` adds `t` when
  `i ∈ dom` and changes nothing otherwise.
* **`S_i^t` as a command** (`SCmd.shift`) exists only in the rewriting `⇒_S` (`SRule`, `SStep`):
  item `PATTERN`'s commands extended by it, with DKP07's five rules of p. 19 and the discarding of an
  `S` at the end of the sequence. Its meaning on a branch is the change of the outcome map
  `Γ ↦ Γ[Γ(i) + t_Γ/i]` (`Function.update`), as in the claim `ZShift`.
* **Signal shifting** (`shiftList`, `signalShift`): the `(X, Y)` measurements are taken one at a
  time in run order; for `ᵗ[M_i^α]ˢ` the Z-signal becomes `0` and every later command gets the
  substitution `s[t + s_i/s_i]` in its signals (`shiftCmd`). This is rule (5) followed by pushing
  `S_i^t` to the end with rules (6)–(8) and discarding it there, the single step that BK09's proof of
  Theorem 5.1 analyses ("after the signal `S_i^t` has been shifted"). For `t = 0` the step changes
  nothing (rule (5) needs `t ≠ 0`).
* **The execution digraph** (BK09 Definition 3.2): node set `V`; an arc `a → j` for each
  measurement `ᵗ[M_j]ˢ` with `a` in the domain of `s` or `t`, and for each correction `X_j^s`,
  `Z_j^s` with `a` in the domain of `s` (`ExecArc`).
* **The quantum computation depth** (BK09 Definition 3.3: "the number of vertices on the longest
  directed path between a start and end node"): the largest number of vertices of a directed path
  (distinct vertices of `V`, consecutive ones joined by arcs) (`qdepth`). A longest path in a finite
  acyclic digraph starts at a node of in-degree `0` and ends at one of out-degree `0`.
-/

namespace QCertBench.SIGNALSHIFT

open QCertBench.PATTERN QCertBench.PATTERNSEM QCertBench.STANDARD

noncomputable section

universe u

variable {Q : Type u} [DecidableEq Q]

/-! ## The substitution `s[t + s_i/s_i]` (DKP07 p. 19; BK09 p. 5) -/

/-- **`s[t + s_i/s_i]`**: the signal `u` with the outcome `s_i` replaced by `t + s_i` (DKP07 p. 19:
"`s[t/s_i]` denotes the substitution of `s_i` with `t` in `s`"). In item `PATTERN`'s normal form
this adds `t` when `i` is in the domain of `u`, and leaves `u` unchanged otherwise. -/
def shiftSig (i : Q) (t u : Signal Q) : Signal Q :=
  if i ∈ u.dom then u + t else u

/-- **A signal shift `S_i^t` passing a command** (DKP07 p. 19, the right sides of rules (6)–(8);
BK09 Eqs. (6)–(8)): the substitution `s[t + s_i/s_i]` in every signal of the command. `N` and `E`
have no signal. -/
def shiftCmd (i : Q) (t : Signal Q) : Cmd Q → Cmd Q
  | .N j => .N j
  | .E j k h => .E j k h
  | .M j p α s r => .M j p α (shiftSig i t s) (shiftSig i t r)
  | .X j s => .X j (shiftSig i t s)
  | .Z j s => .Z j (shiftSig i t s)

/-! ## Signal shifting (DKP07 §5.4; BK09 §2.2) -/

/-- **Signal shifting of a command list** (run order): the first `(X, Y)` measurement `ᵗ[M_i^α]ˢ`
loses its Z-signal (rule (5): `ᵗ[M_i^α]ˢ ⇒ S_i^t [M_i^α]ˢ`), the shift `S_i^t` passes every later
command (rules (6)–(8): `shiftCmd i t`) and is discarded at the end, and the rest of the list is
shifted in the same way. -/
def shiftList : List (Cmd Q) → List (Cmd Q)
  | [] => []
  | c :: l =>
    match c with
    | .M i .XY α s t => .M i .XY α s Signal.zero :: shiftList (l.map (shiftCmd i t))
    | c => c :: shiftList l
  termination_by l => l.length
  decreasing_by all_goals simp

/-- **The signal-shifted pattern** (BK09 §2.2: "signal shifting as the procedure of applying the
signal shifting rules until no further rules are applicable"): the same `V`, `I`, `O`, and the
command list shifted by `shiftList`. -/
def signalShift (P : Pattern Q) : Pattern Q :=
  ⟨P.V, P.I, P.O, shiftList P.cmds⟩

/-! ## The rewriting `⇒_S` (DKP07 §5.4, p. 19), in run order -/

/-- **Commands with signal shifts**: item `PATTERN`'s commands and the signal shifting command
`S_i^t` (DKP07 §3.1, p. 10: "We introduce an additional command called signal shifting"). -/
inductive SCmd (Q : Type u) : Type u
  /-- A command of item `PATTERN`. -/
  | cmd (c : Cmd Q)
  /-- `S_i^t`: shift the outcome of qubit `i` by the value of the signal `t`. -/
  | shift (i : Q) (t : Signal Q)

/-- **The signal shifting rules** of DKP07 p. 19 (BK09 Eqs. (5)–(8) are the first four), each as a
pair (left side, right side) of command blocks in run order. -/
inductive SRule : List (SCmd Q) → List (SCmd Q) → Prop
  /-- Rule (5), printed `ᵗ[M_i^α]ˢ ⇒ S_i^t [M_i^α]ˢ` (Eq. (6)), for `t ≠ 0` and DKP07's `(X, Y)`
  measurements. -/
  | meas (i : Q) (α : ℝ) (s t : Signal Q) (ht : t ≠ Signal.zero) :
      SRule [.cmd (.M i .XY α s t)] [.cmd (.M i .XY α s Signal.zero), .shift i t]
  /-- Rule (6), printed `X_j^s S_i^t ⇒ S_i^t X_j^{s[t+s_i/s_i]}`. -/
  | passX (i j : Q) (t s : Signal Q) :
      SRule [.shift i t, .cmd (.X j s)] [.cmd (.X j (shiftSig i t s)), .shift i t]
  /-- Rule (7), printed `Z_j^s S_i^t ⇒ S_i^t Z_j^{s[t+s_i/s_i]}`. -/
  | passZ (i j : Q) (t s : Signal Q) :
      SRule [.shift i t, .cmd (.Z j s)] [.cmd (.Z j (shiftSig i t s)), .shift i t]
  /-- Rule (8), printed `ᵗ[M_j^α]ˢ S_i^r ⇒ S_i^r ^{t[r+s_i/s_i]}[M_j^α]^{s[r+s_i/s_i]}`, for DKP07's
  `(X, Y)` measurements. -/
  | passM (i j : Q) (α : ℝ) (r s t : Signal Q) :
      SRule [.shift i r, .cmd (.M j .XY α s t)]
        [.cmd (.M j .XY α (shiftSig i r s) (shiftSig i r t)), .shift i r]
  /-- The rule printed `S_i^s S_j^t ⇒ S_j^t S_i^{s[t+s_j/s_j]}` (DKP07 only). -/
  | passS (i j : Q) (s t : Signal Q) :
      SRule [.shift j t, .shift i s] [.shift i (shiftSig j t s), .shift j t]

/-- **One step of `⇒_S`**: one occurrence of the left side of a rule, a block of consecutive
commands, is replaced by its right side; or a signal shift at the end of the sequence is discarded
(DKP07 p. 19: "Clearly one can dispose of `S_i^t` when it hits the end of the pattern command
sequence"; the end of a run-order list is its tail). -/
def SStep (l l' : List (SCmd Q)) : Prop :=
  (∃ pre lhs rhs post : List (SCmd Q), SRule lhs rhs ∧ l = pre ++ lhs ++ post ∧
      l' = pre ++ rhs ++ post) ∨
    ∃ (pre : List (SCmd Q)) (i : Q) (t : Signal Q), l = pre ++ [.shift i t] ∧ l' = pre

/-- **`⇒_S⋆`**: any number of steps of `⇒_S`, zero included. -/
def SStar (l l' : List (SCmd Q)) : Prop :=
  Relation.ReflTransGen SStep l l'

/-- A command list as a list of commands with signal shifts (no shift). -/
def embed (l : List (Cmd Q)) : List (SCmd Q) :=
  l.map SCmd.cmd

/-! ## The execution digraph and the quantum depth (BK09 §3.2) -/

/-- The qubit whose command has arcs into it in the execution digraph: `j` for `ᵗ[M_j]ˢ`, `X_j^s`
and `Z_j^s` (`none` for `N` and `E`). -/
def cmdTarget : Cmd Q → Option Q
  | .M j _ _ _ _ => some j
  | .X j _ => some j
  | .Z j _ => some j
  | _ => none

/-- **An arc `a → j` of the execution digraph** (BK09 Definition 3.2): some measurement `ᵗ[M_j]ˢ`
of the pattern has `a` in the domain of `s` or `t`, or some correction `X_j^s`, `Z_j^s` has `a` in
the domain of `s` (item `PATTERN`'s `Cmd.dom`). -/
def ExecArc (P : Pattern Q) (a j : Q) : Prop :=
  ∃ c ∈ P.cmds, cmdTarget c = some j ∧ a ∈ c.dom

/-- **A directed path of the execution digraph**: a nonempty list of distinct nodes of `V`,
each joined to the next by an arc. -/
def IsPath (P : Pattern Q) (π : List Q) : Prop :=
  π ≠ [] ∧ π.Nodup ∧ (∀ v ∈ π, v ∈ P.V) ∧ π.IsChain (ExecArc P)

/-- **The quantum computation depth** (BK09 Definition 3.3): the number of vertices of a longest
directed path of the execution digraph (paths have at most `|V|` vertices). -/
def qdepth (P : Pattern Q) : ℕ :=
  sSup {n | ∃ π : List Q, IsPath P π ∧ π.length = n}

end

end QCertBench.SIGNALSHIFT
