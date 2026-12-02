import QCertBench.PATTERN.Model

/-!
# STANDARD: rewriting and standardization of measurement patterns (statement)

Item `STANDARD` (`items/STANDARD/ITEM.md`), library block `standard` (family MBFLOW). This file
defines the rewrite system of the measurement calculus on item `PATTERN`'s commands and states the
item's claims; it proves nothing. `QCertBench.STANDARD.Main` proves `statement : Statement`.

## Source

V. Danos, E. Kashefi, P. Panangaden, *The measurement calculus*, arXiv:0704.1263v1 (library source
`DKP07`), §5.1 (Eqs. (9)–(14), p. 14), §5.2 (the rewrite rules and the free commutation rules,
p. 15), §5.3 (the relations `⇒`, `⇒⋆`, "standard", Theorem 2 with its proof, pp. 16–17;
Definition 11 and Theorem 3 with its proof, pp. 17–18). Checked on rendered pages 14–18
(2026-11-11).

## Printed order and run order (read this before using the rules)

DKP07 writes a command sequence `A_n ⋯ A_1` and runs it **from right to left** ("`A_1` first",
§2.2; footnote 5, p. 15: "Recall that patterns are executed from right to left"). Item `PATTERN`
stores the commands **in run order**, first command first (`Pattern.cmds = [A_1, …, A_n]`;
`Pattern.ofPrinted` reverses a printed sequence). Every rule below is written in run order, so a
printed rule `L ⇒ R` appears here as `reverse L ⇒ reverse R`. For example the printed EX rule
`E_ij X_i^s ⇒ X_i^s Z_j^s E_ij` (`X_i^s` runs first, then `E_ij`) is `[X_i^s, E_ij] ⇒
[E_ij, Z_j^s, X_i^s]` here. Pushing entanglements "to the beginning of the pattern" (DKP07 §5, to
the right in print) moves them **towards the head** of the list; pushing corrections "to the end"
(to the left in print) moves them **towards the tail**.

## The rules (DKP07 p. 15), in run order

* `EX`: `[X_i^s, E_ij] ⇒ [E_ij, Z_j^s, X_i^s]` and `[X_j^s, E_ij] ⇒ [E_ij, Z_i^s, X_j^s]`
  (Eqs. (9)–(10) oriented);
* `EZ`: `[Z_i^s, E_ij] ⇒ [E_ij, Z_i^s]` and `[Z_j^s, E_ij] ⇒ [E_ij, Z_j^s]` (Eqs. (11)–(12));
* `MX`: `[X_i^r, ᵗ[M_i^α]^s] ⇒ [ᵗ[M_i^α]^{s+r}]` (Eq. (13));
* `MZ`: `[Z_i^r, ᵗ[M_i^α]^s] ⇒ [^{r+t}[M_i^α]^s]` (Eq. (14));
* the free commutation rules, for commands on disjoint sets of qubits: `[A, E_ij] ⇒ [E_ij, A]`
  for `A` not an entanglement (printed `E_ij A_k ⇒ A_k E_ij`), and `[C, A] ⇒ [A, C]` for a
  correction `C` and `A` not a correction (printed `A_k X_i^s ⇒ X_i^s A_k`, `A_k Z_i^s ⇒ Z_i^s A_k`).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Commands and patterns** are item `PATTERN`'s (`Cmd`, `Pattern`, `Signal` with its `ℤ₂` sum),
  with nothing added. A measurement `M i λ α s t` carries X-signal `s` and Z-signal `t`.
* **`E_ij` is an ordered pair.** `Cmd.E i j h` and `Cmd.E j i h'` are different commands, and no
  rule turns one into the other (DKP07 p. 14: "the rewrite system defined below does not allow one
  to rewrite `E_ij` to `E_ji`"); `EX` and `EZ` are written for a correction on either qubit.
* **`MX`, `MZ` only in the `(X, Y)` plane**: DKP07's measurements are `M_i^α` in the `(X, Y)`
  plane (item `PATTERN`'s `Plane.XY`); a measurement in another plane absorbs no correction.
* **"Disjoint sets of qubits"** compares `Cmd.qubits`, the qubits a command acts on (DKP07: "`k⃗`
  represent the qubits acted upon by command `A`, and are supposed to be distinct from `i` and
  `j`"); signal domains are not qubits acted upon.
* **No other rules.** There are no `EE` and no `CC` commutations (DKP07 pp. 16, 18), and no rule
  moves a preparation `N`: `N` is neither an entanglement nor a correction, so it takes part in the
  free commutation rules only as the command `A`.
* **A rewrite step** (`Rewrites`) replaces one occurrence of the left side of a rule, a block of
  consecutive commands, by its right side, and keeps `V`, `I` and `O` ("both patterns have the same
  type", DKP07 p. 16). `RewritesStar` is its reflexive–transitive closure `⇒⋆`. A pattern is
  **standard** if no rewrite step applies to it.
* **EMC form** (Definition 11): in run order, the entanglements first, then the measurements, then
  the corrections (`EMC`); `NEMC` puts preparations first. DKP07 "usually just elide these `N`
  commands": here that is a pattern with no `N` command, whose non-input qubits item `PATTERN`
  prepares at the start (`implicitPrep`).

## What is stated

* `Termination` (Theorem 2): rewriting terminates (the converse of `Rewrites` is well founded), and
  each pattern rewrites to only finitely many standard patterns.
* `UniqueStandard` (Theorem 3, first part): each pattern rewrites to exactly one standard pattern.
* `EMCForm` (Theorem 3, second part): the standard pattern of a pattern that satisfies (D1), has no
  `N` command and measures only in the `(X, Y)` plane is in EMC form. Each of the three conditions
  is needed (`Sanity.lean`: a standard pattern with an `N` command, one with an `(X, Z)`
  measurement, and one violating (D1), none in EMC form).

Not stated (see `ITEM.md`): Proposition 10 (soundness of rewriting for the realized map; rule 5,
owner look: its written proof only asserts the equations), Eqs. (9)–(16) as equations, Definition 12
and Proposition 13, Algorithm 1 and its count, §5.4 (signal shifting).
-/

namespace QCertBench.STANDARD

open QCertBench.PATTERN

universe u

/-! ## Kinds of commands -/

section Kinds

variable {Q : Type u}

/-- A preparation `N_i`. -/
def IsPrep : Cmd Q → Prop
  | .N _ => True
  | _ => False

/-- An entanglement `E_ij`. -/
def IsEnt : Cmd Q → Prop
  | .E _ _ _ => True
  | _ => False

/-- A measurement `ᵗ[M_i^{λ,α}]ˢ`. -/
def IsMeas : Cmd Q → Prop
  | .M _ _ _ _ _ => True
  | _ => False

/-- A correction `X_i^s` or `Z_i^s` (DKP07's `C`). -/
def IsCorr : Cmd Q → Prop
  | .X _ _ => True
  | .Z _ _ => True
  | _ => False

end Kinds

section Defs

variable {Q : Type u} [DecidableEq Q]

/-! ## The rewrite rules (DKP07 §5.2, p. 15), in run order -/

/-- **The rewrite rules** of DKP07 §5.2 (p. 15), each as a pair (left side, right side) of command
blocks **in run order** (first command first; the module docstring explains the reversal of
DKP07's printed order). -/
inductive Rule : List (Cmd Q) → List (Cmd Q) → Prop
  /-- `EX`, correction on the first qubit: printed `E_ij X_i^s ⇒ X_i^s Z_j^s E_ij` (Eq. (9)). -/
  | ex₁ (i j : Q) (h : i ≠ j) (s : Signal Q) :
      Rule [.X i s, .E i j h] [.E i j h, .Z j s, .X i s]
  /-- `EX`, correction on the second qubit: printed `E_ij X_j^s ⇒ X_j^s Z_i^s E_ij` (Eq. (10)). -/
  | ex₂ (i j : Q) (h : i ≠ j) (s : Signal Q) :
      Rule [.X j s, .E i j h] [.E i j h, .Z i s, .X j s]
  /-- `EZ`, correction on the first qubit: printed `E_ij Z_i^s ⇒ Z_i^s E_ij` (Eq. (11)). -/
  | ez₁ (i j : Q) (h : i ≠ j) (s : Signal Q) :
      Rule [.Z i s, .E i j h] [.E i j h, .Z i s]
  /-- `EZ`, correction on the second qubit: printed `E_ij Z_j^s ⇒ Z_j^s E_ij` (Eq. (12)). -/
  | ez₂ (i j : Q) (h : i ≠ j) (s : Signal Q) :
      Rule [.Z j s, .E i j h] [.E i j h, .Z j s]
  /-- `MX`: printed `ᵗ[M_i^α]^s X_i^r ⇒ ᵗ[M_i^α]^{s+r}` (Eq. (13)), for a measurement in the
  `(X, Y)` plane. -/
  | mx (i : Q) (α : ℝ) (s t r : Signal Q) :
      Rule [.X i r, .M i .XY α s t] [.M i .XY α (s + r) t]
  /-- `MZ`: printed `ᵗ[M_i^α]^s Z_i^r ⇒ ^{r+t}[M_i^α]^s` (Eq. (14)), for a measurement in the
  `(X, Y)` plane. -/
  | mz (i : Q) (α : ℝ) (s t r : Signal Q) :
      Rule [.Z i r, .M i .XY α s t] [.M i .XY α s (r + t)]
  /-- Free commutation of an entanglement: printed `E_ij A_k⃗ ⇒ A_k⃗ E_ij` "where `A` is not an
  entanglement", the qubits of `A` distinct from `i` and `j`. -/
  | commE (a : Cmd Q) (i j : Q) (h : i ≠ j) (ha : ¬ IsEnt a) (hd : Disjoint a.qubits {i, j}) :
      Rule [a, .E i j h] [.E i j h, a]
  /-- Free commutation of a correction: printed `A_k⃗ X_i^s ⇒ X_i^s A_k⃗` and
  `A_k⃗ Z_i^s ⇒ Z_i^s A_k⃗` "where `A` is not a correction", on disjoint qubits. -/
  | commC (c a : Cmd Q) (hc : IsCorr c) (ha : ¬ IsCorr a) (hd : Disjoint c.qubits a.qubits) :
      Rule [c, a] [a, c]

/-- **One rewrite of a command list**: one occurrence of the left side of a rule, a block of
consecutive commands, is replaced by its right side. -/
def ListStep (l l' : List (Cmd Q)) : Prop :=
  ∃ pre lhs rhs post : List (Cmd Q),
    Rule lhs rhs ∧ l = pre ++ lhs ++ post ∧ l' = pre ++ rhs ++ post

/-- **`𝒫 ⇒ 𝒫'`** (DKP07 §5.3, p. 16): "both patterns have the same type, and one obtains the
command sequence of `𝒫'` from the command sequence of `𝒫` by applying one … of the rewrite
rules". The type is the triple `(V, I, O)`. -/
def Rewrites (P P' : Pattern Q) : Prop :=
  P'.V = P.V ∧ P'.I = P.I ∧ P'.O = P.O ∧ ListStep P.cmds P'.cmds

/-- **`𝒫 ⇒⋆ 𝒫'`**: any number of rewrite steps, zero included. -/
def RewritesStar (P P' : Pattern Q) : Prop :=
  Relation.ReflTransGen Rewrites P P'

/-- **A standard pattern** (DKP07 p. 16): "for no `𝒫'`, `𝒫 ⇒ 𝒫'`". -/
def Standard (P : Pattern Q) : Prop :=
  ∀ P' : Pattern Q, ¬ Rewrites P P'

/-! ## EMC form (DKP07 Definition 11, p. 17) -/

/-- **NEMC form** (DKP07 Definition 11): in run order, the preparations first, then the
entanglements, then the measurements, then the corrections. -/
def NEMC (l : List (Cmd Q)) : Prop :=
  ∃ ns es ms cs : List (Cmd Q), l = ns ++ es ++ ms ++ cs ∧
    (∀ c ∈ ns, IsPrep c) ∧ (∀ c ∈ es, IsEnt c) ∧ (∀ c ∈ ms, IsMeas c) ∧ (∀ c ∈ cs, IsCorr c)

/-- **EMC form** (DKP07 p. 17: "We will usually just say 'EMC' form since … we usually just elide
these `N` commands"): in run order, the entanglements first, then the measurements, then the
corrections, and no preparation. -/
def EMC (l : List (Cmd Q)) : Prop :=
  ∃ es ms cs : List (Cmd Q), l = es ++ ms ++ cs ∧
    (∀ c ∈ es, IsEnt c) ∧ (∀ c ∈ ms, IsMeas c) ∧ (∀ c ∈ cs, IsCorr c)

/-- **Preparations elided**: the pattern has no `N` command (its non-input qubits are prepared at
the start, item `PATTERN`'s `implicitPrep`). -/
def NoPrep (P : Pattern Q) : Prop :=
  ∀ c ∈ P.cmds, ¬ IsPrep c

/-- **DKP07's measurements**: every measurement of the pattern is in the `(X, Y)` plane. -/
def OnlyXY (P : Pattern Q) : Prop :=
  ∀ c ∈ P.cmds, ∀ (i : Q) (p : Plane) (α : ℝ) (s t : Signal Q), c = .M i p α s t → p = .XY

end Defs

/-! ## The claims -/

/-- **Theorem 2 (Termination)** (DKP07 p. 16: "All rewriting sequences beginning with a pattern
`𝒫` terminate after finitely many steps. For our rewrite system, this implies that for all `𝒫`
there exist finitely many `𝒫'` such that `𝒫 ⇒⋆ 𝒫'` where the `𝒫'` are standard"): the converse
of `Rewrites` is well founded, and for every pattern the set of standard patterns it rewrites to is
finite. -/
def Termination : Prop :=
  ∀ (Q : Type u) [DecidableEq Q],
    WellFounded (fun P' P : Pattern Q => Rewrites P P') ∧
      ∀ P : Pattern Q, {P' : Pattern Q | RewritesStar P P' ∧ Standard P'}.Finite

/-- **Theorem 3 (Confluence), the unique standard pattern** (DKP07 p. 17: "For all `𝒫`, there
exists a unique standard `𝒫'`, such that `𝒫 ⇒⋆ 𝒫'`"). -/
def UniqueStandard : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (P : Pattern Q),
    ∃! P' : Pattern Q, RewritesStar P P' ∧ Standard P'

/-- **Theorem 3 (Confluence), EMC form** (DKP07 p. 17: "and `𝒫'` is in EMC form"), for a pattern
that satisfies (D1) (item `PATTERN`'s `D1`, the part of definiteness the proof uses: "this is what
condition (D1) forbids", p. 18), has its preparations elided (`NoPrep`) and measures in the
`(X, Y)` plane only (`OnlyXY`): every standard pattern it rewrites to is in EMC form. -/
def EMCForm : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (P P' : Pattern Q),
    P.D1 → NoPrep P → OnlyXY P → RewritesStar P P' → Standard P' → EMC P'.cmds

/-- The statement of item `STANDARD`: DKP07 Theorems 2 and 3. -/
def Statement : Prop :=
  Termination.{u} ∧ UniqueStandard.{u} ∧ EMCForm.{u}

end QCertBench.STANDARD
