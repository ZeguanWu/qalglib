import QCertBench.SIGNALSHIFT.Defs

/-!
# SIGNALSHIFT: signal shifting (statement)

Item `SIGNALSHIFT` (`items/SIGNALSHIFT/ITEM.md`), library block `signalshift` (family MCALC). The
definitions are in `QCertBench.SIGNALSHIFT.Defs`; this file states the item's claims and proves
nothing. `QCertBench.SIGNALSHIFT.Main` proves `statement : Statement`.

## Sources

DKP07 (arXiv:0704.1263v1) §3.1, Eq. (6), p. 10, and §5.4, pp. 19–20; BK09 (arXiv:0704.1736v1)
§2.2, Eqs. (5)–(8), pp. 4–5, §3.2, Definitions 3.2–3.3, pp. 7–8, and §5, Theorem 5.1 with its
proof, pp. 10–11. Checked on rendered pages (2026-11-12).

## What is stated

* `ZShift` (DKP07 Eq. (6), with its reason `|±_{α+π}⟩ = |∓_α⟩`): on a branch whose outcome map is
  `σ`, the measurement `ᵗ[M_i^α]ˢ` is the measurement `⁰[M_i^α]ˢ` taken on the outcome map with the
  outcome of `i` shifted by `t_σ`, which `S_i^t` then shifts back.
* `Rules` (DKP07 §5.4; BK09 §2.2): a pattern in standard form (BK09: preparations, entanglements,
  measurements, corrections; item `STANDARD`'s `NEMC`) with `(X, Y)` measurements rewrites by `⇒_S`
  to its signal-shifted form, to which no rule of `⇒_S` applies.
* `NoZDependency` (DKP07 §5.4: signal shifting "allows one to dispose of dependencies induced by
  the Z-action"): no measurement of the signal-shifted pattern has a Z-signal.
* `DepthMonotone` (BK09 Theorem 5.1, "signal shifting for a standard pattern does not increase the
  depth"): the quantum computation depth of the signal-shifted pattern is at most that of the
  pattern.

Not stated (`ITEM.md`, R1):
* that the rules `⇒_S` keep the realized map (rule 5, issue SIGNALSHIFT-1): DKP07 proves Eq. (6)
  and says only that the other rules "merely propagate the signal shift" and that "Clearly one can
  dispose of `S_i^t` when it hits the end". The item proves it as a helper lemma outside this
  statement (`signalShift_sound` in `QCertBench.SIGNALSHIFT.Sound`), for later items whose proofs
  use signal shifting;
* that termination and confluence (DKP07 Theorems 2–3) extend to the rewriting with signal shifting
  (DKP07 p. 19: a sketch, issue MC-6), so in particular that every order of applying the rules gives
  the same pattern.
-/

namespace QCertBench.SIGNALSHIFT

open QCertBench.PATTERN QCertBench.PATTERNSEM QCertBench.STANDARD QCertBench.OPENGRAPH

universe u

/-- **DKP07 Eq. (6)** (p. 10: "`|+_{α+π}⟩, |−_{α+π}⟩ = |−_α⟩, |+_α⟩`. Thus changing `α` to
`α + π` amounts to swapping the outcomes of the measurements, and one has `ᵗ[M_i^α]ˢ =
S_i^t ⁰[M_i^α]ˢ`"). First the identity of the `(X, Y)`-plane bases (block `opengraph`'s
`ketPlane`, item `PATTERN`'s `|±_α⟩`); then the equation on a branch of block `patternsem`'s
semantics: for the outcome map `σ`, the step of `ᵗ[M_i^α]ˢ` equals the step of `⁰[M_i^α]ˢ` for the
outcome map in which the outcome of `i` is `σ i + t_σ` (the measurement on the right gives that
outcome, and `S_i^t` adds `t_σ` to it, DKP07's `Γ[Γ(i) + t_Γ/i]`, returning `σ i`). The signals do
not depend on the measured qubit itself (DKP07 p. 9: `Γ` must contain the domains of `s` and `t`). -/
def ZShift : Prop :=
  (∀ (α : ℝ) (b : Fin 2), ketPlane .XY (α + Real.pi) b = ketPlane .XY α (b + 1)) ∧
    ∀ (Q : Type u) [DecidableEq Q] (σ : Q → Fin 2) (i : Q) (α : ℝ) (s t : Signal Q)
      (S : Finset Q), i ∉ s.dom → i ∉ t.dom →
        step σ (.M i .XY α s t) S =
          step (Function.update σ i (σ i + t.eval σ)) (.M i .XY α s Signal.zero) S

/-- **The rules `⇒_S`** (DKP07 §5.4, p. 19: rules (5)–(8) and `S_i^s S_j^t ⇒ …`, "Clearly one can
dispose of `S_i^t` when it hits the end"; BK09 §2.2: "the procedure of applying the signal shifting
rules until no further rules are applicable"). For a pattern in standard form (`NEMC`, BK09 p. 4;
DKP07: "we always apply first the standardization rules and then signal shifting") whose
measurements are in the `(X, Y)` plane: its command list rewrites by `⇒_S⋆` to that of the
signal-shifted pattern, and no step of `⇒_S` applies to the result. -/
def Rules : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (P : Pattern Q), NEMC P.cmds → OnlyXY P →
    SStar (embed P.cmds) (embed (signalShift P).cmds) ∧
      ∀ l' : List (SCmd Q), ¬ SStep (embed (signalShift P).cmds) l'

/-- **No Z-dependency is left** (DKP07 §5.4, p. 19: signal shifting allows one "to dispose of
dependencies induced by the Z-action"; BK09 §5, p. 10: "push the Z dependencies of a pattern all
the way to the end"): in the signal-shifted pattern of a pattern in standard form with `(X, Y)`
measurements, every measurement has the Z-signal `0`. -/
def NoZDependency : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (P : Pattern Q), NEMC P.cmds → OnlyXY P →
    ∀ c ∈ (signalShift P).cmds, ∀ (i : Q) (p : Plane) (α : ℝ) (s t : Signal Q),
      c = .M i p α s t → t = Signal.zero

/-- **BK09 Theorem 5.1** (p. 10: "Signal shifting for a standard pattern does not increase the
depth"; the depth of a standard pattern is its quantum computation depth, Definition 3.3): for a
valid pattern in standard form with `(X, Y)` measurements, the quantum computation depth of the
signal-shifted pattern is at most that of the pattern. -/
def DepthMonotone : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (P : Pattern Q), P.Valid → NEMC P.cmds → OnlyXY P →
    qdepth (signalShift P) ≤ qdepth P

/-- **The statement of item `SIGNALSHIFT`**: DKP07 Eq. (6) and the rules `⇒_S` of §5.4, the removal
of the Z-dependencies, and BK09 Theorem 5.1. -/
def Statement : Prop :=
  ZShift.{u} ∧ Rules.{u} ∧ NoZDependency.{u} ∧ DepthMonotone.{u}

end QCertBench.SIGNALSHIFT
