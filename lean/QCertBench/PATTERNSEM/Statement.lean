import QCertBench.PATTERNSEM.Model

/-!
# PATTERNSEM: the meaning of a measurement pattern (statement)

Item `PATTERNSEM` (`items/PATTERNSEM/ITEM.md`), library block `patternsem`. The definitions are in
`QCertBench.PATTERNSEM.Model`, whose header records the model. This file states; it proves
nothing. `QCertBench.PATTERNSEM.Main` proves `statement : Statement`.

## What is stated

The block is mostly a definition (D): the run of a pattern, its branch maps, the realized map and
the notions of determinism, all in `Model.lean`. The sources prove two results about them, and
these are the claims:

* `Channel` (DKP07 Proposition 5 with its proof, pp. 10–11; DK06 §II; BKMP07 p. 4): for a valid
  pattern (item `PATTERN`'s `Valid`), `Σ_𝐬 A_𝐬† A_𝐬 = I`, so the realized map
  `ρ ↦ Σ_𝐬 A_𝐬 ρ A_𝐬†` is given in Kraus form by the branch maps and is completely positive and
  trace preserving (item `CPTP`'s `IsChannel`). DKP07's proof goes through standardization; the
  identity is proved here command by command (issue MC-2).
* `UnitaryEmbedding` (DKP07 Proposition 7 with its proof, p. 11; DK06 Lemma 1 with its proof):
  if all branch maps of a valid pattern are equal, then `A = 2^{m/2} A_𝐬` (`m = |V ∖ O|`) is an
  isometry, `A†A = I`, and the pattern realizes `ρ ↦ A ρ A†`.
* `UnitaryEmbeddingUpToPhase`: the same for BKMP07's notion, branch maps equal up to a global
  phase (issue MC-1). The printed proof uses only `A_𝐬† A_𝐬` and `A_𝐬 ρ A_𝐬†`, which do not see
  the phase.

Not stated (rule 5; see `ITEM.md`): what the sources assert without proof, such as the equivalence
of the two readings of "deterministic" in Definition 6 (MC-2), that the run is always defined
"because of condition (D)" (DKP07 p. 9), BKMP07's correction equations (p. 4) and its
Proposition 1. Where these are proved, they are lemmas of the proof modules, not claims.
-/

namespace QCertBench.PATTERNSEM

open Matrix QCertBench.VREG QCertBench.PATTERN QCertBench.CPTP

universe u c

/-- **Proposition 5** (DKP07 pp. 10–11: "Each pattern realizes a completely positive trace
preserving map"; the proof: "`Σ_𝐬 A_𝐬† A_𝐬 = … = I` … Therefore the map `T(ρ) := Σ_𝐬 A_𝐬(ρ) A_𝐬†`
is a trace-preserving completely-positive map (cptp-map), explicitly given as a Kraus
decomposition"; DK06 §II; BKMP07 p. 4). For every valid pattern (item `PATTERN`'s `Valid`: on its
computation space, definite, fresh preparations), the branch maps satisfy `Σ_𝐬 A_𝐬† A_𝐬 = I`, they
are a Kraus representation of the realized map, and the realized map is a channel (item `CPTP`'s
`IsChannel`, complete positivity tested on ancilla types in the universe `c`). -/
def Channel : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (P : Pattern Q), P.Valid →
    ∑ s, (branchMat P s)ᴴ * branchMat P s = 1 ∧
    IsKrausRep (realize P) (branchMat P) (branchMat P) ∧
    IsChannel.{c} (realize P)

/-- **Proposition 7** (DKP07 p. 11: "If a pattern is strongly deterministic, then it realizes a
unitary embedding"; the proof: "Define `A` to be `2^{n/2} A_𝐬`, then `A` must be a unitary
embedding, because `A† A = I`", with `n` the number of measurements, `|V ∖ O|`; DK06 Lemma 1:
"Strongly deterministic patterns realize unitary embedding maps", with `T(ρ) = A ρ A†`). For a valid
pattern whose branch maps are all equal, and every branch `𝐬`, `A = 2^{m/2} A_𝐬` with `m = |V ∖ O|`
(written `√2^m`) is an isometry (item `CPTP`'s `IsIsometry`: `A† A = I`), and the realized map is
`ρ ↦ A ρ A†`. -/
def UnitaryEmbedding : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (P : Pattern Q), P.Valid → StronglyDeterministic P →
    ∀ s : Outcomes P,
      IsIsometry (((Real.sqrt 2 ^ (P.V \ P.O).card : ℝ) : ℂ) • branchMat P s) ∧
      ∀ ρ, realize P ρ =
        (((Real.sqrt 2 ^ (P.V \ P.O).card : ℝ) : ℂ) • branchMat P s) * ρ *
          (((Real.sqrt 2 ^ (P.V \ P.O).card : ℝ) : ℂ) • branchMat P s)ᴴ

/-- **Proposition 7 for strong determinism up to a global phase** (BKMP07 p. 5, the notion the
MBQC items use, issue MC-1; the proof of DKP07 Proposition 7 and DK06 Lemma 1, which uses only
`A_𝐬† A_𝐬` and `A_𝐬 ρ A_𝐬†`). For a valid pattern whose branch maps are equal up to global phases,
and every branch `𝐬`, `A = 2^{m/2} A_𝐬` is an isometry and the realized map is `ρ ↦ A ρ A†`. -/
def UnitaryEmbeddingUpToPhase : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (P : Pattern Q), P.Valid → StronglyDeterministicUpToPhase P →
    ∀ s : Outcomes P,
      IsIsometry (((Real.sqrt 2 ^ (P.V \ P.O).card : ℝ) : ℂ) • branchMat P s) ∧
      ∀ ρ, realize P ρ =
        (((Real.sqrt 2 ^ (P.V \ P.O).card : ℝ) : ℂ) • branchMat P s) * ρ *
          (((Real.sqrt 2 ^ (P.V \ P.O).card : ℝ) : ℂ) • branchMat P s)ᴴ

/-- The statement of item `PATTERNSEM`, for qubit names in the universe `u` and complete
positivity tested in the universe `c`. -/
def Statement : Prop :=
  Channel.{u, c} ∧ UnitaryEmbedding.{u} ∧ UnitaryEmbeddingUpToPhase.{u}

end QCertBench.PATTERNSEM
