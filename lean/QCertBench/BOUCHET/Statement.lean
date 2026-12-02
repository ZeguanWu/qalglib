import QCertBench.BOUCHET.Model

/-!
# BOUCHET: the statement (VDD04b Eqs. (2)–(5), HDERVB06 Eqs. (62)–(64), the binary picture)

Frozen statement of item `BOUCHET` (`items/BOUCHET/ITEM.md`), library block `bouchet`. The definitions
are in `QCertBench.BOUCHET.Model`, also frozen.

**Sources.** VDD04b (arXiv:quant-ph/0405023v2) pp. 1–3; HDERVB06 (arXiv:quant-ph/0602096v1) §2.2.4,
pp. 25–26.

**Claims** (all about binary matrices; scope agreed with the coordinating session):
* `LocalSymplectic`: HDERVB06 Eqs. (62)–(63) and VDD04b p. 2: for diagonal blocks, `Q` is
  nonsingular iff `QᵀPQ = P` iff `AD + BC = I` iff every `Q⁽ⁱ⁾` is invertible. Asserted in the
  sources; proved here because the reduction uses it (rule 4).
* `GenEquiv`: VDD04b (2) ⇔ (3) for graph generator matrices: for `Q` with (5), there is an
  invertible `R` with `QSR = S'` iff `SᵀQᵀPS' = 0`. Proved by a local route (R5), not the source's
  symplectic-complement argument.
* `SystemForm`: (3) ⇔ (4) entrywise, and ⇔ HDERVB06 Eq. (64) after renaming the blocks: VDD04b's
  `(A, B, C, D)` are HDERVB06's `(D, C, B, A)`; and HDERVB06 Eq. (61)'s matrix
  `(X'|Z')PQ(X|Z)ᵀ` for `(X|Z) = (I|Γ)` is the left side of (64).
* `Reduction`: there is a binary local Clifford `Q` (Eq. (5)) and an invertible `R` with `QSR = S'`
  iff the system (4)–(5) has a solution.
* `SolutionSpace`: the solution set `𝒱` of (4) is a subspace of `𝔽₂^{4n}` with `|𝒱| = 2^{dim 𝒱}`, so
  `dim 𝒱 ≤ 4` leaves at most 16 candidates.

**Not claimed:** the link to states ("`|G⟩, |G'⟩` are LC-equivalent iff `𝒞_{QS} = 𝒞_{S'}` for some
`Q ∈ C^l`"), which rests on VDD04 Eq. (1) and the cited Clifford–symplectic correspondence (GS-4);
HDERVB06's general chain (59)–(61) for arbitrary stabilizers ("straightforward to prove"); the
`O(n⁴)` bounds; Bouchet's Lemma 1, which is false as printed (`Sanity.lean`).
-/

namespace QCertBench.BOUCHET

open Matrix

universe u

/-- **HDERVB06 Eqs. (62)–(63), VDD04b p. 2.** For `Q = [[A, B], [C, D]]` with diagonal blocks over
`𝔽₂`: `Q` is nonsingular iff `QᵀPQ = P` iff `AD + BC = I` (Eq. (5)) iff every `2 × 2` factor
`Q⁽ⁱ⁾ = [[aᵢ, bᵢ], [cᵢ, dᵢ]]` is invertible. -/
def LocalSymplectic : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (a b c d : V → ZMod 2),
    (IsUnit (qMat a b c d) ↔ (qMat a b c d)ᵀ * pMat V * qMat a b c d = pMat V) ∧
    ((qMat a b c d)ᵀ * pMat V * qMat a b c d = pMat V ↔ Constraint a b c d) ∧
    (Constraint a b c d ↔ ∀ i, IsUnit (qFactor a b c d i))

/-- **VDD04b (2) ⇔ (3).** For graphs `G, G'` with adjacency matrices `θ, θ'`, generator matrices
`S = [θ; I]`, `S' = [θ'; I]`, and a binary local Clifford `Q` (Eq. (5)): `QSR = S'` for some
invertible `R` iff `SᵀQᵀPS' = 0`. -/
def GenEquiv : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (a b c d : V → ZMod 2),
    Constraint a b c d →
      ((∃ R : Matrix V V (ZMod 2), IsUnit R ∧
          qMat a b c d * genMat (G.adjMatrix (ZMod 2)) * R = genMat (G'.adjMatrix (ZMod 2))) ↔
        (genMat (G.adjMatrix (ZMod 2)))ᵀ * (qMat a b c d)ᵀ * pMat V *
          genMat (G'.adjMatrix (ZMod 2)) = 0)

/-- **VDD04b (3) ⇔ (4), HDERVB06 (61) and (64).** `SᵀQᵀPS' = 0` iff the system (4) holds, iff
HDERVB06's Eq. (64) `Γ'BΓ + DΓ + Γ'A + C = 0` holds for `Γ = θ`, `Γ' = θ'` and HDERVB06's blocks
`(A, B, C, D) = (diag d, diag c, diag b, diag a)`; and HDERVB06 Eq. (61)'s matrix
`(X'|Z')PQ(X|Z)ᵀ` with `(X|Z) = (I|Γ)`, `(X'|Z') = (I|Γ')` and `Q = [[diag d, diag c], [diag b, diag a]]`
is the left side of (64). -/
def SystemForm : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (a b c d : V → ZMod 2),
    ((genMat (G.adjMatrix (ZMod 2)))ᵀ * (qMat a b c d)ᵀ * pMat V *
        genMat (G'.adjMatrix (ZMod 2)) = 0 ↔
      Eq4 (G.adjMatrix (ZMod 2)) (G'.adjMatrix (ZMod 2)) a b c d) ∧
    (Eq4 (G.adjMatrix (ZMod 2)) (G'.adjMatrix (ZMod 2)) a b c d ↔
      G'.adjMatrix (ZMod 2) * diagonal c * G.adjMatrix (ZMod 2) + diagonal a * G.adjMatrix (ZMod 2) +
        G'.adjMatrix (ZMod 2) * diagonal d + diagonal b = 0) ∧
    hdGen (G'.adjMatrix (ZMod 2)) * pMat V * qMat d c b a * (hdGen (G.adjMatrix (ZMod 2)))ᵀ =
      G'.adjMatrix (ZMod 2) * diagonal c * G.adjMatrix (ZMod 2) + diagonal a * G.adjMatrix (ZMod 2) +
        G'.adjMatrix (ZMod 2) * diagonal d + diagonal b

/-- **The reduction** (VDD04b pp. 2; HDERVB06 p. 25): a binary local Clifford `Q` (Eq. (5)) and an
invertible `R` with `QSR = S'` exist iff the linear system (4) with the constraints (5) has a
solution. -/
def Reduction : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj],
    (∃ a b c d : V → ZMod 2, Constraint a b c d ∧ ∃ R : Matrix V V (ZMod 2), IsUnit R ∧
        qMat a b c d * genMat (G.adjMatrix (ZMod 2)) * R = genMat (G'.adjMatrix (ZMod 2))) ↔
      ∃ a b c d : V → ZMod 2,
        Eq4 (G.adjMatrix (ZMod 2)) (G'.adjMatrix (ZMod 2)) a b c d ∧ Constraint a b c d

/-- **The solution space** (VDD04b p. 2; HDERVB06 p. 25): `𝒱` is a linear subspace of `𝔽₂^{4n}`,
`|𝒱| = 2^{dim 𝒱}`, and `dim 𝒱 ≤ 4` gives `|𝒱| ≤ 16`. -/
def SolutionSpace : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G G' : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G'.Adj],
    ∃ W : Submodule (ZMod 2) (Unk V),
      (W : Set (Unk V)) = solSet (G.adjMatrix (ZMod 2)) (G'.adjMatrix (ZMod 2)) ∧
      Nat.card W = 2 ^ Module.finrank (ZMod 2) W ∧
      (Module.finrank (ZMod 2) W ≤ 4 → Nat.card W ≤ 16)

/-- The statement of item `BOUCHET`. -/
def Statement : Prop :=
  LocalSymplectic.{u} ∧ GenEquiv.{u} ∧ SystemForm.{u} ∧ Reduction.{u} ∧ SolutionSpace.{u}

end QCertBench.BOUCHET
