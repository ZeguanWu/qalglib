import QCertBench.TRACEDIST.Model
import QCertBench.DENSITY.Model

/-!
# QUNIONBOUND: the quantum union bound for sequential projective measurements (statement)

Item `QUNIONBOUND` (`items/QUNIONBOUND/ITEM.md`), library block `qunionbound` (family GML). This
file defines and states; it proves nothing. `QCertBench.QUNIONBOUND.Main` proves
`statement : Statement`.

## Source

J. Gao, *Quantum union bounds for sequential projective measurements*, arXiv:1410.5688v2 (library
source `Gao15`, registry key `arxiv:1410.5688`), pp. 3–9 and Appendices A–B, checked on the
rendered pages (2026-11-10).

* **The setting** (p. 3): measurements `M_i = {P_i, I − P_i}` with projectors `P_i`, performed in
  sequence on `ρ`, all with outcome `P_i`;
  `ρ_N = P_N ⋯ P_2 P_1 ρ P_1 P_2 ⋯ P_N / tr(P_N ⋯ P_2 P_1 ρ P_1 P_2 ⋯ P_N)`.
* **Theorem 1** (pp. 3–4): "Given a density operator `ρ` and projectors `P_1, P_2, … P_N` such
  that `tr(P_i ρ) = 1 − ε_i`, `i = 1, 2, … N`, then we have the following bounds: (1-a) The trace
  distance between `ρ` and `ρ_N` obeys `D(ρ, ρ_N) ≤ 2√(∑ ε_i)` where
  `D(ρ, ρ_N) = tr √((ρ − ρ_N)(ρ − ρ_N)†)`. (1-b) The probability of the occurrence of `ρ_N` obeys
  `tr(P_N ⋯ P_2 P_1 ρ P_1 P_2 ⋯ P_N) ≥ 1 − 4 · ∑ ε_i`. The equality holds if and only if all
  `ε_i`'s are equal to 0."
* The proofs (pp. 5–9, Appendices A–B) go through pure states with Lemma 1 (p. 7) and Lemma 2
  (p. 9, proof in Appendix A), and extend to mixed states by purification.

## Statement (each point is a reading choice in `ITEM.md`)

* `ρ` is a density operator on `ℂ^ι` for any finite `ι` (DENSITY's `IsDensity`); the projectors are
  matrices with `P* = P` and `P² = P` (`IsProj`); `P 0, …, P (N−1)` are Gao's `P_1, …, P_N`, in the
  order measured; `ε_i` are reals with `tr(P_i ρ) = 1 − ε_i`.
* `seqProd P = P_N ⋯ P_1`, `seqProb ρ P = tr(P_N ⋯ P_1 ρ P_1 ⋯ P_N)` (its real part; the trace is
  real), and `postState ρ P = ρ_N`, Gao's normalized post-measurement state.
* **(1-a)** is stated where `ρ_N` is defined, `seqProb ρ P > 0`, in Gao's form (`Theorem1a`, with
  TRACEDIST's `traceNorm`, the trace norm `‖·‖₁` without `½`, which is Gao's `D`) and in the
  trace-distance form of the block (`Theorem1aDist`, TRACEDIST's `traceDist = ½‖·‖₁`, bound
  `√(∑ ε_i)`).
* **(1-b)** is stated for all `ρ, P` (`Theorem1b`). Its last sentence, "The equality holds if and
  only if all `ε_i`'s are equal to 0", is asserted without proof and is not stated (rule 5).
* Lemmas 1–2 are proof steps (route lemmas), not part of the statement.
-/

namespace QCertBench.QUNIONBOUND

open Matrix QCertBench.TRACEDIST QCertBench.DENSITY

noncomputable section

/-- A projector: `P* = P` and `P² = P` (the outcome `P_i` of the measurement `{P_i, I − P_i}`). -/
def IsProj {ι : Type} [Fintype ι] (P : Matrix ι ι ℂ) : Prop :=
  Pᴴ = P ∧ P * P = P

/-- `P_N ⋯ P_2 P_1`: `P 0` (Gao's `P_1`) is measured first and stands on the right. -/
def seqProd {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (P : Fin N → Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (List.ofFn fun j : Fin N => P (Fin.rev j)).prod

/-- `P_N ⋯ P_1 ρ P_1 ⋯ P_N`. -/
def seqOut {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (ρ : Matrix ι ι ℂ)
    (P : Fin N → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  seqProd P * ρ * (seqProd P)ᴴ

/-- **(1-b)'s probability** `tr(P_N ⋯ P_1 ρ P_1 ⋯ P_N)`, the probability that all `N` measurements
give their `P_i` outcome (the trace is real; this is its real part). -/
def seqProb {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (ρ : Matrix ι ι ℂ)
    (P : Fin N → Matrix ι ι ℂ) : ℝ :=
  (trace (seqOut ρ P)).re

/-- **Gao's `ρ_N`** (p. 3): `P_N ⋯ P_1 ρ P_1 ⋯ P_N / tr(P_N ⋯ P_1 ρ P_1 ⋯ P_N)`. -/
def postState {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (ρ : Matrix ι ι ℂ)
    (P : Fin N → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (trace (seqOut ρ P))⁻¹ • seqOut ρ P

/-- **Gao Theorem 1 (1-a)**, in Gao's trace norm `D(ρ, ρ_N) = ‖ρ − ρ_N‖₁` (no `½`), where `ρ_N`
is defined: `D(ρ, ρ_N) ≤ 2√(∑ ε_i)`. -/
def Theorem1a : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (ρ : Matrix ι ι ℂ)
    (P : Fin N → Matrix ι ι ℂ) (ε : Fin N → ℝ),
    IsDensity ρ → (∀ i, IsProj (P i)) → (∀ i, trace (P i * ρ) = 1 - (ε i : ℂ)) →
    0 < seqProb ρ P →
    traceNorm (ρ - postState ρ P) ≤ 2 * √(∑ i, ε i)

/-- **(1-a) in the trace distance** `½‖ρ − ρ_N‖₁` (the block's form): at most `√(∑ ε_i)`. -/
def Theorem1aDist : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (ρ : Matrix ι ι ℂ)
    (P : Fin N → Matrix ι ι ℂ) (ε : Fin N → ℝ),
    IsDensity ρ → (∀ i, IsProj (P i)) → (∀ i, trace (P i * ρ) = 1 - (ε i : ℂ)) →
    0 < seqProb ρ P →
    traceDist ρ (postState ρ P) ≤ √(∑ i, ε i)

/-- **Gao Theorem 1 (1-b)**: `tr(P_N ⋯ P_1 ρ P_1 ⋯ P_N) ≥ 1 − 4 ∑ ε_i`. -/
def Theorem1b : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (ρ : Matrix ι ι ℂ)
    (P : Fin N → Matrix ι ι ℂ) (ε : Fin N → ℝ),
    IsDensity ρ → (∀ i, IsProj (P i)) → (∀ i, trace (P i * ρ) = 1 - (ε i : ℂ)) →
    1 - 4 * ∑ i, ε i ≤ seqProb ρ P

/-- The statement of item `QUNIONBOUND`: Gao Theorem 1, (1-a) in both forms and (1-b). -/
def Statement : Prop :=
  Theorem1a ∧ Theorem1aDist ∧ Theorem1b

end

end QCertBench.QUNIONBOUND
