import QCertBench.LOCC.Defs

/-!
# LOCC: Nielsen's majorization theorem (statement)

Item `LOCC` (`items/LOCC/ITEM.md`), library block `locc` (family MBRES). The definitions are in
`QCertBench.LOCC.Defs`; this file states the item's claims and proves nothing. `QCertBench.LOCC.Main` proves
`statement : Statement`.

## Source

NC (10th anniversary edition) §12.5.1, book pp. 573–577 (PDF pp. 601–605), checked on rendered pages (2026-11-13):
Proposition 12.11 (p. 574), Theorem 12.13 (p. 575), Proposition 12.14 (pp. 575–576) and Theorem 12.15 (pp. 576–577),
with their proofs. Theorem 12.12 (Birkhoff's theorem, stated in NC without proof) is Mathlib's
`doublyStochastic_eq_convexHull_permMatrix`, used in the proof and not restated.

## What is stated (reading choices R1–R9 in `ITEM.md`)

* `Proposition11`: `x ≺ y` iff `x = Σ_j p_j P_j y` for a probability distribution `p_j` and permutation matrices `P_j`.
* `Theorem13`: for Hermitian `H`, `K`: `H ≺ K` iff `H = Σ_j p_j U_j K U_j†` for a probability distribution `p_j` and
  unitaries `U_j`.
* `Theorem15`: if `|ψ⟩` can be transformed to `|φ⟩` by LOCC, then `λ_ψ ≺ λ_φ`; for every deterministic LOCC protocol
  (R5), by NC's step (12.160)–(12.163) applied at every measurement of Alice's (route change R7, owner look).
* `Theorem15Converse`: if `λ_ψ ≺ λ_φ` and `ρ_ψ` is invertible (NC's assumption in the proof; the general case is
  Exercise 12.20, not claimed, MBR-7), then `|ψ⟩` can be transformed to `|φ⟩` by LOCC, indeed by a protocol of
  Proposition 12.14's form.
* `Proposition14`: for invertible `ρ_ψ`, every LOCC transformation of `|ψ⟩` into `|φ⟩` can be done by a protocol of
  Proposition 12.14's form (a corollary of the two directions of Theorem 12.15).

Not stated (R1): Proposition 12.14 for singular `ρ_ψ` (NC's proof is a sketch with an unexplained "small caveat"), the
converse of Theorem 12.15 for singular `ρ_ψ` (Exercise 12.20), and the block's consequences (entanglement entropy and
Schmidt rank do not increase; multipartite protocols seen as bipartite ones), which are not claims of NC and are left to
the MBRES items that use them.
-/

namespace QCertBench.LOCC

open Matrix

universe u v

/-- **NC Proposition 12.11** (p. 574): `x ≺ y` if and only if `x = Σ_j p_j P_j y` for some probability distribution
`p_j` and permutation matrices `P_j`. -/
def Proposition11 : Prop :=
  ∀ (d : ℕ) (x y : Fin d → ℝ), Majorized x y ↔
    ∃ (k : ℕ) (p : Fin k → ℝ) (σ : Fin k → Equiv.Perm (Fin d)),
      (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧ x = ∑ j, p j • ((σ j).permMatrix ℝ *ᵥ y)

/-- **NC Theorem 12.13** (p. 575): for Hermitian operators `H`, `K`, `H ≺ K` if and only if there is a probability
distribution `p_j` and unitary matrices `U_j` such that `H = Σ_j p_j U_j K U_j†` (12.156). -/
def Theorem13 : Prop :=
  ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (H K : Matrix ι ι ℂ), H.IsHermitian → K.IsHermitian →
    (HMajorized H K ↔
      ∃ (k : ℕ) (p : Fin k → ℝ) (U : Fin k → Matrix ι ι ℂ),
        (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧ (∀ j, U j ∈ unitaryGroup ι ℂ) ∧
          H = ∑ j, (p j : ℂ) • (U j * K * (U j)ᴴ))

/-- **NC Theorem 12.15, "only if"** (pp. 576–577): if the bipartite pure state `|ψ⟩` can be transformed to the pure
state `|φ⟩` by LOCC, then `λ_ψ ≺ λ_φ`. -/
def Theorem15 : Prop :=
  ∀ (ιA : Type u) (ιB : Type v) [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (ψ φ : ιA × ιB → ℂ), IsState ψ → IsState φ →
      LOCCTransforms ψ φ → HMajorized (reducedA ψ) (reducedA φ)

/-- **NC Theorem 12.15, "if"** (p. 577), under the proof's assumption that `ρ_ψ` is invertible: if `λ_ψ ≺ λ_φ`, then
`|ψ⟩` can be transformed to `|φ⟩` by LOCC, by a protocol of Proposition 12.14's form (Alice measures
`M_j = √(p_j ρ_φ) U_j† ρ_ψ^{-1/2}` (12.164), Bob applies a unitary). -/
def Theorem15Converse : Prop :=
  ∀ (ιA : Type u) (ιB : Type v) [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (ψ φ : ιA × ιB → ℂ), IsState ψ → IsState φ →
      HMajorized (reducedA ψ) (reducedA φ) → IsUnit (reducedA ψ) →
        LOCCTransforms ψ φ ∧ OneWayTransforms ψ φ

/-- **NC Proposition 12.14** for invertible `ρ_ψ`: if `|ψ⟩` can be transformed to `|φ⟩` by LOCC, the transformation
can be achieved by Alice performing a single measurement `{M_j}`, sending `j` to Bob, who performs a unitary `U_j`. -/
def Proposition14 : Prop :=
  ∀ (ιA : Type u) (ιB : Type v) [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (ψ φ : ιA × ιB → ℂ), IsState ψ → IsState φ → IsUnit (reducedA ψ) →
      LOCCTransforms ψ φ → OneWayTransforms ψ φ

/-- **The statement of item `LOCC`**. -/
def Statement : Prop :=
  Proposition11 ∧ Theorem13.{u} ∧ Theorem15.{u, v} ∧ Theorem15Converse.{u, v} ∧ Proposition14.{u, v}

end QCertBench.LOCC
