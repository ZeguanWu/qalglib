import QCertBench.CPTP.Model
import QCertBench.TRACEDIST.Model

/-!
# DIAMOND: the induced trace norm, the diamond norm and the diamond distance (definitions)

Item `DIAMOND` (`items/DIAMOND/ITEM.md`), library block `diamond`. This file only defines; it states
and proves nothing. `QCertBench.DIAMOND.Statement` states the item's claims about these definitions.
Later items (`qdrift`, `dme`) build on this file, so every definition below is part of the frozen
statement.

## Sources

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, author's PDF
  (library source `TQI`; printed page = PDF page − 8):
  * §3.3.2, p. 167, Definition 3.37, (3.232): "`‖Φ‖₁ = max{‖Φ(X)‖₁ : X ∈ L(X), ‖X‖₁ ≤ 1}`", the induced
    trace norm of `Φ ∈ T(X, Y)`; "The use of the maximum, rather than the supremum, is justified
    in this context by the observation that the norm defined on `L(Y)` is continuous and the unit
    ball with respect to the norm defined on `L(X)` is compact."
  * §3.3.2, p. 170, Definition 3.43, (3.256): "`|||Φ|||₁ = ‖Φ ⊗ 1_{L(X)}‖₁`", the completely bounded trace
    norm, with the identity "on the same input space as the mapping itself".
  * §1.1.2, p. 23, (1.122), repeated in §2.2.3, p. 86: "A map `Φ ∈ T(X, Y)` is said to be
    Hermitian preserving if it holds that `Φ(H) ∈ Herm(Y)` for all `H ∈ Herm(X)`."
  * §3.3.3, p. 179, (3.306): `Φ_1, …, Φ_N` composed in a network, here a chain on one space.
* E. Campbell, arXiv:1811.08017v2 (library source `Cam18`), App. A, (A1): "`d_⋄(E, N) = ½‖E − N‖_⋄`".
* S. Kimmel et al., arXiv:1608.00281v1 (library source `KLLR17`), p. 3, (6): "`½‖E₁ − E₂‖_⋄`".

Formulas checked against rendered PDF pages on 2026-11-03 (TQI printed pp. 167, 170–174, 176–177,
179; Cam18 p. 5; KLLR17 p. 3).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Maps** are CPTP's: `T(X, Y)` is `Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ`, `Φ ⊗ 1_{L(Z)}` is CPTP's
  `tensorId Φ Z` on the index `X × Z`, channels are CPTP's `IsChannel`.
* **The trace norm** is TRACEDIST's `traceNorm`.
* **The induced trace norm** (`inducedTraceNorm`) is the supremum of `‖Φ(M)‖₁` over the trace-norm
  unit ball, as a real `sSup`. That the supremum is a maximum (TQI's "max") is the claim `Maximum`
  of the statement, not part of the definition.
* **The diamond norm** (`diamondNorm`) is TQI's `|||Φ|||₁`: the reference system is a copy of the
  input space `X`. The claim `Reference` (TQI Theorem 3.46) shows that any other reference gives at
  most this value, and exactly this value when it is at least as large as `X`.
* **The diamond distance** (`diamondDist`) is the block's, Cam18's (A1) and KLLR17's (6)
  `½‖Φ − Ψ‖_⋄`, for any two maps; the claims are about channels.
* **A chain** `Φ_N ⋯ Φ_1` (`chain`) of maps on one space applies `Φ 0` first and `Φ (N − 1)` last;
  the empty chain is the identity.
-/

namespace QCertBench.DIAMOND

open Matrix QCertBench.CPTP QCertBench.TRACEDIST

noncomputable section

universe u v

/-- **TQI Definition 3.37**, (3.232): the induced trace norm `‖Φ‖₁`, the supremum of `‖Φ(M)‖₁`
over all `M` with `‖M‖₁ ≤ 1`. -/
def inducedTraceNorm {X : Type u} {Y : Type v} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : ℝ :=
  sSup ((fun M => traceNorm (Φ M)) '' {M | traceNorm M ≤ 1})

/-- **The diamond norm** (TQI Definition 3.43, (3.256); the block; Cam18 (A2)):
`‖Φ‖_⋄ = |||Φ|||₁ = ‖Φ ⊗ 1_{L(X)}‖₁`, the reference system a copy of the input space. -/
def diamondNorm {X : Type u} {Y : Type v} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : ℝ :=
  inducedTraceNorm (tensorId Φ X)

/-- **The diamond distance** (the block; Cam18 (A1); KLLR17 (6)): `½‖Φ − Ψ‖_⋄`. -/
def diamondDist {X : Type u} {Y : Type v} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Φ Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : ℝ :=
  diamondNorm (Φ - Ψ) / 2

/-- **TQI (1.122)**: `Φ` is Hermitian preserving if `Φ(H)` is Hermitian for every Hermitian `H`. -/
def IsHermitianPreserving {X : Type u} {Y : Type v} (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : Prop :=
  ∀ H : Matrix X X ℂ, H.IsHermitian → (Φ H).IsHermitian

/-- **The chain** `Φ_N ⋯ Φ_1` of maps on one space (the block; TQI (3.306) for a chain): `Φ 0` acts
first and `Φ (N − 1)` last. The empty chain is the identity map. -/
def chain {X : Type u} : {N : ℕ} → (Fin N → (Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ)) →
    (Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ)
  | 0, _ => LinearMap.id
  | N + 1, Φ => Φ (Fin.last N) ∘ₗ chain fun i => Φ i.castSucc

end

end QCertBench.DIAMOND
