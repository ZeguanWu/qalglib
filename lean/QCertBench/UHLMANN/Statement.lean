import QCertBench.FIDELITY.Model
import QCertBench.DENSITY.Model

/-!
# UHLMANN: Uhlmann's theorem (statement)

Item `UHLMANN` (`items/UHLMANN/ITEM.md`), library block `uhlmann`, a target of the family `DIST`.
This file states; it proves nothing and defines no new object. `QCertBench.UHLMANN.Main` states
`statement : Statement`, which step 3 proves.

## The block and the sources

The block: "`F(ρ,σ) = max |⟨ψ|φ⟩|` over purifications `|ψ⟩` of `ρ` and `|φ⟩` of `σ` on a common
reference system, and the maximum is attained."

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, author's PDF
  (library source `TQI`), §3.2.2, p. 151, **Theorem 3.22** (Uhlmann's theorem): "Let `X` and `Y`
  be complex Euclidean spaces, let `P, Q ∈ Pos(X)` be positive semidefinite operators having rank
  at most `dim(Y)`, and let `u ∈ X ⊗ Y` satisfy `Tr_Y(uu*) = P`. It holds that
  (3.145) `F(P, Q) = max{|⟨u, v⟩| : v ∈ X ⊗ Y, Tr_Y(vv*) = Q}`." Proved on p. 152 from Lemma 3.21
  (`F(AA*, BB*) = ‖A*B‖₁` for `A, B ∈ L(Y, X)`), Theorem 2.12 and the trace norm as a maximum over
  unitaries.
* M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, 10th Anniversary
  Edition, Cambridge University Press, 2010 (library source `NC`), §9.2.2, p. 410, **Theorem 9.4**
  (Uhlmann's theorem): "Suppose `ρ` and `σ` are states of a quantum system `Q`. Introduce a second
  quantum system `R` which is a copy of `Q`. Then (9.62) `F(ρ, σ) = max_{|ψ⟩,|φ⟩} |⟨ψ|φ⟩|`, where
  the maximization is over all purifications `|ψ⟩` of `ρ` and `|φ⟩` of `σ` into `RQ`."

Formulas checked against rendered PDF pages (TQI printed pp. 151–152; NC pp. 410–411) on
2026-11-09.

## What is stated

* `Uhlmann`: TQI Theorem 3.22 as printed. One purification `u` of `P` is fixed, and the maximum
  runs over the purifications `v` of `Q` on the same reference register.
* `Purifications`: the block's form. Both purifications vary over one common reference register,
  of any size on which both operators have purifications.
* `CopyReference`: NC Theorem 9.4. The reference register `R` is a copy of the system (`n = m`),
  and `ρ`, `σ` are states.

"Max" is read as two claims each time: no purification pair exceeds `F`, and some pair attains it.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Fidelity.** FIDELITY's `fidelity` (frozen): the root fidelity `F(P, Q) = ‖√P √Q‖₁` of TQI
  (3.64), equal to NC's (9.53) by FIDELITY's claim `Forms`. It is `F`, not `F²`; Uhlmann's formula
  is `F = |⟨u, v⟩|`, not its square.
* **Systems and purifications.** DENSITY's model (frozen): the system is CIRCUIT's `m`-qubit
  register, the reference register is `n` qubits (`dim Y = 2^n`) placed after it, and
  `IsPurification P u` is TQI Definition 2.9, `Tr_Y(uu*) = P` (DENSITY's `trB`). NC's order `RQ`
  (reference first) is the mirror image; swapping the registers is a unitary and leaves `|⟨ψ|φ⟩|`
  unchanged. Reference systems whose dimension is not a power of two are not covered, as in
  DENSITY.
* **Domain.** TQI's: positive semidefinite `P`, `Q` (Mathlib's `Matrix.PosSemidef`), not only
  states, with TQI's two rank conditions `rank ≤ dim Y = 2^n` (Mathlib's `Matrix.rank`). The
  vectors `u`, `v` need not be unit vectors, as in TQI; for states they are unit vectors (DENSITY's
  `Purification`). `CopyReference` takes NC's states (DENSITY's `IsDensity`).
* **Inner product.** Mathlib's `⟪u, v⟫_ℂ = ∑_z conj(u_z) v_z` on `EuclideanSpace`, TQI's `u*v` and
  NC's `⟨ψ|φ⟩`; its absolute value is `‖⟪u, v⟫_ℂ‖`.
-/

namespace QCertBench.UHLMANN

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.FIDELITY
open scoped InnerProductSpace ComplexOrder

/-- **Uhlmann's theorem, TQI Theorem 3.22** (3.145). For positive semidefinite `P`, `Q` on `m`
qubits with rank at most `2^n` (the dimension of an `n`-qubit reference register `Y`), and a fixed
purification `u` of `P` on `m + n` qubits (`Tr_Y(uu*) = P`):
* every purification `v` of `Q` on the same registers has `|⟨u, v⟩| ≤ F(P, Q)`;
* some purification `v` of `Q` has `|⟨u, v⟩| = F(P, Q)`.
Together: `F(P, Q) = max{|⟨u, v⟩| : v ∈ X ⊗ Y, Tr_Y(vv*) = Q}`. -/
def Uhlmann : Prop :=
  ∀ (m n : ℕ) (P Q : Op m), P.PosSemidef → Q.PosSemidef → P.rank ≤ 2 ^ n → Q.rank ≤ 2 ^ n →
    ∀ u : State (m + n), IsPurification P u →
      (∀ v : State (m + n), IsPurification Q v → ‖⟪u, v⟫_ℂ‖ ≤ fidelity P Q) ∧
      (∃ v : State (m + n), IsPurification Q v ∧ ‖⟪u, v⟫_ℂ‖ = fidelity P Q)

/-- **The block's form**: `F(P, Q) = max |⟨u|v⟩|` over purifications `u` of `P` and `v` of `Q` on a
common reference register, and the maximum is attained. The register has `n` qubits, any `n`
with TQI's rank conditions `rank P, rank Q ≤ 2^n` (TQI Theorem 2.10: exactly the `n` for which
both have purifications there). `P`, `Q` are positive semidefinite, states included. -/
def Purifications : Prop :=
  ∀ (m n : ℕ) (P Q : Op m), P.PosSemidef → Q.PosSemidef → P.rank ≤ 2 ^ n → Q.rank ≤ 2 ^ n →
    (∀ u v : State (m + n), IsPurification P u → IsPurification Q v →
      ‖⟪u, v⟫_ℂ‖ ≤ fidelity P Q) ∧
    (∃ u v : State (m + n), IsPurification P u ∧ IsPurification Q v ∧
      ‖⟪u, v⟫_ℂ‖ = fidelity P Q)

/-- **Uhlmann's theorem, NC Theorem 9.4** (9.62). For states `ρ`, `σ` of an `m`-qubit system `Q`
and a reference system `R` that is a copy of `Q` (`m` qubits): every pair of purifications
`ψ` of `ρ` and `φ` of `σ` into the joined system has `|⟨ψ|φ⟩| ≤ F(ρ, σ)`, and some pair attains
it. -/
def CopyReference : Prop :=
  ∀ (m : ℕ) (ρ σ : Op m), IsDensity ρ → IsDensity σ →
    (∀ ψ φ : State (m + m), IsPurification ρ ψ → IsPurification σ φ →
      ‖⟪ψ, φ⟫_ℂ‖ ≤ fidelity ρ σ) ∧
    (∃ ψ φ : State (m + m), IsPurification ρ ψ ∧ IsPurification σ φ ∧
      ‖⟪ψ, φ⟫_ℂ‖ = fidelity ρ σ)

/-- The statement of item `UHLMANN`: Uhlmann's theorem in TQI's form (one purification fixed),
the block's form (both vary on a common reference register) and NC's form (the reference is a
copy of the system). -/
def Statement : Prop :=
  Uhlmann ∧ Purifications ∧ CopyReference

end QCertBench.UHLMANN
