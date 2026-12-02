import QCertBench.TRACEDIST.Model

/-!
# HELSTROM: measurements, success probability and tensor powers (definitions)

Item `HELSTROM` (`items/HELSTROM/ITEM.md`), library block `helstrom`. This file only defines; it
states and proves nothing. `QCertBench.HELSTROM.Statement` states the item's claims about these
definitions. Later items (`dmelower`, `advpos`, `advgen`, `outcome`, …) can build on this file, so
every definition below is part of the frozen statement.

## Sources

J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, author's PDF
(library source `TQI`; printed page = PDF page − 8):
* §1.1.1, p. 6, (1.24): tensor products of complex Euclidean spaces are `ℂ^{Σ₁ × ⋯ × Σ_n}`;
  §1.1.2, p. 13, (1.69): the entries of `A₁ ⊗ ⋯ ⊗ A_n` are products of entries.
* §1.1.2, p. 15, (1.81): the inner product `⟨A, B⟩ = Tr(A*B)` on `L(X, Y)`.
* §1.1.2, p. 18, item 6: "A positive semidefinite operator `Π ∈ Pos(X)` is said to be a projection
  operator if, in addition to being positive semidefinite, it satisfies the equation `Π² = Π`."
* §2.3.1, p. 101, Definition 2.34: "A measurement is a function of the form `μ : Σ → Pos(X)`, for
  some choice of an alphabet `Σ` and a complex Euclidean space `X`, satisfying the constraint
  `∑_{a∈Σ} μ(a) = 1_X`"; (2.201): the outcome `a` has probability `p(a) = ⟨μ(a), ρ⟩`.
* §2.3.1, p. 107: "A measurement `μ : Σ → Pos(X)` is said to be a projective measurement if each
  of its measurement operators is a projection".
* §3.1.1, p. 127, Scenario 3.2: `Y = 0` with probability `λ`, then `X` is in the state `ρ₀`; `Y = 1`
  with probability `1 − λ`, then `X` is in the state `ρ₁`; Bob must determine `Y` "by means of a
  measurement of `X`". Theorem 3.4's left-hand side is `λ⟨μ(0), ρ₀⟩ + (1 − λ)⟨μ(1), ρ₁⟩`, and
  (3.20) gives its optimum as the probability that Bob is correct.

Formulas checked against rendered PDF pages on 2026-10-31.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Measurements** (`IsMeasurement`) are TQI Definition 2.34 with `X = ℂ^ι`, any finite index `ι`,
  and any finite alphabet `α`: positive semidefinite matrices (DENSITY's convention for `Pos`,
  Mathlib's `Matrix.PosSemidef`) that sum to the identity. It is a predicate, not a type. These are
  not CIRCUIT's `measProj`, which are projectors on wires of a register; `Sanity.lean` shows that
  those are a special case.
* **Projective measurements** (`IsProjective`) are measurements whose operators satisfy `Π² = Π`.
* **The inner product** (`hsInner`) is TQI (1.81), `Tr(A*B)`, linear in the second argument.
* **Outcome probabilities** (`outcomeProb`) are TQI (2.201), `p(a) = ⟨μ(a), ρ⟩`, as a real number
  (the real part; the claim `Probabilities` shows the inner product is real and `p` is a
  probability vector).
* **The success probability** (`successProb`) is the left-hand side of TQI (3.11), for the alphabet
  `{0, 1} = Fin 2`, with priors `λ` and `1 − λ`.
* **Tensor powers** (`tensorPower`) use Mathlib's Kronecker product, as CIRCUIT and DENSITY do for
  tensor products of two systems: `ρ^{⊗(n+1)} = ρ ⊗ ρ^{⊗n}`, reindexed from `ι × (Fin n → ι)` to
  `Fin (n + 1) → ι` by `Fin.consEquiv`, with the first copy first, and `ρ^{⊗0} = 1` on the one-point
  index `Fin 0 → ι`. For `ι = Fin 2`, the index `Fin n → Fin 2` is CIRCUIT's `Qubits n`. The claim
  `TensorPowers` gives the entries.
-/

namespace QCertBench.HELSTROM

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

/-- **TQI Definition 2.34** on `ℂ^ι`, with outcomes `α`: `μ : α → Pos(ℂ^ι)` with
`∑_a μ(a) = 1`. -/
def IsMeasurement {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : α → Matrix ι ι ℂ) : Prop :=
  (∀ a, (μ a).PosSemidef) ∧ ∑ a, μ a = 1

/-- **TQI §2.3.1, p. 107**: a measurement each of whose operators is a projection (`Π² = Π`, TQI
§1.1.2, p. 18). -/
def IsProjective {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : α → Matrix ι ι ℂ) : Prop :=
  IsMeasurement μ ∧ ∀ a, μ a * μ a = μ a

/-- **TQI (1.81)**: the inner product `⟨A, B⟩ = Tr(A*B)` of operators. -/
def hsInner {m n : Type*} [Fintype n] [Fintype m] (A B : Matrix m n ℂ) : ℂ :=
  trace (Aᴴ * B)

/-- **TQI (2.201)**: the probability `p(a) = ⟨μ(a), ρ⟩` of outcome `a` when `μ` is performed on the
state `ρ` (real part; it is real by the claim `Probabilities`). -/
def outcomeProb {ι α : Type*} [Fintype ι] (μ : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (a : α) : ℝ :=
  (hsInner (μ a) ρ).re

/-- **TQI Scenario 3.2 and (3.11)**: the probability that the outcome of `μ : {0, 1} → Pos(X)` is
the bit `Y`, where `Y = 0` with probability `lam` and the state is then `ρ₀`, and `Y = 1` with
probability `1 − lam` and the state is then `ρ₁`:
`λ⟨μ(0), ρ₀⟩ + (1 − λ)⟨μ(1), ρ₁⟩`. -/
def successProb {ι : Type*} [Fintype ι] (lam : ℝ) (μ : Fin 2 → Matrix ι ι ℂ)
    (ρ₀ ρ₁ : Matrix ι ι ℂ) : ℝ :=
  lam * outcomeProb μ ρ₀ 0 + (1 - lam) * outcomeProb μ ρ₁ 1

/-- **The `n`-fold tensor power** `ρ^{⊗n}` on `ℂ^{ι^n}`, with Mathlib's Kronecker product:
`ρ^{⊗0} = 1` and `ρ^{⊗(n+1)} = ρ ⊗ ρ^{⊗n}`, the first copy being the first coordinate of the index
`Fin (n + 1) → ι`. -/
def tensorPower {ι : Type*} [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    (n : ℕ) → Matrix (Fin n → ι) (Fin n → ι) ℂ
  | 0 => 1
  | n + 1 =>
    reindex (Fin.consEquiv fun _ => ι) (Fin.consEquiv fun _ => ι) (ρ ⊗ₖ tensorPower ρ n)

end

end QCertBench.HELSTROM
