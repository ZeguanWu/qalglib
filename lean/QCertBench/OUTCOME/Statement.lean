import QCertBench.OUTCOME.Model

/-!
# OUTCOME: close states give close measurement statistics (statement)

Item `OUTCOME` (`items/OUTCOME/ITEM.md`), library block `outcome`. The definition `tvDist` is in
`QCertBench.OUTCOME.Model`; the others come from `HELSTROM`, `TRACEDIST` and `DENSITY`. This file
states; it proves nothing. `QCertBench.OUTCOME.Main` states `statement : Statement`.

## What is stated

The block: "For any measurement, the outcome distributions `p, q` of `ρ, σ` satisfy
`TV(p, q) ≤ D(ρ, σ)`, with equality for the best measurement. For unit vectors,
`TV ≤ ‖|ψ⟩ − |φ⟩‖`." The claims below, each with its locator, are what Watrous (`TQI`, 2018,
author's PDF, §3.1.1), Nielsen–Chuang (`NC`, 10th Anniversary Edition, §9.2.1) and de Wolf (`dW`,
arXiv:1907.09415v6, Ch. 4 Ex. 3) state about it. Formulas were checked against rendered PDF pages
(TQI printed p. 130; NC pp. 400, 404, 405; de Wolf pp. 35, 203) on 2026-11-07.

* `MeasuredNorm`: TQI Proposition 3.5 as printed: for every measurement `μ` and every operator
  `X`, `∑_a |⟨μ(a), X⟩| ≤ ‖X‖₁`.
* `MeasurementBound`: NC Theorem 9.1 and the block's first sentence: for density operators `ρ, σ`
  and every measurement (POVM) with any finite set of outcomes, `D(p, q) ≤ D(ρ, σ)`; and a
  two-outcome projective measurement attains it.
* `ProjectorFormula`: NC (9.22), `D(ρ, σ) = max_P tr(P(ρ − σ))`, the maximum over projectors `P`
  and over positive operators `P ≤ I`.
* `PureStates`: the block's second sentence: for unit vectors `u, v`,
  `D(uu*, vv*) ≤ ‖u − v‖`; every measurement has `D(p, q) ≤ ‖u − v‖`; and de Wolf's Ch. 4
  Exercise 3 (Montanaro's Fact 5, which the block `backtrack` uses), the computational-basis form
  `½ ∑_i ||u_i|² − |v_i|²| ≤ ‖u − v‖`.

The factor `½` is on both sides throughout (`tvDist`, `traceDist`), as in NC and de Wolf; TQI's
Proposition 3.5 has it on neither side.

Not stated (reading choices in `ITEM.md`): NC (9.3)–(9.4) and de Wolf's "equivalent alternative
way" (the maximum over events), asserted without proof (issue OC-2); NC (9.12)–(9.14) (commuting
states), (9.17)–(9.20) (the Bloch sphere), (9.21) and (9.31), which are not in the block; TQI
Lemma 3.3 and the Hölder inequality, route lemmas already proved in `HELSTROM`.
-/

namespace QCertBench.OUTCOME

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST QCertBench.HELSTROM
open scoped InnerProductSpace ComplexOrder

/-- **TQI Proposition 3.5** (§3.1.1, p. 130): "Let `X` be a complex Euclidean space, let `Σ` be an
alphabet, let `μ : Σ → Pos(X)` be a measurement, and let `X ∈ L(X)` be an operator. Define a vector
`v ∈ ℂ^Σ` as `v(a) = ⟨μ(a), X⟩` (3.21) for each `a ∈ Σ`. It holds that `‖v‖₁ ≤ ‖X‖₁`." On `ℂ^ι`,
any finite `ι`, with any finite alphabet `α`, `X` any complex square matrix and
`‖v‖₁ = ∑_a |v(a)|`. -/
def MeasuredNorm : Prop :=
  ∀ (ι α : Type) [Fintype ι] [DecidableEq ι] [Fintype α] (μ : α → Matrix ι ι ℂ)
    (X : Matrix ι ι ℂ), IsMeasurement μ → ∑ a, ‖hsInner (μ a) X‖ ≤ traceNorm X

/-- **NC Theorem 9.1** (§9.2.1, p. 405): "Let `{E_m}` be a POVM, with `p_m ≡ tr(ρE_m)` and
`q_m ≡ tr(σE_m)` as the probabilities of obtaining a measurement outcome labeled by `m`. Then
`D(ρ, σ) = max_{E_m} D(p_m, q_m)` (9.23), where the maximization is over all POVMs `{E_m}`." The
block: "For any measurement, the outcome distributions `p, q` of `ρ, σ` satisfy
`TV(p, q) ≤ D(ρ, σ)`, with equality for the best measurement." For density operators `ρ, σ` on
`ℂ^ι`, any finite `ι`:
* every measurement `μ` with any finite set `α` of outcomes has `D(p, q) ≤ D(ρ, σ)`, where
  `p(a) = ⟨μ(a), ρ⟩` and `q(a) = ⟨μ(a), σ⟩` (`HELSTROM`'s `outcomeProb`, TQI (2.201); for a
  positive semidefinite `μ(a)` this is NC's `tr(ρE_m)`);
* some projective measurement with two outcomes has `D(p, q) = D(ρ, σ)` (NC's proof of (9.22) and
  of Theorem 9.1; TQI (3.17)). -/
def MeasurementBound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ), IsDensity ρ → IsDensity σ →
    (∀ (α : Type) [Fintype α] (μ : α → Matrix ι ι ℂ), IsMeasurement μ →
      tvDist (outcomeProb μ ρ) (outcomeProb μ σ) ≤ traceDist ρ σ) ∧
    ∃ μ : Fin 2 → Matrix ι ι ℂ, IsProjective μ ∧
      tvDist (outcomeProb μ ρ) (outcomeProb μ σ) = traceDist ρ σ

/-- **NC (9.22)** (§9.2.1, p. 404): "`D(ρ, σ) = max_P tr(P(ρ − σ))`, where the maximization may be
taken alternately over all projectors, `P`, or over all positive operators `P ≤ I`; the formula is
valid in either case." For density operators `ρ, σ` on `ℂ^ι`, any finite `ι`:
* for every positive operator `P ≤ I` (`P` and `1 − P` positive semidefinite), `tr(P(ρ − σ))` is
  real and at most `D(ρ, σ)`;
* for every projector `P` (Hermitian with `P² = P`), `tr(P(ρ − σ)) ≤ D(ρ, σ)`;
* some projector `P`, which is also a positive operator `P ≤ I`, has `tr(P(ρ − σ)) = D(ρ, σ)`. -/
def ProjectorFormula : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ), IsDensity ρ → IsDensity σ →
    (∀ P : Matrix ι ι ℂ, P.PosSemidef → (1 - P).PosSemidef →
      (trace (P * (ρ - σ))).im = 0 ∧ (trace (P * (ρ - σ))).re ≤ traceDist ρ σ) ∧
    (∀ P : Matrix ι ι ℂ, P.IsHermitian → P * P = P →
      (trace (P * (ρ - σ))).re ≤ traceDist ρ σ) ∧
    ∃ P : Matrix ι ι ℂ, P.IsHermitian ∧ P * P = P ∧ P.PosSemidef ∧ (1 - P).PosSemidef ∧
      trace (P * (ρ - σ)) = (traceDist ρ σ : ℂ)

/-- **Pure states.** The block: "For unit vectors, `TV ≤ ‖|ψ⟩ − |φ⟩‖`." de Wolf, Ch. 4 Exercise 3
(p. 35): "The Euclidean distance between two states `|φ⟩ = ∑_i α_i|i⟩` and `|ψ⟩ = ∑_i β_i|i⟩` is
defined as `‖|φ⟩ − |ψ⟩‖ = √(∑_i |α_i − β_i|²)`. Assume the two states are unit vectors with (for
simplicity) real amplitudes. Suppose the Euclidean distance is small: `‖|φ⟩ − |ψ⟩‖ = ε`. If we
measure `|φ⟩` in the computational basis then the probability distribution over the outcomes is
given by the `|α_i|²`, and if we measure `|ψ⟩` then the probabilities are `|β_i|²`. Show that these
distributions are close: the total variation distance `½ ∑_i |α_i² − β_i²|` is `≤ ε`." For unit
vectors `u, v` in `ℂ^ι`, any finite `ι`, with complex amplitudes and `‖u − v‖` the Euclidean norm:
* `D(uu*, vv*) ≤ ‖u − v‖` (a local derivation from NC (9.99), TRACEDIST's `PureStates`);
* every measurement `μ` with any finite set of outcomes has `D(p, q) ≤ ‖u − v‖` for the outcome
  distributions of `uu*` and `vv*` (the block);
* the computational-basis distributions `|u_i|²` and `|v_i|²` have `½ ∑_i ||u_i|² − |v_i|²| ≤
  ‖u − v‖` (de Wolf's exercise; Montanaro, arXiv:1509.02374v2, Fact 5). -/
def PureStates : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (u v : EuclideanSpace ℂ ι), ‖u‖ = 1 → ‖v‖ = 1 →
    traceDist (ketbra u) (ketbra v) ≤ ‖u - v‖ ∧
    (∀ (α : Type) [Fintype α] (μ : α → Matrix ι ι ℂ), IsMeasurement μ →
      tvDist (outcomeProb μ (ketbra u)) (outcomeProb μ (ketbra v)) ≤ ‖u - v‖) ∧
    tvDist (fun i => ‖u i‖ ^ 2) (fun i => ‖v i‖ ^ 2) ≤ ‖u - v‖

/-- The statement of item `OUTCOME`. -/
def Statement : Prop :=
  MeasuredNorm ∧ MeasurementBound ∧ ProjectorFormula ∧ PureStates

end QCertBench.OUTCOME
