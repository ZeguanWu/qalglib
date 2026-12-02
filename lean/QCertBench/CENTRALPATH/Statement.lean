import QCertBench.CENTRALPATH.Defs

/-!
# CENTRALPATH: central path, proximity and full Newton steps (statement)

Item `CENTRALPATH` (`items/CENTRALPATH/ITEM.md`), library block `centralpath`: "For a strictly
feasible primal–dual pair, the central path consists of the minimizers of the barrier-penalized
problems for `μ > 0` (for LO: `xᵢsᵢ = μ`). With proximity `δ(s, μ)` measured in the local norm, a
full Newton step from `δ ≤ 1` (resp. `≤ 1/2`) keeps feasibility and reduces the proximity
quadratically, the duality gap at `δ ≤ 1` is at most `nμ(1 + δ)`, and decreasing `μ` by the factor
`1 − θ` with `θ = Θ(1/√n)` gives `O(√n log(nμ₀/ε))` iterations."

The definitions are `QCertBench.CENTRALPATH.Defs` (frozen with this file) and Mathlib. This file
states; it proves nothing. `QCertBench.CENTRALPATH.Main` proves `statement : Statement`.

## Which source proves what (read on rendered pages, 2026-11-06; `ITEM.md`, R1)

QDLBM24 (arXiv:2412.15977v1) §2 proves nothing of the block: its Lemmas 2.1–2.4, the uniqueness of
the `μ`-center and the formula `δ(s, μ) = (1/μ) min {‖μe − sx‖ : Ax = b}` are quoted from Roos et al.
without proof. The proofs are in RTV, *Interior Point Methods for Linear Optimization* (Springer
2006, the revised edition of the 1997 Wiley book QDLBM24 cites; the cited numbers and statements
match), Part II:

* `CentralPath`: Theorem II.4 (§5.5) with its "(unique)", and Remark II.5 (uniqueness of the KKT
  solution); the minimizers of the primal barrier are the `x`-parts of the `μ`-centers (§5.4).
* `DualCenter`: §5.9 (the dual `μ`-center minimizes the dual barrier) and the end of §6.4
  (`Δs = 0` iff `s = s(μ)`), the form QDLBM24 §2.3 uses for `L(y)`.
* `NewtonStep`: §6.3, Theorem II.18, (6.3), (6.5), (6.8), and QDLBM24's NES form (1) of the step.
* `FeasibleStep`: §6.4, (6.4), (6.6) and Lemma II.19 (QDLBM24 Lemma 2.1).
* `QuadraticConvergence`: Theorem II.21 (QDLBM24 Lemma 2.2).
* `DualityGap`: Theorem II.23 (QDLBM24 Lemma 2.3) and Remark II.24.
* `ProximityAfterUpdate`: Lemma II.26 (due to Ling, per RTV's footnote).
* `BarrierUpdateCount`: Lemma II.17.
* `FullNewtonAlgorithm`: Theorem II.25 (QDLBM24 Lemma 2.4), **corrected** (below).

## Corrected: the iteration count of Theorem II.25 (issue CENTRALPATH-1)

RTV Theorem II.25 prints "at most `⌈3√n log(nμ⁰/ε)⌉` iterations" (QDLBM24 Lemma 2.4 prints
`3√n log(nμ⁰/ε)`), for the loop `while nμ ≥ (1 − θ)ε`. The proof takes the count from Lemma I.36,
which counts the iterations until `nμ ≤ ε`; the loop runs until `nμ < (1 − θ)ε`, up to two
iterations more. Counterexample (`Sanity.lean`): `n = 1`, `θ = 1/3`, `μ⁰ = 1.1`, `ε = 1`, on the
central path; the loop runs twice, and `⌈3 log 1.1⌉ = 1`. `FullNewtonAlgorithm` states the count
`⌊3√n log(nμ⁰/ε)⌋₊ + 2` that the proof's steps give, which is attained.

## Not stated

* The block's "(resp. `≤ 1/2`)": RTV's exact full Newton step has no separate `1/2` case; the `0.5`
  is QDLBM24 Theorem 3.1's inexact step, which is block `dlbminexact`.
* KP18 (arXiv:1808.09266v1) §5, the SDP setting: its Newton-system analysis is asserted with a
  citation, not proved (`ITEM.md`, R1). It is left to `kpipm`.
* RTV Remarks II.20, II.27, the adaptive and large-update variants (§6.8–6.9), and the primal–dual
  method (Ch. 7).
-/

namespace QCertBench.CENTRALPATH

open Matrix

noncomputable section

/-- **RTV Theorem II.4** (§5.5): for `μ > 0`, the interior point condition holds iff the primal
barrier `g̃_μ` has a minimizer on `P⁺ = {x : Ax = b, x > 0}` iff the KKT system (5.3) has a solution.
The minimizers of `g̃_μ` on `P⁺` are exactly the `x`-parts of the KKT solutions (§5.4), and both are
unique (Theorem II.4's "(unique)", Remark II.5). So the central path `{(x(μ), y(μ), s(μ)) : μ > 0}`
(§5.6) consists of the barrier minimizers, with `x(μ)s(μ) = μe`. -/
def CentralPath : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ),
    A.rank = m → 0 < μ →
      (IPC A b c ↔
        ∃ x : Fin n → ℝ, A *ᵥ x = b ∧ EntrywisePos x ∧
          ∀ x' : Fin n → ℝ, A *ᵥ x' = b → EntrywisePos x' →
            primalBarrier c μ x ≤ primalBarrier c μ x') ∧
      (IPC A b c ↔ ∃ (x : Fin n → ℝ) (y : Fin m → ℝ) (s : Fin n → ℝ), KKT A b c μ x y s) ∧
      (∀ x : Fin n → ℝ,
        (A *ᵥ x = b ∧ EntrywisePos x ∧
          ∀ x' : Fin n → ℝ, A *ᵥ x' = b → EntrywisePos x' →
            primalBarrier c μ x ≤ primalBarrier c μ x') ↔
        ∃ (y : Fin m → ℝ) (s : Fin n → ℝ), KKT A b c μ x y s) ∧
      (∀ x₁ x₂ : Fin n → ℝ,
        (A *ᵥ x₁ = b ∧ EntrywisePos x₁ ∧
          ∀ x' : Fin n → ℝ, A *ᵥ x' = b → EntrywisePos x' →
            primalBarrier c μ x₁ ≤ primalBarrier c μ x') →
        (A *ᵥ x₂ = b ∧ EntrywisePos x₂ ∧
          ∀ x' : Fin n → ℝ, A *ᵥ x' = b → EntrywisePos x' →
            primalBarrier c μ x₂ ≤ primalBarrier c μ x') →
        x₁ = x₂) ∧
      (∀ (x₁ : Fin n → ℝ) (y₁ : Fin m → ℝ) (s₁ : Fin n → ℝ)
          (x₂ : Fin n → ℝ) (y₂ : Fin m → ℝ) (s₂ : Fin n → ℝ),
        KKT A b c μ x₁ y₁ s₁ → KKT A b c μ x₂ y₂ s₂ → x₁ = x₂ ∧ y₁ = y₂ ∧ s₁ = s₂)

/-- **RTV §5.9 and §6.4** (QDLBM24 §2.3): for a strictly feasible dual pair `(y, s)` and `μ > 0`,
these are equivalent: `(y, s)` is the dual `μ`-center (the KKT system has a solution with this
`(y, s)`); `(y, s)` minimizes the dual barrier `k_μ` over the strictly feasible dual pairs; the
Newton step vanishes; `δ(s, μ) = 0`. At the center, `x(s, μ)` is the primal `μ`-center. -/
def DualCenter : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ)
    (y : Fin m → ℝ) (s : Fin n → ℝ),
    A.rank = m → 0 < μ → Aᵀ *ᵥ y + s = c → EntrywisePos s →
      ((∃ x : Fin n → ℝ, KKT A b c μ x y s) ↔
        ∀ (y' : Fin m → ℝ) (s' : Fin n → ℝ), Aᵀ *ᵥ y' + s' = c → EntrywisePos s' →
          dualBarrier b μ y s ≤ dualBarrier b μ y' s') ∧
      ((∃ x : Fin n → ℝ, KKT A b c μ x y s) ↔ newtonDs A b μ s = 0) ∧
      ((∃ x : Fin n → ℝ, KKT A b c μ x y s) ↔ proximity A b μ s = 0) ∧
      (∀ x : Fin n → ℝ, KKT A b c μ x y s → x = xOf A b μ s)

/-- **The Newton step: RTV §6.3, Theorem II.18, (6.2), (6.3), (6.8); QDLBM24 (NES), (1).** For
`s > 0` and `μ > 0`: `Δy` is the unique solution of the NES; `Δs = −AᵀΔy` is a dual-feasible
direction and the unique minimizer of RTV's second-order model `t` over the dual-feasible directions
(RTV's definition of the Newton step), whatever `x̄` with `Ax̄ = b` is used in `t`; `x(s, μ)` of (6.5)
satisfies `Ax = b` and is the unique minimizer of `‖μe − sx‖` over `Ax = b` (RTV (6.3), QDLBM24's
definition); `μs⁻¹Δs = μe − sx(s, μ)` (6.2); and `δ(s, μ) = (1/μ) min {‖μe − sx‖ : Ax = b}` (6.8). -/
def NewtonStep : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (μ : ℝ) (s : Fin n → ℝ),
    A.rank = m → 0 < μ → EntrywisePos s →
      (∀ dy : Fin m → ℝ, nesMatrix A s *ᵥ dy = (1 / μ) • rp A b μ s ↔ dy = newtonDy A b μ s) ∧
      Aᵀ *ᵥ newtonDy A b μ s + newtonDs A b μ s = 0 ∧
      (∀ xbar : Fin n → ℝ, A *ᵥ xbar = b →
        ∀ ds : Fin n → ℝ, (∃ dy : Fin m → ℝ, Aᵀ *ᵥ dy + ds = 0) →
          quadModel μ s xbar (newtonDs A b μ s) ≤ quadModel μ s xbar ds ∧
          (quadModel μ s xbar ds = quadModel μ s xbar (newtonDs A b μ s) →
            ds = newtonDs A b μ s)) ∧
      A *ᵥ xOf A b μ s = b ∧
      (∀ x : Fin n → ℝ, A *ᵥ x = b →
        norm2 (fun j => μ - s j * xOf A b μ s j) ≤ norm2 (fun j => μ - s j * x j) ∧
        (norm2 (fun j => μ - s j * x j) = norm2 (fun j => μ - s j * xOf A b μ s j) →
          x = xOf A b μ s)) ∧
      (∀ j, μ * scaledStep A b μ s j = μ - s j * xOf A b μ s j) ∧
      proximity A b μ s = proximityInf A b μ s

/-- **RTV §6.4, (6.4), (6.6) and Lemma II.19** (QDLBM24 Lemma 2.1): for a strictly feasible `s`,
`s⁺ = s + Δs` is dual feasible iff `e + s⁻¹Δs ≥ 0`; `x(s, μ)` is primal feasible iff
`e − s⁻¹Δs ≥ 0`; so if `−e ≤ s⁻¹Δs ≤ e`, then `x(s, μ)` is primal feasible and `s⁺` is dual
feasible. -/
def FeasibleStep : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ)
    (s : Fin n → ℝ),
    A.rank = m → 0 < μ → StrictDualFeasible A c s →
      (DualFeasible A c (s + newtonDs A b μ s) ↔ ∀ j, -1 ≤ scaledStep A b μ s j) ∧
      (PrimalFeasible A b (xOf A b μ s) ↔ ∀ j, scaledStep A b μ s j ≤ 1) ∧
      ((∀ j, -1 ≤ scaledStep A b μ s j ∧ scaledStep A b μ s j ≤ 1) →
        PrimalFeasible A b (xOf A b μ s) ∧ DualFeasible A c (s + newtonDs A b μ s))

/-- **RTV Theorem II.21** (QDLBM24 Lemma 2.2): if `δ(s, μ) ≤ 1`, then `x(s, μ)` is primal feasible,
`s⁺ = s + Δs` is dual feasible, and `δ(s⁺, μ) ≤ δ(s, μ)²`. Here `δ(s⁺, μ)` is RTV's form (6.8),
which RTV's proof uses and which is defined also when `s⁺` has a zero entry (possible only if
`δ(s, μ) = 1`); for `s⁺ > 0` it equals `‖(s⁺)⁻¹Δs⁺‖` by `NewtonStep`. -/
def QuadraticConvergence : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ)
    (s : Fin n → ℝ),
    A.rank = m → 0 < μ → StrictDualFeasible A c s → proximity A b μ s ≤ 1 →
      PrimalFeasible A b (xOf A b μ s) ∧ DualFeasible A c (s + newtonDs A b μ s) ∧
      proximityInf A b μ (s + newtonDs A b μ s) ≤ proximity A b μ s ^ 2

/-- **RTV Theorem II.23** (QDLBM24 Lemma 2.3): if `δ := δ(s, μ) ≤ 1`, the duality gap of the
primal–dual pair `(x(s, μ), s)` satisfies `nμ(1 − δ) ≤ sᵀx(s, μ) ≤ nμ(1 + δ)`. **Remark II.24**:
`|sᵀx(s, μ) − nμ| ≤ μ√n δ`, hence `nμ(1 − δ/√n) ≤ sᵀx(s, μ) ≤ nμ(1 + δ/√n)` for `n ≥ 1`. -/
def DualityGap : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ)
    (s : Fin n → ℝ),
    A.rank = m → 0 < μ → StrictDualFeasible A c s →
      (proximity A b μ s ≤ 1 →
        (n : ℝ) * μ * (1 - proximity A b μ s) ≤ s ⬝ᵥ xOf A b μ s ∧
        s ⬝ᵥ xOf A b μ s ≤ (n : ℝ) * μ * (1 + proximity A b μ s)) ∧
      |s ⬝ᵥ xOf A b μ s - (n : ℝ) * μ| ≤ μ * Real.sqrt n * proximity A b μ s ∧
      (1 ≤ n →
        (n : ℝ) * μ * (1 - proximity A b μ s / Real.sqrt n) ≤ s ⬝ᵥ xOf A b μ s ∧
        s ⬝ᵥ xOf A b μ s ≤ (n : ℝ) * μ * (1 + proximity A b μ s / Real.sqrt n))

/-- **RTV Lemma II.26**: if `δ(s, μ) ≤ 1`, `s⁺ = s + Δs(s, μ)` and `μ⁺ = (1 − θ)μ` with
`0 ≤ θ < 1`, then `δ(s⁺, μ⁺)² ≤ δ(s, μ)⁴ + θ²n/(1 − θ)²`, with `δ(s⁺, μ⁺)` in RTV's form (6.8),
as RTV's proof uses it. -/
def ProximityAfterUpdate : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (μ θ : ℝ)
    (s : Fin n → ℝ),
    A.rank = m → 0 < μ → StrictDualFeasible A c s → proximity A b μ s ≤ 1 → 0 ≤ θ → θ < 1 →
      proximityInf A b ((1 - θ) * μ) (s + newtonDs A b μ s) ^ 2 ≤
        proximity A b μ s ^ 4 + θ ^ 2 * n / (1 - θ) ^ 2

/-- **RTV Lemma II.17**: if `μ` starts at `μ⁰` and is repeatedly multiplied by `1 − θ`,
`0 < θ < 1`, then after at most `⌈(1/θ) log(nμ⁰/ε)⌉` iterations `nμ ≤ ε` (and it stays so). -/
def BarrierUpdateCount : Prop :=
  ∀ (n : ℕ) (θ μ0 ε : ℝ), 0 < θ → θ < 1 → 0 < μ0 → 0 < ε →
    ∀ k : ℕ, ⌈1 / θ * Real.log (n * μ0 / ε)⌉₊ ≤ k → (n : ℝ) * ((1 - θ) ^ k * μ0) ≤ ε

/-- **RTV Theorem II.25** (QDLBM24 Lemma 2.4, Algorithm 1), **with the corrected count**
(CENTRALPATH-1). With `τ = 1/√2`, `θ = 1/(3√n)`, `ε > 0`, a strictly feasible `s⁰` and `μ⁰ > 0` with
`δ(s⁰, μ⁰) ≤ τ`, the loop `while nμ ≥ (1 − θ)ε do s := s + Δs(s, μ); μ := (1 − θ)μ` stops after
`K ≤ ⌊3√n log(nμ⁰/ε)⌋₊ + 2` iterations (the printed `⌈3√n log(nμ⁰/ε)⌉` is false, `Sanity.lean`);
every iterate is strictly dual feasible with `δ(s, μ) ≤ τ`; the output `(x(s, μ), s)` is a primal–dual
feasible pair with `xᵀs ≤ 2ε`. `K` is the stopping index: the loop test holds before each of the
first `K` iterations and fails after them. -/
def FullNewtonAlgorithm : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (ε μ0 θ : ℝ)
    (s0 : Fin n → ℝ),
    A.rank = m → 1 ≤ n → 0 < ε → 0 < μ0 → θ = 1 / (3 * Real.sqrt n) →
    StrictDualFeasible A c s0 → proximity A b μ0 s0 ≤ 1 / Real.sqrt 2 →
      ∃ K : ℕ,
        (∀ k < K, (1 - θ) * ε ≤ (n : ℝ) * (dlbIter A b θ s0 μ0 k).2) ∧
        (n : ℝ) * (dlbIter A b θ s0 μ0 K).2 < (1 - θ) * ε ∧
        K ≤ ⌊3 * Real.sqrt n * Real.log (n * μ0 / ε)⌋₊ + 2 ∧
        (∀ k ≤ K, StrictDualFeasible A c (dlbIter A b θ s0 μ0 k).1 ∧
          proximity A b (dlbIter A b θ s0 μ0 k).2 (dlbIter A b θ s0 μ0 k).1 ≤ 1 / Real.sqrt 2) ∧
        PrimalFeasible A b (xOf A b (dlbIter A b θ s0 μ0 K).2 (dlbIter A b θ s0 μ0 K).1) ∧
        (dlbIter A b θ s0 μ0 K).1 ⬝ᵥ xOf A b (dlbIter A b θ s0 μ0 K).2 (dlbIter A b θ s0 μ0 K).1
          ≤ 2 * ε

/-- The item's statement: RTV Part II, Ch. 5–6, for LO in the dual form QDLBM24 §2 uses. -/
def Statement : Prop :=
  CentralPath ∧ DualCenter ∧ NewtonStep ∧ FeasibleStep ∧ QuadraticConvergence ∧ DualityGap ∧
    ProximityAfterUpdate ∧ BarrierUpdateCount ∧ FullNewtonAlgorithm

end

end QCertBench.CENTRALPATH
