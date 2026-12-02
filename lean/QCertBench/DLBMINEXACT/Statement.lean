import QCertBench.DLBMINEXACT.Model

/-!
# DLBMINEXACT: the statement (QDLBM24 §3.1)

Frozen statement of item `DLBMINEXACT` (`items/DLBMINEXACT/ITEM.md`), library block `dlbminexact`. The
definitions are in `QCertBench.DLBMINEXACT.Model` and item CENTRALPATH's `Defs`, also frozen.

**Source.** QDLBM24 (arXiv:2412.15977v1), §3.1: Theorem 3.1, Lemma 3.2, Theorem 3.3 (pp. 8–11).

**Claims.**
* `Thm31`: **Theorem 3.1** as printed.
* `Lemma32Steps`: **what the proof of Lemma 3.2 supports**: `s⁺` is strictly dual feasible,
  `δ(s⁺, μ⁺)² ≤ ‖h‖² − 2ρhᵀ(e − h) + ρ²‖e − h‖²` and `‖h‖² ≤ δ(s, μ)⁴ + 0.06`. The printed conclusion
  `δ(s⁺, μ⁺)² ≤ (1 + ρ²)δ(s, μ)⁴ + 0.06(1 + ρ²) + ρ²n` is false (DLBMINEXACT-1; refuted in
  `Sanity.lean`): the proof's `hᵀ(e − h) ≥ 0` and `‖e − h‖² ≤ n + ‖h‖²` fail.
* `Thm33`: **Theorem 3.3** with the corrected count `⌊4√n log(nμ⁰/ε)⌋₊ + 2` (the printed
  `⌈4√n log(nμ⁰/ε)⌉` is false for the loop test `nμ ≥ (1 − θ)ε`, as in CENTRALPATH-1; refuted in
  `Sanity.lean`). Its invariant `δ ≤ 0.5` is proved from `Lemma32Steps`' first bound, not from the
  printed Lemma 3.2 (a route change, DLBMINEXACT-2).

**Not claimed:** the printed Lemma 3.2; the printed count; §3.2 (the per-iteration accuracy and the
quantum costs, item QDLBM).
-/

namespace QCertBench.DLBMINEXACT

open Matrix QCertBench.CENTRALPATH

noncomputable section

/-- **Theorem 3.1.** If `δ(s, μ) ≤ 0.5`, then `x(s, μ)` is primal feasible. If also
`‖s⁻¹E^C_{Δs}‖₂ ≤ (1/3)δ(s, μ)²`, then `s⁺ = s + Δs + E^C_{Δs}` is (strictly) dual feasible and
`δ(s⁺, μ) ≤ 1.5δ(s, μ)²`. -/
def Thm31 : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ)
    (s : Fin n → ℝ) (ey : Fin m → ℝ),
    A.rank = m → 0 < μ → StrictDualFeasible A c s → proximity A b μ s ≤ 1 / 2 →
      PrimalFeasible A b (xOf A b μ s) ∧
      (relErr A s ey ≤ 1 / 3 * proximity A b μ s ^ 2 →
        StrictDualFeasible A c (inexStep A b μ s ey) ∧
        proximity A b μ (inexStep A b μ s ey) ≤ 3 / 2 * proximity A b μ s ^ 2)

/-- **What the proof of Lemma 3.2 supports.** If `‖s⁻¹E^C_{Δs}‖₂ ≤ 0.1δ(s, μ)`, `δ(s, μ) ≤ 0.5`,
`s⁺ = s + Δs + E^C_{Δs}`, `μ⁺ = (1 − θ)μ`, `0 ≤ θ < 1`, `ρ = θ/(1 − θ)`: `s⁺` is strictly dual
feasible, `δ(s⁺, μ⁺)² ≤ ‖h‖² − 2ρhᵀ(e − h) + ρ²‖e − h‖²` ("following the proof of Lemma II.26") and
`‖h‖² ≤ δ(s, μ)⁴ + 0.06`. -/
def Lemma32Steps : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (μ θ : ℝ)
    (s : Fin n → ℝ) (ey : Fin m → ℝ),
    A.rank = m → 0 < μ → StrictDualFeasible A c s → proximity A b μ s ≤ 1 / 2 →
    relErr A s ey ≤ 1 / 10 * proximity A b μ s → 0 ≤ θ → θ < 1 →
      StrictDualFeasible A c (inexStep A b μ s ey) ∧
      proximity A b ((1 - θ) * μ) (inexStep A b μ s ey) ^ 2 ≤
        norm2 (hVec A b μ s ey) ^ 2 -
          2 * (θ / (1 - θ)) * (hVec A b μ s ey ⬝ᵥ fun j => 1 - hVec A b μ s ey j) +
          (θ / (1 - θ)) ^ 2 * norm2 (fun j => 1 - hVec A b μ s ey j) ^ 2 ∧
      norm2 (hVec A b μ s ey) ^ 2 ≤ proximity A b μ s ^ 4 + 6 / 100

/-- **Theorem 3.3, with the corrected count.** With `θ = 1/(4√n)`, `ε > 0`, a strictly feasible `s⁰`
and `μ⁰ > 0` with `δ(s⁰, μ⁰) ≤ 0.5`, and errors with `‖s⁻¹E^C_{Δs}‖₂ ≤ 0.1δ(s, μ)` in every
iteration the loop takes, the loop `while nμ ≥ (1 − θ)ε do s := s + Δs + E^C_{Δs}; μ := (1 − θ)μ`
stops after `K ≤ ⌊4√n log(nμ⁰/ε)⌋₊ + 2` iterations; every iterate is strictly dual feasible with
`δ(s, μ) ≤ 0.5`; the output `(x(s, μ), s)` is a primal–dual feasible pair with `xᵀs ≤ 2ε`. `K` is the
stopping index: the loop test holds before each of the first `K` iterations and fails after them. -/
def Thm33 : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (ε μ0 θ : ℝ)
    (s0 : Fin n → ℝ) (ey : ℕ → Fin m → ℝ),
    A.rank = m → 1 ≤ n → 0 < ε → 0 < μ0 → θ = 1 / (4 * Real.sqrt n) →
    StrictDualFeasible A c s0 → proximity A b μ0 s0 ≤ 1 / 2 →
    (∀ k, (1 - θ) * ε ≤ (n : ℝ) * (inexIter A b θ s0 μ0 ey k).2 →
      relErr A (inexIter A b θ s0 μ0 ey k).1 (ey k) ≤
        1 / 10 * proximity A b (inexIter A b θ s0 μ0 ey k).2 (inexIter A b θ s0 μ0 ey k).1) →
      ∃ K : ℕ,
        (∀ k < K, (1 - θ) * ε ≤ (n : ℝ) * (inexIter A b θ s0 μ0 ey k).2) ∧
        (n : ℝ) * (inexIter A b θ s0 μ0 ey K).2 < (1 - θ) * ε ∧
        K ≤ ⌊4 * Real.sqrt n * Real.log (n * μ0 / ε)⌋₊ + 2 ∧
        (∀ k ≤ K, StrictDualFeasible A c (inexIter A b θ s0 μ0 ey k).1 ∧
          proximity A b (inexIter A b θ s0 μ0 ey k).2 (inexIter A b θ s0 μ0 ey k).1 ≤ 1 / 2) ∧
        PrimalFeasible A b
          (xOf A b (inexIter A b θ s0 μ0 ey K).2 (inexIter A b θ s0 μ0 ey K).1) ∧
        (inexIter A b θ s0 μ0 ey K).1 ⬝ᵥ
            xOf A b (inexIter A b θ s0 μ0 ey K).2 (inexIter A b θ s0 μ0 ey K).1 ≤ 2 * ε

/-- The statement of item `DLBMINEXACT`. -/
def Statement : Prop :=
  Thm31 ∧ Lemma32Steps ∧ Thm33

end

end QCertBench.DLBMINEXACT
