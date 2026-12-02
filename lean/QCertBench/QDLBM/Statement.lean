import QCertBench.QDLBM.Model

/-!
# QDLBM: the statement (QDLBM24 §3.2, the classical outer loop)

Frozen statement of item `QDLBM` (`items/QDLBM/ITEM.md`), library block `qdlbm`. The definitions are
in `QCertBench.QDLBM.Model`, item DLBMINEXACT's `Model` and item CENTRALPATH's `Defs`, all frozen.

**Source.** QDLBM24 (arXiv:2412.15977v1), §3.2 (pp. 12–15): Eq. (3), Proposition 3.4, Lemma 3.5,
Algorithm 2, Theorem 3.8.

**Claims.**
* `Eq3`: **Eq. (3)**: `λ*` minimizes `‖S⁻¹Aᵀ(Δy − λΔȳ)‖₂`, uniquely, and its three printed forms
  agree.
* `SinIdentity`: `‖s⁻¹E^C_{Δs}‖₂ = δ(s, μ) sin∠(S⁻¹AᵀΔy, S⁻¹AᵀΔȳ)` for the step rescaled by `λ*`
  (p. 12).
* `Lemma35`: **Lemma 3.5** as printed.
* `Prop34`: **Proposition 3.4**: its accuracy gives `sin∠ ≤ 0.1` when `Δy ≠ 0` (the case the
  source analyses), hence `‖s⁻¹E^C_{Δs}‖₂ ≤ 0.1δ(s, μ)`, the error hypothesis of Theorem 3.3.
* `Thm38Loop`: **Theorem 3.8, its classical outer loop**: Algorithm 2 with any solver outputs that
  meet Proposition 3.4's accuracy in every iteration the loop takes.

**Not claimed:** Theorem 3.7 and every QRAM query bound (they rest on cited results: the QSVT
solver's cost and its normalization from Mohammadisiahroudi [2024], and the QRAM block encoding);
the classical arithmetic counts (asserted without proof); Lemma 3.6; §3.3 (Lemmas 3.9–3.12 and
Theorem 3.13). Lemma 3.11 is false as printed (`Sanity.lean`).
-/

namespace QCertBench.QDLBM

open Matrix QCertBench.CENTRALPATH QCertBench.DLBMINEXACT

noncomputable section

/-- **Eq. (3).** For `Δȳ ≠ 0`, `λ* = r_pᵀΔȳ/(μ‖S⁻¹AᵀΔȳ‖₂²)` is the unique minimizer of
`λ ↦ ‖S⁻¹Aᵀ(Δy − λΔȳ)‖₂`, and it equals the two other printed forms
`(S⁻¹AᵀΔy)ᵀ(S⁻¹AᵀΔȳ)/((S⁻¹AᵀΔȳ)ᵀS⁻¹AᵀΔȳ)` and `(AS⁻²AᵀΔy)ᵀΔȳ/‖S⁻¹AᵀΔȳ‖₂²`. -/
def Eq3 : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (μ : ℝ) (s : Fin n → ℝ)
    (dyb : Fin m → ℝ),
    A.rank = m → 0 < μ → EntrywisePos s → dyb ≠ 0 →
      (∀ l : ℝ, norm2 (sAt A s (newtonDy A b μ s - lamStar A b μ s dyb • dyb)) ≤
          norm2 (sAt A s (newtonDy A b μ s - l • dyb))) ∧
      (∀ l : ℝ, norm2 (sAt A s (newtonDy A b μ s - l • dyb)) ≤
          norm2 (sAt A s (newtonDy A b μ s - lamStar A b μ s dyb • dyb)) →
        l = lamStar A b μ s dyb) ∧
      lamStar A b μ s dyb =
        (sAt A s (newtonDy A b μ s) ⬝ᵥ sAt A s dyb) / (sAt A s dyb ⬝ᵥ sAt A s dyb) ∧
      lamStar A b μ s dyb =
        ((nesMatrix A s *ᵥ newtonDy A b μ s) ⬝ᵥ dyb) / norm2 (sAt A s dyb) ^ 2

/-- **The identity of p. 12.** With `Δỹ = λ*Δȳ`, so that `E^C_{Δy} = λ*Δȳ − Δy`:
`‖s⁻¹E^C_{Δs}‖₂ = δ(s, μ) sin∠(S⁻¹AᵀΔy, S⁻¹AᵀΔȳ)`, for every `Δȳ`. -/
def SinIdentity : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (μ : ℝ) (s : Fin n → ℝ)
    (dyb : Fin m → ℝ),
    A.rank = m → 0 < μ → EntrywisePos s →
      relErr A s (lamStar A b μ s dyb • dyb - newtonDy A b μ s) =
        proximity A b μ s * Real.sin (angleV (sAt A s (newtonDy A b μ s)) (sAt A s dyb))

/-- **Lemma 3.5.** Let `u` and `v` be unit vectors and `M` positive definite. If
`0 ≤ γ₁ ≤ γ₂/√κ(M)` with `γ₂ ∈ [0, 1]`, then `uᵀM(γ₁v) + uᵀMu ≥ 0`. -/
def Lemma35 : Prop :=
  ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.PosDef) (u v : Fin d → ℝ) (γ₁ γ₂ : ℝ),
    norm2 u = 1 → norm2 v = 1 → 0 ≤ γ₁ → γ₁ ≤ γ₂ / Real.sqrt (condNum hM.isHermitian) →
    0 ≤ γ₂ → γ₂ ≤ 1 →
      0 ≤ u ⬝ᵥ (M *ᵥ (γ₁ • v)) + u ⬝ᵥ (M *ᵥ u)

/-- **Proposition 3.4.** If `‖Δȳ − Δy/‖Δy‖₂‖₂ ≤ (0.005/1.995)·1/√κ(AS⁻²Aᵀ)`, then
`sin∠(S⁻¹AᵀΔy, S⁻¹AᵀΔȳ) ≤ 0.1` when `Δy ≠ 0` (the case the source analyses, p. 14), and the step
rescaled by `λ*` meets Theorem 3.3's error hypothesis `‖s⁻¹E^C_{Δs}‖₂ ≤ 0.1δ(s, μ)`. -/
def Prop34 : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (μ : ℝ) (s : Fin n → ℝ)
    (dyb : Fin m → ℝ),
    A.rank = m → 0 < μ → EntrywisePos s →
    norm2 (dyb - unitDy A b μ s) ≤ qAcc A s →
      (newtonDy A b μ s ≠ 0 →
        Real.sin (angleV (sAt A s (newtonDy A b μ s)) (sAt A s dyb)) ≤ 1 / 10) ∧
      relErr A s (lamStar A b μ s dyb • dyb - newtonDy A b μ s) ≤ 1 / 10 * proximity A b μ s

/-- **Theorem 3.8, the classical outer loop.** Let `ζ > 0`, `θ = 1/(4√n)`, `τ ≤ 0.5`,
`(y⁰, s⁰) ∈ D°` and `μ⁰ > 0` with `δ(s⁰, μ⁰) ≤ τ`, and let the solver's output meet Proposition 3.4's
accuracy in every iteration the loop `while nμ > ζ` takes. Then the loop stops after
`K ≤ ⌈4√n log(nμ⁰/ζ)⌉` iterations; each iteration makes one NES solve, so `K` is also the number
of solves. Every iterate `(y, s)` is strictly dual feasible with `δ(s, μ) ≤ 0.5`, and the output has
`nμ ≤ ζ`, `x(s, μ)` primal feasible and `sᵀx(s, μ) ≤ 1.5ζ` (the reading of "`ζ`-approximate
solution"). `K` is the stopping index: the test holds before each of the first `K` iterations and
fails after them. -/
def Thm38Loop : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (ζ μ0 τ θ : ℝ)
    (y0 : Fin m → ℝ) (s0 : Fin n → ℝ) (solve : Solver m),
    A.rank = m → 1 ≤ n → 0 < ζ → 0 < μ0 → θ = 1 / (4 * Real.sqrt n) → τ ≤ 1 / 2 →
    Aᵀ *ᵥ y0 + s0 = c → EntrywisePos s0 → proximity A b μ0 s0 ≤ τ →
    (∀ k, ζ < (n : ℝ) * (alg2Run A b θ solve y0 s0 μ0 k).μ →
      norm2 (dybOf A b solve k (alg2Run A b θ solve y0 s0 μ0 k) -
          unitDy A b (alg2Run A b θ solve y0 s0 μ0 k).μ (alg2Run A b θ solve y0 s0 μ0 k).s) ≤
        qAcc A (alg2Run A b θ solve y0 s0 μ0 k).s) →
      ∃ K : ℕ,
        (∀ k < K, ζ < (n : ℝ) * (alg2Run A b θ solve y0 s0 μ0 k).μ) ∧
        (n : ℝ) * (alg2Run A b θ solve y0 s0 μ0 K).μ ≤ ζ ∧
        K ≤ ⌈4 * Real.sqrt n * Real.log (n * μ0 / ζ)⌉₊ ∧
        (∀ k ≤ K, Aᵀ *ᵥ (alg2Run A b θ solve y0 s0 μ0 k).y + (alg2Run A b θ solve y0 s0 μ0 k).s = c ∧
          EntrywisePos (alg2Run A b θ solve y0 s0 μ0 k).s ∧
          proximity A b (alg2Run A b θ solve y0 s0 μ0 k).μ (alg2Run A b θ solve y0 s0 μ0 k).s ≤
            1 / 2) ∧
        PrimalFeasible A b
          (xOf A b (alg2Run A b θ solve y0 s0 μ0 K).μ (alg2Run A b θ solve y0 s0 μ0 K).s) ∧
        (alg2Run A b θ solve y0 s0 μ0 K).s ⬝ᵥ
            xOf A b (alg2Run A b θ solve y0 s0 μ0 K).μ (alg2Run A b θ solve y0 s0 μ0 K).s ≤
          3 / 2 * ζ

/-- The statement of item `QDLBM`. -/
def Statement : Prop :=
  Eq3 ∧ SinIdentity ∧ Lemma35 ∧ Prop34 ∧ Thm38Loop

end

end QCertBench.QDLBM
