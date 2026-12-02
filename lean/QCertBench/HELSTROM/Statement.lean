import QCertBench.HELSTROM.Model

/-!
# HELSTROM: optimal discrimination of two states (statement)

Item `HELSTROM` (`items/HELSTROM/ITEM.md`), library block `helstrom`, the DIST family's target
"Holevo–Helstrom theorem (Watrous Theorem 3.4)". The definitions are in
`QCertBench.HELSTROM.Model`, whose header records the model and quotes the sources. This file
states; it proves nothing. `QCertBench.HELSTROM.Main` states `statement : Statement`.

## What is stated

The block: "Given one copy of `ρ` or `σ` with equal prior probabilities, the maximum probability of
identifying which one it is equals `½ + ¼‖ρ − σ‖₁`; with `n` copies replace `ρ, σ` by
`ρ^{⊗n}, σ^{⊗n}`." The claims below are:

* `HolevoHelstrom`: TQI Theorem 3.4 (p. 128), as printed, with priors `λ ∈ [0, 1]`;
* `EqualPriors`: the block's first sentence, TQI Theorem 3.4 at `λ = ½`, also in the form
  `½ + ½D(ρ, σ)` of the last sentence of the block `tracedist` (issue TD-3);
* `TensorPowers`: `ρ^{⊗n}` has the product entries and is a density operator on `ℂ^{ι^n}`;
* `NCopies`: the block's second sentence; its upper bound is Kimmel et al. (arXiv:1608.00281v1)
  Eq. (28), which cites [Hol73, Hel76] without proof, and the whole claim is TQI Theorem 3.4 on the
  `n`-copy system;
* `Probabilities`: `⟨μ(a), ρ⟩` is real and `p` is a probability vector, TQI (2.201), which grounds
  the real part taken in `outcomeProb` (a local derivation).

"Maximum" has two parts in each claim: every measurement's success probability is at most the value,
and some measurement, in fact a projective one, attains it.

Not stated (reading choices in `ITEM.md`): TQI's remark on p. 129 that "no generality is introduced"
by other strategies for Bob (issue HH-1); Lemma 3.3, the Hölder inequality (1.174) and the
Jordan–Hahn decomposition, which `Basic.lean` proves as route lemmas; Scenario 3.1 and (3.1)–(3.6),
the classical case; Proposition 3.5 and the convex-set scenario.
-/

namespace QCertBench.HELSTROM

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST

/-- **TQI (2.201)** ("the probability vector `p ∈ P(Σ)` defined as `p(a) = ⟨μ(a), ρ⟩`"), a local
derivation. For a measurement `μ` with any finite alphabet and a density operator `ρ`, the inner
product `⟨μ(a), ρ⟩` is the real number `p(a)`, `p(a) ≥ 0`, and the `p(a)` sum to `1`. -/
def Probabilities : Prop :=
  ∀ (ι α : Type) [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ), IsMeasurement μ → IsDensity ρ →
    (∀ a, hsInner (μ a) ρ = (outcomeProb μ ρ a : ℂ) ∧ 0 ≤ outcomeProb μ ρ a) ∧
    ∑ a, outcomeProb μ ρ a = 1

/-- **TQI Theorem 3.4 (Holevo–Helstrom), p. 128.** "Let `X` be a complex Euclidean space, let
`ρ₀, ρ₁ ∈ D(X)` be density operators, and let `λ ∈ [0, 1]`. For every choice of a measurement
`μ : {0, 1} → Pos(X)`, it holds that (3.11)
`λ⟨μ(0), ρ₀⟩ + (1 − λ)⟨μ(1), ρ₁⟩ ≤ ½ + ½‖λρ₀ − (1 − λ)ρ₁‖₁`. Moreover, there exists a projective
measurement `μ : {0, 1} → Pos(X)` for which equality is achieved in (3.11)." -/
def HolevoHelstrom : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ₀ ρ₁ : Matrix ι ι ℂ) (lam : ℝ),
    IsDensity ρ₀ → IsDensity ρ₁ → 0 ≤ lam → lam ≤ 1 →
    (∀ μ : Fin 2 → Matrix ι ι ℂ, IsMeasurement μ →
      successProb lam μ ρ₀ ρ₁ ≤
        1 / 2 + 1 / 2 * traceNorm ((lam : ℂ) • ρ₀ - ((1 - lam : ℝ) : ℂ) • ρ₁)) ∧
    ∃ μ : Fin 2 → Matrix ι ι ℂ, IsProjective μ ∧
      successProb lam μ ρ₀ ρ₁ =
        1 / 2 + 1 / 2 * traceNorm ((lam : ℂ) • ρ₀ - ((1 - lam : ℝ) : ℂ) • ρ₁)

/-- **The block, first sentence**: "Given one copy of `ρ` or `σ` with equal prior probabilities, the
maximum probability of identifying which one it is equals `½ + ¼‖ρ − σ‖₁`." This is TQI Theorem 3.4
at `λ = ½`. The value is also `½ + ½D(ρ, σ)`, the last sentence of the block `tracedist`. -/
def EqualPriors : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ), IsDensity ρ → IsDensity σ →
    (∀ μ : Fin 2 → Matrix ι ι ℂ, IsMeasurement μ →
      successProb (1 / 2) μ ρ σ ≤ 1 / 2 + 1 / 4 * traceNorm (ρ - σ)) ∧
    (∃ μ : Fin 2 → Matrix ι ι ℂ, IsProjective μ ∧
      successProb (1 / 2) μ ρ σ = 1 / 2 + 1 / 4 * traceNorm (ρ - σ)) ∧
    1 / 2 + 1 / 4 * traceNorm (ρ - σ) = 1 / 2 + 1 / 2 * traceDist ρ σ

/-- **Tensor powers.** The entries of `ρ^{⊗n}` are the products `∏_i ρ(x_i, y_i)` (TQI (1.69)), and
`ρ^{⊗n}` is a density operator on `ℂ^{ι^n}` when `ρ` is one on `ℂ^ι` (a local derivation: the check
that the substitution of the block's second sentence makes sense). -/
def TensorPowers : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) (n : ℕ),
    (∀ x y : Fin n → ι, tensorPower ρ n x y = ∏ i, ρ (x i) (y i)) ∧
    (IsDensity ρ → IsDensity (tensorPower ρ n))

/-- **The block, second sentence**: "with `n` copies replace `ρ, σ` by `ρ^{⊗n}, σ^{⊗n}`". For every
`n`, the maximum over all measurements `μ : {0, 1} → Pos(ℂ^{ι^n})` of the whole `n`-copy system is
`½ + ¼‖ρ^{⊗n} − σ^{⊗n}‖₁`. The upper bound is Kimmel et al. (arXiv:1608.00281v1) Eq. (28): "the
maximum probability that we correctly identify `ρ` is at most [Hol73, Hel76]
`(1 + ½‖ρ(x)^{⊗n} − ρ(x + ε)^{⊗n}‖₁)/2`"; both parts are TQI Theorem 3.4 on the `n`-copy system. -/
def NCopies : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) (n : ℕ),
    IsDensity ρ → IsDensity σ →
    (∀ μ : Fin 2 → Matrix (Fin n → ι) (Fin n → ι) ℂ, IsMeasurement μ →
      successProb (1 / 2) μ (tensorPower ρ n) (tensorPower σ n) ≤
        1 / 2 + 1 / 4 * traceNorm (tensorPower ρ n - tensorPower σ n)) ∧
    ∃ μ : Fin 2 → Matrix (Fin n → ι) (Fin n → ι) ℂ, IsProjective μ ∧
      successProb (1 / 2) μ (tensorPower ρ n) (tensorPower σ n) =
        1 / 2 + 1 / 4 * traceNorm (tensorPower ρ n - tensorPower σ n)

/-- The statement of item `HELSTROM`. -/
def Statement : Prop :=
  Probabilities ∧ HolevoHelstrom ∧ EqualPriors ∧ TensorPowers ∧ NCopies

end QCertBench.HELSTROM
