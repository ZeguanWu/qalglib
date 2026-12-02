import QCertBench.APPROXMONO.Statement

/-!
# APPROXEXP: approximating the exponential (statement)

Item `APPROXEXP` (`items/APPROXEXP/ITEM.md`), library block `approxexp`. This file states; it proves
nothing. `QCertBench.APPROXEXP.Main` states `statement : Statement`, which step 3 proves.

## The sources

S. Sachdeva, N. K. Vishnoi, *Faster algorithms via approximation theory*, Found. Trends Theor. Comput.
Sci. 9(2) (2013), 125–210 (`SV14`), Chapter 4, in the authors' PDF pp. 25–28: Theorem 4.1, the definition
of `q_{λ,t,d}`, Lemma 4.2 with its proof, and the proof of Theorem 4.1.

A. Gilyén, Y. Su, G. H. Low, N. Wiebe, arXiv:1806.01838v1 (`GSLW`), Corollary 64, p. 54, quoted from `SV14`.

Lemma 4.2, as printed: "For every `λ > 0` and `δ ∈ (0, 1/2]`, we can choose `t = O(max{λ, log 1/δ})` and
`d = O(√(t log 1/δ))` such that the polynomial `q_{λ,t,d}` defined above, `δ`-approximates the function
`e^{−λ−λx}` over the interval `[−1, 1]`, i.e., `sup_{x∈[−1,1]} |e^{−λ−λx} − q_{λ,t,d}(x)| ≤ δ`."

Theorem 4.1, as printed: "For every `b > 0`, and `0 < δ ≤ 1`, there exists a polynomial `r_{b,δ}` that
satisfies `sup_{x∈[0,b]} |e^{−x} − r_{b,δ}(x)| ≤ δ`, and has degree `O(√(max{b, log 1/δ} · log 1/δ))`."

Corollary 64, as printed: "Let `β ∈ ℝ₊` and `ε ∈ (0, 1/2]`. There exists an efficiently constructable
polynomial `P ∈ ℝ[x]` such that `‖e^{−β(1−x)} − P(x)‖_{[−1,1]} ≤ ε`, and the degree of `P` is
`O(√(max[β, log(1/ε)] log(1/ε)))`."

## Model (each point is a reading choice in `ITEM.md`)

* `q lam t d` is the printed `q_{λ,t,d} = e^{−λ} ∑_{i=0}^t ((−λ)^i / i!) p_{i,d}`, with `p_{i,d}` the accepted
  `QCertBench.APPROXMONO.p` (R1).
* Each `O(·)` is a constant `∃ C`, chosen before every parameter and uniform over the whole printed range,
  including small `λ`, `β`, `b` and `δ = 1/2` (R2). `log` is the natural logarithm (R3).
* Lemma 4.2's "we can choose" is `∃ t d`, chosen after `λ, δ`. The proof's own choice
  `t = ⌈max{λe², log 2/δ}⌉`, `d = ⌈√(2t log 4/δ)⌉` and its bound `2e^{−d²/2t} + e^{−λ−t}` (for `t ≥ λe²`) are
  stated too: `Lemma42Choice`, `Lemma42Bound` (R4).
* The degree is `natDegree`, cast to `ℝ` to compare with the `O` bound; a degree "at most" (R5).
* `sup_{x∈I} |…| ≤ δ` and `‖…‖_{[−1,1]} ≤ ε` are `∀ x ∈ I, |…| ≤ δ`, as in `APPROXMONO` (R6). Nothing is claimed
  outside the interval.
* **Theorem 4.1 has `δ ∈ (0, 1/2]`, not the printed `(0, 1]`** (R7). Its proof takes `t, d` from Lemma 4.2,
  which has `δ ≤ 1/2` only, so the source proves nothing for `δ ∈ (1/2, 1]`. That part is left out under
  rule 5 (issue APPROXEXP-1; `Sanity` has the one-line derivation).
* Corollary 64's `β ∈ ℝ₊` is `β > 0` (R8). Its polynomial needs the reflection `x ↦ −x` of Lemma 4.2's, which
  neither paper writes out: a local step (R9).
* "Efficiently constructable" (Corollary 64) has no proof in either paper and is not stated (R10). The
  remarks of `SV14` on other intervals, and the Notes, are not stated either (R11).
-/

namespace QCertBench.APPROXEXP

open Polynomial QCertBench.APPROXMONO

noncomputable section

/-- **`q_{λ,t,d}`** (`SV14` Chapter 4, before Lemma 4.2): `e^{−λ} ∑_{i=0}^t ((−λ)^i / i!) p_{i,d}`. -/
def q (lam : ℝ) (t d : ℕ) : ℝ[X] :=
  C (Real.exp (-lam)) * ∑ i ∈ Finset.range (t + 1), C ((-lam) ^ i / (i.factorial : ℝ)) * p i d

/-- The proof's choice `t = ⌈max{λe², log 2/δ}⌉` (`SV14`, the end of the proof of Lemma 4.2). -/
def chosenT (lam δ : ℝ) : ℕ := ⌈max (lam * Real.exp 2) (Real.log (2 / δ))⌉₊

/-- The proof's choice `d = ⌈√(2t log 4/δ)⌉` (`SV14`, the end of the proof of Lemma 4.2). -/
def chosenD (lam δ : ℝ) : ℕ := ⌈Real.sqrt (2 * (chosenT lam δ : ℝ) * Real.log (4 / δ))⌉₊

/-- **`SV14`, the sentence before Lemma 4.2:** `q_{λ,t,d}` has degree at most `d`. -/
def Degree : Prop :=
  ∀ (lam : ℝ) (t d : ℕ), (q lam t d).natDegree ≤ d

/-- **`SV14`, the proof of Lemma 4.2, the bound:** if `t ≥ λe²` then
`sup_{x∈[−1,1]} |e^{−λ−λx} − q_{λ,t,d}(x)| ≤ 2e^{−d²/2t} + e^{−λ−t}`. -/
def Lemma42Bound : Prop :=
  ∀ (lam : ℝ) (t d : ℕ), 0 < lam → lam * Real.exp 2 ≤ t → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
    |Real.exp (-lam - lam * x) - (q lam t d).eval x| ≤
      2 * Real.exp (-(d : ℝ) ^ 2 / (2 * t)) + Real.exp (-lam - t)

/-- **`SV14`, the proof of Lemma 4.2, the choice:** at `t = ⌈max{λe², log 2/δ}⌉` and
`d = ⌈√(2t log 4/δ)⌉`, `sup_{x∈[−1,1]} |e^{−λ−λx} − q_{λ,t,d}(x)| ≤ δ`. -/
def Lemma42Choice : Prop :=
  ∀ lam δ : ℝ, 0 < lam → 0 < δ → δ ≤ 1 / 2 → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
    |Real.exp (-lam - lam * x) - (q lam (chosenT lam δ) (chosenD lam δ)).eval x| ≤ δ

/-- **`SV14` Lemma 4.2:** for every `λ > 0` and `δ ∈ (0, 1/2]` we can choose `t = O(max{λ, log 1/δ})` and
`d = O(√(t log 1/δ))` such that `sup_{x∈[−1,1]} |e^{−λ−λx} − q_{λ,t,d}(x)| ≤ δ`. -/
def Lemma42 : Prop :=
  ∃ C₁ C₂ : ℝ, ∀ lam δ : ℝ, 0 < lam → 0 < δ → δ ≤ 1 / 2 →
    ∃ t d : ℕ,
      (t : ℝ) ≤ C₁ * max lam (Real.log (1 / δ)) ∧
      (d : ℝ) ≤ C₂ * Real.sqrt ((t : ℝ) * Real.log (1 / δ)) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Real.exp (-lam - lam * x) - (q lam t d).eval x| ≤ δ

/-- **`SV14` Theorem 4.1,** on the range its proof covers, `δ ∈ (0, 1/2]` (R7): there is a polynomial `r`
with `sup_{x∈[0,b]} |e^{−x} − r(x)| ≤ δ` and degree `O(√(max{b, log 1/δ} · log 1/δ))`. -/
def Theorem41 : Prop :=
  ∃ K : ℝ, ∀ b δ : ℝ, 0 < b → 0 < δ → δ ≤ 1 / 2 →
    ∃ r : ℝ[X],
      (r.natDegree : ℝ) ≤ K * Real.sqrt (max b (Real.log (1 / δ)) * Real.log (1 / δ)) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) b, |Real.exp (-x) - r.eval x| ≤ δ

/-- **`GSLW` Corollary 64,** without "efficiently constructable" (R10): for `β > 0` and `ε ∈ (0, 1/2]` there
is a real polynomial `P` with `‖e^{−β(1−x)} − P(x)‖_{[−1,1]} ≤ ε` and degree
`O(√(max[β, log(1/ε)] log(1/ε)))`. -/
def Corollary64 : Prop :=
  ∃ K : ℝ, ∀ β ε : ℝ, 0 < β → 0 < ε → ε ≤ 1 / 2 →
    ∃ P : ℝ[X],
      (P.natDegree : ℝ) ≤ K * Real.sqrt (max β (Real.log (1 / ε)) * Real.log (1 / ε)) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Real.exp (-β * (1 - x)) - P.eval x| ≤ ε

/-- **The target:** `SV14` Lemma 4.2 with the degree of `q_{λ,t,d}` and the bound and the choice of its proof,
`SV14` Theorem 4.1 on `δ ∈ (0, 1/2]`, and `GSLW` Corollary 64. -/
structure Statement : Prop where
  degree : Degree
  lemma42Bound : Lemma42Bound
  lemma42Choice : Lemma42Choice
  lemma42 : Lemma42
  theorem41 : Theorem41
  corollary64 : Corollary64

end

end QCertBench.APPROXEXP
