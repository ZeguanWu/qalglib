import QCertBench.MATPOWER.Model

/-!
# MATPOWER: powers of block-encoded Hermitian matrices (statement)

Item `MATPOWER` (`items/MATPOWER/ITEM.md`), library block `matpower`. The definitions are in
`QCertBench.MATPOWER.Model`. This file states; it proves nothing. `QCertBench.MATPOWER.Main` proves
`statement : Statement`.

## What is claimed (reading choices R1–R12 in `ITEM.md`)

CGJ (arXiv:1804.01973v2) Lemmas 9–10 (pp. 16, 56) with the steps of their proofs (App. A.1–A.2, pp. 53–57) that
CGJ proves: Lemma 50, Theorem 7, Lemma 52, Corollaries 54–55. Theorem 53 (= AGGW17 Theorem 40) is item SMOOTHHAM's
and is used, not stated, here (R8).

* Every `O(·)` is an explicit constant `C`, chosen before everything else. A logarithm in a bound is written so that
  its argument is at least `1`, with an additive constant (R5). Precisions are in `(0, 1)`.
* Costs are uses of the block-encoding `U` (with its inverse and controls); gate counts are not claimed (R6).
* The source's `δ = o(·)` is `δ ≤ ε/(C₀ · …)` with `C₀` chosen first (R4).
* Theorem 7 and Lemma 52 encode the Hermitian part of `U`'s block, one more ancilla than printed (R3).
* The ancilla counts of Corollaries 54–55 and Lemma 10 are those the proof gives (R7).
-/

namespace QCertBench.MATPOWER

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped Matrix.Norms.L2Operator

/-- **CGJ Lemma 50** (p. 53): for Hermitian `H, H'` and `t ∈ ℝ`, `‖e^{itH'} − e^{itH}‖ ≤ |t| ‖H' − H‖`. -/
def Lemma50 : Prop :=
  ∀ (s : ℕ) (H H' : Op s), H.IsHermitian → H'.IsHermitian → ∀ t : ℝ,
    ‖expI t H' - expI t H‖ ≤ |t| * ‖H' - H‖

/-- **CGJ Theorem 7** (block-Hamiltonian simulation, p. 54), with the Hermitian part of `U`'s block encoded first
(R3): if `U` is an `(α, a, δ)`-block-encoding of a Hermitian `H` with `2|t|δ ≤ ε`, the algorithm is a
`(1, a + 3, ε)`-block-encoding of `e^{itH}`, with `O(α|t| + log(1/ε))` uses of `U`. -/
def Theorem7 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (a s : ℕ) (α t ε : ℝ), 0 < α → 0 < ε → ε < 1 →
    ∃ A : Alg (a + s) ((a + 3) + s),
      (A.uses : ℝ) ≤ C * (α * |t| + Real.log (1 / ε) + 1) ∧
      ∀ (H : Op s) (U : Op (a + s)) (δ : ℝ), H.IsHermitian → IsBlockEncoding α a δ H U →
        2 * |t| * δ ≤ ε → IsBlockEncoding 1 (a + 3) ε (expI t H) (A.eval U)

/-- **CGJ Lemma 52** (p. 54): if `U` is an `(α, a, δ)`-block-encoding of a Hermitian `H` with
`8(J + 1)² 2^J |γ| δ ≤ ε`, the algorithm is a `(1, a + 3, ε)`-block-encoding of the controlled
`(2^J, γ)`-simulation of `H` (Definition 51), with `O(α 2^J |γ| + J log(J/ε))` uses of `U`. -/
def Lemma52 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (a s J : ℕ) (α γ ε : ℝ), 0 < α → 0 < ε → ε < 1 →
    ∃ A : Alg (a + s) ((a + 3) + ((J + 1) + s)),
      (A.uses : ℝ) ≤ C * (α * 2 ^ J * |γ| + (J + 1) * (Real.log ((J + 1) / ε) + 1)) ∧
      ∀ (H : Op s) (U : Op (a + s)) (δ : ℝ), H.IsHermitian → IsBlockEncoding α a δ H U →
        8 * (J + 1) ^ 2 * 2 ^ J * |γ| * δ ≤ ε →
        IsBlockEncoding 1 (a + 3) ε (ctrlSim J γ H) (A.eval U)

/-- **CGJ Corollary 54** (p. 55), without its gate count: for `κ ≥ 2` and `c > 0` there are `M = 2^J` with
`M = O(κ max(1, c) log(κ^c/ε))`, `γ = O(1)`, and an algorithm with at most one use of `V` such that, for every `H`
with `I/κ ⪯ H ⪯ I` and every `(1, a, ε/(4κ^c))`-block-encoding `V` of the controlled `(M, γ)`-simulation of `H`,
it is a `(2κ^c, b, ε)`-block-encoding of `H^{−c}`, with `b = a + O(log(κ max(1, c) log(κ^c/ε)))` (R7). -/
def Corollary54 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (a s : ℕ) (κ c ε : ℝ), 2 ≤ κ → 0 < c → 0 < ε → ε < 1 →
    ∃ (J : ℕ) (γ : ℝ) (b : ℕ) (A : Alg (a + ((J + 1) + s)) (b + s)),
      (2 : ℝ) ^ J ≤ C * κ * max 1 c * (Real.log (κ ^ c / ε) + 1) ∧ |γ| ≤ C ∧
      (b : ℝ) ≤ a + C * (Real.log (κ * max 1 c * (Real.log (κ ^ c / ε) + 1)) + 1) ∧
      A.uses ≤ 1 ∧
      ∀ (H : Op s) (V : Op (a + ((J + 1) + s))), H.IsHermitian → Sandwiched κ H →
        IsBlockEncoding 1 a (ε / (4 * κ ^ c)) (ctrlSim J γ H) V →
        IsBlockEncoding (2 * κ ^ c) b ε (hpow H (-c)) (A.eval V)

/-- **CGJ Corollary 55** (p. 56), without its gate count: for `κ ≥ 2` and `c ∈ (0, 1]` there are `M = 2^J` with
`M = O(κ log(1/ε))`, `γ = O(1)`, and an algorithm with at most one use of `V` such that, for every `H` with
`I/κ ⪯ H ⪯ I` and every `(1, a, ε/4)`-block-encoding `V` of the controlled `(M, γ)`-simulation of `H`, it is a
`(2, b, ε)`-block-encoding of `H^c`, with `b = a + O(log(κ log(1/ε)))` (R7). -/
def Corollary55 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (a s : ℕ) (κ c ε : ℝ), 2 ≤ κ → 0 < c → c ≤ 1 → 0 < ε → ε < 1 →
    ∃ (J : ℕ) (γ : ℝ) (b : ℕ) (A : Alg (a + ((J + 1) + s)) (b + s)),
      (2 : ℝ) ^ J ≤ C * κ * (Real.log (1 / ε) + 1) ∧ |γ| ≤ C ∧
      (b : ℝ) ≤ a + C * (Real.log (κ * (Real.log (1 / ε) + 1)) + 1) ∧
      A.uses ≤ 1 ∧
      ∀ (H : Op s) (V : Op (a + ((J + 1) + s))), H.IsHermitian → Sandwiched κ H →
        IsBlockEncoding 1 a (ε / 4) (ctrlSim J γ H) V →
        IsBlockEncoding 2 b ε (hpow H c) (A.eval V)

/-- **CGJ Lemma 9** (pp. 16, 56): for `c > 0` and `κ ≥ 2` there is an algorithm, chosen from `a, s, c, κ, α, ε`,
such that for every Hermitian `H` with `I/κ ⪯ H ⪯ I` and every `(α, a, δ)`-block-encoding `U` of `H` with
`δ ≤ ε/(C₀ κ^{1+c}(1 + c) log³(κ^{1+c}/ε))`, it is a `(2κ^c, b, ε)`-block-encoding of `H^{−c}`, with
`b = a + O(log(κ^{1+c} log(1/ε)))` and `O(ακ(1 + c) log²(κ^{1+c}/ε))` uses of `U`. -/
def Lemma9 : Prop :=
  ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
    ∀ (a s : ℕ) (c κ α ε : ℝ), 0 < c → 2 ≤ κ → 0 < α → 0 < ε → ε < 1 →
      ∃ (b : ℕ) (A : Alg (a + s) (b + s)),
        (b : ℝ) ≤ a + C * (Real.log (κ ^ (1 + c) * (Real.log (1 / ε) + 1)) + 1) ∧
        (A.uses : ℝ) ≤ C * α * κ * (1 + c) * Real.log (κ ^ (1 + c) / ε) ^ 2 ∧
        ∀ (H : Op s) (U : Op (a + s)) (δ : ℝ), H.IsHermitian → Sandwiched κ H →
          IsBlockEncoding α a δ H U →
          δ ≤ ε / (C₀ * κ ^ (1 + c) * (1 + c) * Real.log (κ ^ (1 + c) / ε) ^ 3) →
          IsBlockEncoding (2 * κ ^ c) b ε (hpow H (-c)) (A.eval U)

/-- **CGJ Lemma 10** (pp. 16, 56): for `c ∈ (0, 1]` and `κ ≥ 2` there is an algorithm, chosen from
`a, s, c, κ, α, ε`, such that for every Hermitian `H` with `I/κ ⪯ H ⪯ I` and every `(α, a, δ)`-block-encoding `U`
of `H` with `δ ≤ ε/(C₀ κ log³(κ/ε))`, it is a `(2, b, ε)`-block-encoding of `H^c`, with
`b = a + O(log(κ log(1/ε)))` (R7) and `O(ακ log²(κ/ε))` uses of `U`. -/
def Lemma10 : Prop :=
  ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
    ∀ (a s : ℕ) (c κ α ε : ℝ), 0 < c → c ≤ 1 → 2 ≤ κ → 0 < α → 0 < ε → ε < 1 →
      ∃ (b : ℕ) (A : Alg (a + s) (b + s)),
        (b : ℝ) ≤ a + C * (Real.log (κ * (Real.log (1 / ε) + 1)) + 1) ∧
        (A.uses : ℝ) ≤ C * α * κ * Real.log (κ / ε) ^ 2 ∧
        ∀ (H : Op s) (U : Op (a + s)) (δ : ℝ), H.IsHermitian → Sandwiched κ H →
          IsBlockEncoding α a δ H U →
          δ ≤ ε / (C₀ * κ * Real.log (κ / ε) ^ 3) →
          IsBlockEncoding 2 b ε (hpow H c) (A.eval U)

/-- **The statement of item `MATPOWER`.** -/
def Statement : Prop :=
  Lemma50 ∧ Theorem7 ∧ Lemma52 ∧ Corollary54 ∧ Corollary55 ∧ Lemma9 ∧ Lemma10

end QCertBench.MATPOWER
