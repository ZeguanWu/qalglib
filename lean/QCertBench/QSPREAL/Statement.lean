import QCertBench.QSPCHAR.Statement

/-!
# QSPREAL: real quantum signal processing (statement)

Item `QSPREAL` (`items/QSPREAL/ITEM.md`), library block `qspreal`. This file states; it proves
nothing. `QCertBench.QSPREAL.Main` states `statement : Statement`, which step 3 proves.

## Source

A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond:
exponential improvements for quantum matrix arithmetics*, arXiv:1806.01838v1 (library source
`GSLW`, registry key `arxiv:1806.01838`), §3.1, pp. 12–14.

* **Definition 7** (p. 12). For all `x ∈ [−1, 1]`, `R(x) := [[x, √(1−x²)], [√(1−x²), −x]]`. (13)
* **Corollary 8** (pp. 12–13). "Let `P ∈ ℂ[x]` be a degree-`d` polynomial, such that
  `P` has parity-(`d mod 2`); `∀x ∈ [−1, 1] : |P(x)| ≤ 1`;
  `∀x ∈ (−∞, −1] ∪ [1, ∞) : |P(x)| ≥ 1`; if `d` is even, then `∀x ∈ ℝ : P(ix)P*(ix) ≥ 1`.
  Then there exists `Φ ∈ ℝ^d` such that `∏_{j=1}^d (e^{iφⱼσ_z}R(x)) = [[P(x), ·], [·, ·]]`. (14)
  Moreover for `x ∈ {−1, 1}` we have that `P(x) = x^d ∏_{j=1}^d e^{iφⱼ}`, and for `d` even
  `P(0) = e^{−i∑_{j=1}^d (−1)^j φⱼ}`."
* **The proof of Corollary 8** (p. 13) starts from Theorem 4 "for some `d ≥ 1`", with the product
  (15) `e^{iφ'₀σ_z} ∏_{j=1}^d (W(x)e^{iφ'ⱼσ_z}) = [[P(x), ·], [·, ·]]`. It "observes"
  `W(x) = i e^{−iπ/4 σ_z} R(x) e^{iπ/4 σ_z}` (16), and chooses
  `φ₁ := φ'₀ + φ'_d + (d−1)π/2` and `φⱼ := φ'_{j−1} − π/2` for `j ∈ {2, …, d}`.
* **Lemma 9** (p. 13). "Let `T_d ∈ ℝ[x]` be the `d`-th Chebyshev polynomial of the first kind. Let
  `Φ ∈ ℝ^d` be such that `φ₁ = (1 − d)π/2`, and for all `i ∈ [d] ∖ {1}` let `φᵢ := π/2`. Using this
  `Φ` in equation (14) we get that `P = T_d`." Its proof: "One can prove this, e.g., by induction
  using the substitution `x := cos(θ)`."
* **Corollary 10** (p. 14). "Let `P_ℜ(x) ∈ ℝ[x]` be a degree-`d` polynomial for some `d ≥ 1`, such
  that `P_ℜ` has parity-(`d mod 2`), and for all `x ∈ [−1, 1]`: `|P_ℜ(x)| ≤ 1`. Then there exists
  `P ∈ ℂ[x]` that satisfies the requirements of Corollary 8. Moreover, given `P_ℜ(x)` and `δ ≥ 0`
  we can find a `P` and a corresponding `Φ`, such that `|ℜ[P] − P_ℜ| ≤ δ` for all `x ∈ [−1, 1]`,
  using a classical computer in time `𝒪(poly(d, log(1/δ)))`."

Formulas checked against rendered PDF pages on 2026-10-31 (pp. 12–14).

## Where the statement differs from the print (each point is a reading choice in `ITEM.md`)

* **Printed (16) is false** (issue QSPR-1). At `x = 1` its left side is `W(1) = 1`, and its right
  side is `i · diag(1, −1) ≠ 1` (`Sanity.printed_16_false`). The display after (16) and the final
  choice of `Φ` both use `e^{−iπ/4 σ_z}` on the right as well, so `Relation16` states
  `W(x) = i e^{−iπ/4 σ_z} R(x) e^{−iπ/4 σ_z}`, which is what the proof supports.
* **Corollary 8 at `d = 0` is false as printed** (issue QSPR-2). `P = i` meets every requirement
  with `d = 0`, and the empty product has top-left entry `1` (`Sanity.corollary8_false_at_zero`).
  The proof says "for some `d ≥ 1`", so `Corollary8` assumes `1 ≤ d`.
* **Corollary 10's running time stays out** (rule 5, issue QSPR-3). The source's proof only refers
  to the remark on p. 12 that root finding "is fortunately well studied"; it analyses neither the
  propagation of the root-finding error through Theorems 3–5 nor the precision of `Φ`. So the
  statement gives existence: exact `ℜ[P] = P_ℜ`, with `Φ` for that `P`.
* **`ℜ[P] = P_ℜ` in Corollary 10.** The printed existence sentence does not name it, and without
  it the sentence would not depend on `P_ℜ`. The block, the "Moreover" and the appeal to Theorem 5
  all mean it, so it is stated (issue QSPR-4).

## Model

* `2 × 2` complex matrices, with `W`, `phase` (`e^{iφσ_z}`), `qspProd`, `IsRePart`, `HasParity`,
  `conjPoly` and `CondP` from the accepted item `QSPCHAR` (frozen), not redefined.
* `Φ : Fin d → ℝ` is `(φ₁, …, φ_d)`, with Lean's `j` being the source's `j + 1`. `reflProd` runs
  from `j = 1` on the left to `j = d` on the right.
* (14) claims only the top-left entry, since the other entries are printed as dots.
* "Degree-`d`" is `P.natDegree = d`. `Requirements` adds it to `QSPCHAR`'s `CondP`, whose own degree
  clause `P.degree ≤ d` is then implied.
* `T_d` is Mathlib's `Polynomial.Chebyshev.T ℝ (d : ℤ)`.

Auto-approved 2026-10-31 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.QSPREAL

open Polynomial Complex Set
open QCertBench.QSPCHAR

/-! ### Definition 7 and the product (14) -/

/-- **GSLW Definition 7**, (13): `R(x) := [[x, √(1−x²)], [√(1−x²), −x]]`, used for
`x ∈ [−1, 1]`. -/
noncomputable def R (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x : ℂ), ((√(1 - x ^ 2) : ℝ) : ℂ); ((√(1 - x ^ 2) : ℝ) : ℂ), -(x : ℂ)]

/-- The left-hand side of GSLW (14): `∏_{j=1}^d (e^{iφⱼσ_z}R(x))`, with `j = 1` on the left and
`j = d` on the right. -/
noncomputable def reflProd {d : ℕ} (Φ : Fin d → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (List.ofFn fun j : Fin d => phase (Φ j) * R x).prod

/-- GSLW (14) for `Φ` and `P`: at every `x ∈ [−1, 1]`, the top-left entry of the product is
`P(x)`. -/
def Achieves {d : ℕ} (Φ : Fin d → ℝ) (P : ℂ[X]) : Prop :=
  ∀ x ∈ Icc (-1 : ℝ) 1, reflProd Φ x 0 0 = P.eval (x : ℂ)

/-- The requirements of GSLW Corollary 8 on `P` for `d`: degree `d`, parity `d`, `|P| ≤ 1` on
`[−1, 1]`, `|P| ≥ 1` outside, and if `d` is even, `P(ix)P*(ix) ≥ 1` on `ℝ`. These are `QSPCHAR`'s
`CondP d P` with the exact degree. -/
def Requirements (d : ℕ) (P : ℂ[X]) : Prop :=
  P.natDegree = d ∧ CondP d P

/-! ### The conversion in the proof of Corollary 8 -/

/-- The source's choice of `Φ` from `Φ' = (φ'₀, …, φ'_d)`: `φ₁ := φ'₀ + φ'_d + (d−1)π/2` and
`φⱼ := φ'_{j−1} − π/2` for `j ∈ {2, …, d}`. Lean's `j` is the source's `j + 1`, so the source's
`φ'_{j−1}` is `Φ' j.castSucc`. -/
noncomputable def convPhases {d : ℕ} (Φ' : Fin (d + 1) → ℝ) : Fin d → ℝ := fun j =>
  if (j : ℕ) = 0 then Φ' 0 + Φ' (Fin.last d) + ((d : ℝ) - 1) * (Real.pi / 2)
  else Φ' j.castSucc - Real.pi / 2

/-- **GSLW (16), corrected.** `W(x) = i e^{−iπ/4 σ_z} R(x) e^{−iπ/4 σ_z}` on `[−1, 1]`. The print
has `e^{iπ/4 σ_z}` on the right, which is false (issue QSPR-1). -/
def Relation16 : Prop :=
  ∀ x ∈ Icc (-1 : ℝ) 1,
    W x = I • (phase (-(Real.pi / 4)) * R x * phase (-(Real.pi / 4)))

/-- **The step from (15) to (14).** For `d ≥ 1` and every `Φ' ∈ ℝ^{d+1}`, the top-left entry of
GSLW's product (15), `e^{iφ'₀σ_z} ∏_{j=1}^d (W(x)e^{iφ'ⱼσ_z})`, is the top-left entry of (14) with
the source's `Φ`. -/
def Conversion : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (Φ' : Fin (d + 1) → ℝ), ∀ x ∈ Icc (-1 : ℝ) 1,
    qspProd Φ' x 0 0 = reflProd (convPhases Φ') x 0 0

/-! ### Corollary 8 -/

/-- **GSLW Corollary 8,** first part, for `d ≥ 1` (false at `d = 0`, issue QSPR-2): a `P` meeting
the requirements is achieved by some `Φ ∈ ℝ^d`. -/
def Corollary8 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ P : ℂ[X], Requirements d P → ∃ Φ : Fin d → ℝ, Achieves Φ P

/-- **GSLW Corollary 8, "Moreover",** for every `Φ` and `P` related by (14), as the printed proof
shows: `P(x) = x^d ∏_{j=1}^d e^{iφⱼ}` for `x ∈ {−1, 1}`, and `P(0) = e^{−i∑_{j=1}^d (−1)^j φⱼ}` for
`d` even. The source's `(−1)^j` is `(−1)^(j + 1)` for Lean's `j`. -/
def Corollary8Values : Prop :=
  ∀ (d : ℕ) (Φ : Fin d → ℝ) (P : ℂ[X]), Achieves Φ P →
    (∀ x : ℝ, (x = -1 ∨ x = 1) →
      P.eval (x : ℂ) = (x : ℂ) ^ d * ∏ j : Fin d, exp ((Φ j : ℂ) * I)) ∧
    (Even d →
      P.eval 0 = exp (-(I * ((∑ j : Fin d, (-1 : ℝ) ^ ((j : ℕ) + 1) * Φ j : ℝ) : ℂ))))

/-! ### Lemma 9 -/

/-- The phases of GSLW Lemma 9: `φ₁ = (1 − d)π/2`, and `φᵢ := π/2` for `i ∈ [d] ∖ {1}`. -/
noncomputable def chebPhases (d : ℕ) : Fin d → ℝ := fun j =>
  if (j : ℕ) = 0 then (1 - (d : ℝ)) * (Real.pi / 2) else Real.pi / 2

/-- **GSLW Lemma 9.** For `d ≥ 1` and `x ∈ [−1, 1]`, these phases in (14) give the top-left entry
`T_d(x)`. -/
def Lemma9 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ x ∈ Icc (-1 : ℝ) 1,
    reflProd (chebPhases d) x 0 0 = (((Polynomial.Chebyshev.T ℝ (d : ℤ)).eval x : ℝ) : ℂ)

/-! ### Corollary 10 -/

/-- **GSLW Corollary 10,** existence. For `d ≥ 1` and a real `P_ℜ` of degree `d` and parity `d` with
`|P_ℜ| ≤ 1` on `[−1, 1]`, some `P ∈ ℂ[x]` has `ℜ[P] = P_ℜ` exactly, meets the requirements of
Corollary 8, and is achieved by some `Φ ∈ ℝ^d`. The running time `𝒪(poly(d, log(1/δ)))` is not
stated (rule 5, issue QSPR-3). -/
def Corollary10 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ Pt : ℝ[X], Pt.natDegree = d → HasParity Pt (d : ℤ) →
    (∀ x ∈ Icc (-1 : ℝ) 1, |Pt.eval x| ≤ 1) →
    ∃ P : ℂ[X], IsRePart Pt P ∧ Requirements d P ∧ ∃ Φ : Fin d → ℝ, Achieves Φ P

/-! ### The statement -/

/-- The statement of item `QSPREAL`: GSLW (16) corrected, the step from (15) to (14), Corollary 8
with its "Moreover", Lemma 9, and the existence part of Corollary 10. -/
def Statement : Prop :=
  Relation16 ∧ Conversion ∧ Corollary8 ∧ Corollary8Values ∧ Lemma9 ∧ Corollary10

end QCertBench.QSPREAL
