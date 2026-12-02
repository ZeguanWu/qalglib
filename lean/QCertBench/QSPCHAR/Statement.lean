import Mathlib

/-!
# QSPCHAR: which polynomials single-qubit QSP achieves (statement)

Item `QSPCHAR` (`items/QSPCHAR/ITEM.md`), library block `qspchar`. This file states; it proves
nothing. `QCertBench.QSPCHAR.Main` states `statement : Statement`, which step 3 proves.

## Source

A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond:
exponential improvements for quantum matrix arithmetics*, arXiv:1806.01838v1 (library source
`GSLW`, registry key `arxiv:1806.01838`), §3.1, pp. 8–12, with the notation of §2, pp. 6–7.

* **Notation (§2).** For `P(x) = ∑ⱼ aⱼxʲ ∈ ℂ[x]`, `P*(x) := ∑ⱼ aⱼ*xʲ` and
  `ℜ[P](x) := ∑ⱼ ℜ[aⱼ]xʲ`. `P` is *even* if all coefficients of odd powers are `0`, *odd* if all
  coefficients of even powers are `0`, and for `z ∈ ℤ`, `P` *has parity `z`* if `z` is even and
  `P` is even, or `z` is odd and `P` is odd.
* **`W(x)`** (p. 8): for `x ∈ [−1, 1]`, `W(x) := [[x, i√(1−x²)], [i√(1−x²), x]] = e^{i arccos(x)σ_x}`.
* **Theorem 3** (p. 8). Let `k ∈ ℕ`; there exists `Φ = (φ₀, …, φ_k) ∈ ℝ^{k+1}` such that for all
  `x ∈ [−1, 1]`:
  `e^{iφ₀σ_z} ∏_{j=1}^k (W(x)e^{iφⱼσ_z}) = [[P(x), iQ(x)√(1−x²)], [iQ*(x)√(1−x²), P*(x)]]` (3)
  if and only if `P, Q ∈ ℂ[x]` such that
  (i) `deg(P) ≤ k` and `deg(Q) ≤ k − 1`;
  (ii) `P` has parity-(`k mod 2`) and `Q` has parity-(`k − 1 mod 2`);
  (iii) `∀x ∈ [−1, 1] : |P(x)|² + (1 − x²)|Q(x)|² = 1`.
* **Theorem 4** (p. 10). Let `k ∈ ℕ` be fixed. Let `P ∈ ℂ[x]`; there exists some `Q ∈ ℂ[x]` such
  that `P, Q` satisfy (i)–(iii) of Theorem 3 if and only if `P` satisfies (i)–(ii) of Theorem 3
  and (iv.a) `∀x ∈ [−1, 1] : |P(x)| ≤ 1`; (iv.b) `∀x ∈ (−∞, −1] ∪ [1, ∞) : |P(x)| ≥ 1`;
  (iv.c) if `k` is even, then `∀x ∈ ℝ : P(ix)P*(ix) ≥ 1`.
  Similarly, let `Q ∈ ℂ[x]`; there exists some `P ∈ ℂ[x]` such that `P, Q` satisfy (i)–(iii) of
  Theorem 3 if and only if `Q` satisfies (i)–(ii) of Theorem 3 and
  (v.a) `∀x ∈ [−1, 1] : √(1−x²)|Q(x)| ≤ 1`; (v.b) if `k` is odd, then
  `∀x ∈ ℝ : (1 + x²)Q(ix)Q*(ix) ≥ 1`.
  *Proof as printed:* "⟹" for both parts; "⟸" for the first part with `k` odd only, and
  "The other cases can be proven similarly". So `Theorem4` below states "⟹" for both parts and
  "⟸" for the first part with `k` odd (rule 5; issue QSP-3).
* **Theorem 5** (p. 11). Let `k ∈ ℕ` be fixed. Let `P̃, Q̃ ∈ ℝ[x]`; there exists some
  `P, Q ∈ ℂ[x]` satisfying (i)–(iii) of Theorem 3 such that `P̃ = ℜ[P]`, `Q̃ = ℜ[Q]`, if and only
  if `P̃, Q̃` satisfy (i)–(ii) of Theorem 3 and (vi) `∀x ∈ [−1, 1] : P̃(x)² + (1 − x²)Q̃² ≤ 1`
  (printed `Q̃²`; `Q̃(x)²` is meant).
* **Lemma 6** (p. 11). Suppose that `A ∈ ℝ[x]` is an even polynomial such that `deg(A) ≤ 2k` and
  for all `x ∈ [−1, 1]` we have `A(x) ≥ 0`. Then there exist polynomials `B, C ∈ ℝ[x]` such that
  `A(x) = B²(x) + (1 − x²)C²(x)`, moreover `deg(B) ≤ k`, `deg(C) ≤ k − 1`, `B` has
  parity-(`k mod 2`) and `C` has parity-(`k − 1 mod 2`).

Formulas checked against rendered PDF pages on 2026-10-28 (pp. 6–12).

## Model (each point is a reading choice listed in `ITEM.md`)

* `2 × 2` complex matrices, `Matrix (Fin 2) (Fin 2) ℂ`. `W x` and `phase φ` (`e^{iφσ_z}`) are the
  explicit matrices; `Sanity.lean` proves they equal the matrix exponentials `e^{i arccos(x)σ_x}`
  and `e^{iφσ_z}`.
* `Φ : Fin (k + 1) → ℝ` is `(φ₀, …, φ_k)`. The product `∏_{j=1}^k` runs from `j = 1` on the left
  to `j = k` on the right.
* `P` and `Q` are quantified outside the "if and only if", for each `k`.
* `deg(Q) ≤ k − 1` is `Q.degree < k`: Mathlib's `degree` has `degree 0 = ⊥` (GSLW's `−∞`), so for
  `k = 0` it says `Q = 0`, as in GSLW's proof. `natDegree` would not do this.
* Parities are GSLW's §2 definitions, with the parity `k − 1` taken in `ℤ`.
* `|z|` is `‖z‖` on `ℂ`. The comparisons `P(ix)P*(ix) ≥ 1` and `(1 + x²)Q(ix)Q*(ix) ≥ 1` between
  complex numbers use Mathlib's order on `ℂ` (`open scoped ComplexOrder`): `1 ≤ z` means `z` is
  real and at least `1`.
* Only what GSLW prove is stated (rule 5): Theorem 4 as described above, and Theorem 5 for `ℜ`
  only (its parenthetical remark on `ℑ` has no proof).

Auto-approved 2026-10-28 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.QSPCHAR

open Polynomial Complex Set
open scoped ComplexOrder

/-! ### Notation of GSLW §2 -/

/-- `P*`, the polynomial with conjugated coefficients (GSLW §2, p. 6). -/
noncomputable def conjPoly (P : ℂ[X]) : ℂ[X] :=
  P.map (starRingEnd ℂ)

/-- `Pt = ℜ[P]`: the coefficients of `Pt` are the real parts of the coefficients of `P`
(GSLW §2, p. 6, `ℜ[P](x) := ∑ⱼ ℜ[aⱼ]xʲ`). -/
def IsRePart (Pt : ℝ[X]) (P : ℂ[X]) : Prop :=
  ∀ n : ℕ, Pt.coeff n = (P.coeff n).re

/-- `P` is even: all coefficients of odd powers of `x` are `0` (GSLW §2, p. 7). -/
def IsEvenPoly {R : Type*} [Semiring R] (P : R[X]) : Prop :=
  ∀ n : ℕ, Odd n → P.coeff n = 0

/-- `P` is odd: all coefficients of even powers of `x` are `0` (GSLW §2, p. 7). -/
def IsOddPoly {R : Type*} [Semiring R] (P : R[X]) : Prop :=
  ∀ n : ℕ, Even n → P.coeff n = 0

/-- `P` has parity `z ∈ ℤ`: `z` is even and `P` is even, or `z` is odd and `P` is odd
(GSLW §2, p. 7). -/
def HasParity {R : Type*} [Semiring R] (P : R[X]) (z : ℤ) : Prop :=
  (Even z ∧ IsEvenPoly P) ∨ (Odd z ∧ IsOddPoly P)

/-! ### The QSP product, GSLW §3.1 -/

/-- `e^{iφσ_z} = [[e^{iφ}, 0], [0, e^{−iφ}]]`. -/
noncomputable def phase (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (φ * I), 0; 0, exp (-(φ * I))]

/-- `W(x) := [[x, i√(1−x²)], [i√(1−x²), x]]` (GSLW p. 8), used for `x ∈ [−1, 1]`. -/
noncomputable def W (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x : ℂ), I * (√(1 - x ^ 2) : ℝ); I * (√(1 - x ^ 2) : ℝ), (x : ℂ)]

/-- The left-hand side of GSLW (3): `e^{iφ₀σ_z} ∏_{j=1}^k (W(x)e^{iφⱼσ_z})`, with `j = 1` on the
left and `j = k` on the right. -/
noncomputable def qspProd {k : ℕ} (Φ : Fin (k + 1) → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  phase (Φ 0) * (List.ofFn fun j : Fin k => W x * phase (Φ j.succ)).prod

/-- The right-hand side of GSLW (3):
`[[P(x), iQ(x)√(1−x²)], [iQ*(x)√(1−x²), P*(x)]]`. -/
noncomputable def qspMat (P Q : ℂ[X]) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![P.eval (x : ℂ), I * Q.eval (x : ℂ) * (√(1 - x ^ 2) : ℝ);
    I * (conjPoly Q).eval (x : ℂ) * (√(1 - x ^ 2) : ℝ), (conjPoly P).eval (x : ℂ)]

/-- Properties (i)–(iii) of GSLW Theorem 3 for `k`, `P`, `Q`:
(i) `deg(P) ≤ k` and `deg(Q) ≤ k − 1`; (ii) `P` has parity `k`, `Q` has parity `k − 1`;
(iii) `|P(x)|² + (1 − x²)|Q(x)|² = 1` for all `x ∈ [−1, 1]`. -/
def Props (k : ℕ) (P Q : ℂ[X]) : Prop :=
  (P.degree ≤ k ∧ Q.degree < k) ∧
  (HasParity P k ∧ HasParity Q ((k : ℤ) - 1)) ∧
  ∀ x ∈ Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1

/-! ### The four results -/

/-- **GSLW Theorem 3.** For every `k` and all `P, Q ∈ ℂ[x]`: some `Φ ∈ ℝ^{k+1}` gives (3) at
every `x ∈ [−1, 1]` if and only if `P, Q` satisfy (i)–(iii). -/
def Theorem3 : Prop :=
  ∀ (k : ℕ) (P Q : ℂ[X]),
    (∃ Φ : Fin (k + 1) → ℝ, ∀ x ∈ Icc (-1 : ℝ) 1, qspProd Φ x = qspMat P Q x) ↔ Props k P Q

/-- The right-hand side of GSLW Theorem 4, first part, for `k` and `P`: `P` satisfies its parts
of (i)–(ii) and (iv.a)–(iv.c). -/
def CondP (k : ℕ) (P : ℂ[X]) : Prop :=
  (P.degree ≤ k ∧ HasParity P k) ∧
  (∀ x ∈ Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ 1) ∧
  (∀ x ∈ Iic (-1 : ℝ) ∪ Ici 1, 1 ≤ ‖P.eval (x : ℂ)‖) ∧
  (Even k → ∀ x : ℝ, (1 : ℂ) ≤ P.eval (I * x) * (conjPoly P).eval (I * x))

/-- The right-hand side of GSLW Theorem 4, second part, for `k` and `Q`: `Q` satisfies its parts
of (i)–(ii) and (v.a)–(v.b). -/
def CondQ (k : ℕ) (Q : ℂ[X]) : Prop :=
  (Q.degree < k ∧ HasParity Q ((k : ℤ) - 1)) ∧
  (∀ x ∈ Icc (-1 : ℝ) 1, √(1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ≤ 1) ∧
  (Odd k → ∀ x : ℝ, (1 : ℂ) ≤ (1 + (x : ℂ) ^ 2) * Q.eval (I * x) * (conjPoly Q).eval (I * x))

/-- **GSLW Theorem 4, "⟹",** both parts, for every `k` (proved in GSLW for every case): if
`P, Q` satisfy (i)–(iii), then `P` satisfies `CondP k` and `Q` satisfies `CondQ k`. -/
def Theorem4Fwd : Prop :=
  ∀ k : ℕ,
    (∀ P : ℂ[X], (∃ Q : ℂ[X], Props k P Q) → CondP k P) ∧
    (∀ Q : ℂ[X], (∃ P : ℂ[X], Props k P Q) → CondQ k Q)

/-- **GSLW Theorem 4, "⟸", first part, `k` odd** (the case GSLW prove): if `CondP k P`, then
some `Q` makes `P, Q` satisfy (i)–(iii). The other three cases of "⟸" (first part with `k` even,
second part with either parity) are "can be proven similarly" in GSLW and are not stated here
(issue QSP-3, `ITEM.md`). -/
def Theorem4BwdOddP : Prop :=
  ∀ k : ℕ, Odd k → ∀ P : ℂ[X], CondP k P → ∃ Q : ℂ[X], Props k P Q

/-- **GSLW Theorem 4,** as far as GSLW prove it: "⟹" in all cases, "⟸" for the first part
with `k` odd. -/
def Theorem4 : Prop :=
  Theorem4Fwd ∧ Theorem4BwdOddP

/-- **GSLW Theorem 5.** For every `k` and all `Pt, Qt ∈ ℝ[x]`: some `P, Q ∈ ℂ[x]` with (i)–(iii)
have `Pt = ℜ[P]` and `Qt = ℜ[Q]` if and only if `Pt, Qt` satisfy (i)–(ii) and (vi). -/
def Theorem5 : Prop :=
  ∀ (k : ℕ) (Pt Qt : ℝ[X]),
    (∃ P Q : ℂ[X], Props k P Q ∧ IsRePart Pt P ∧ IsRePart Qt Q) ↔
      ((Pt.degree ≤ k ∧ Qt.degree < k) ∧ (HasParity Pt k ∧ HasParity Qt ((k : ℤ) - 1))) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, Pt.eval x ^ 2 + (1 - x ^ 2) * Qt.eval x ^ 2 ≤ 1

/-- **GSLW Lemma 6.** An even `A ∈ ℝ[x]` with `deg(A) ≤ 2k` and `A ≥ 0` on `[−1, 1]` is
`B² + (1 − x²)C²` with `deg(B) ≤ k`, `deg(C) ≤ k − 1`, `B` of parity `k`, `C` of parity `k − 1`. -/
def Lemma6 : Prop :=
  ∀ (k : ℕ) (A : ℝ[X]), IsEvenPoly A → A.degree ≤ (2 * k : ℕ) →
    (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ A.eval x) →
    ∃ B C : ℝ[X], A = B ^ 2 + (1 - X ^ 2) * C ^ 2 ∧
      B.degree ≤ k ∧ C.degree < k ∧ HasParity B k ∧ HasParity C ((k : ℤ) - 1)

/-- The statement of item `QSPCHAR`: GSLW Theorem 3, Theorem 4 as far as GSLW prove it,
Theorem 5 and Lemma 6. -/
def Statement : Prop :=
  Theorem3 ∧ Theorem4 ∧ Theorem5 ∧ Lemma6

end QCertBench.QSPCHAR
