import Mathlib

/-!
# APPROXTAYLOR: bounded polynomial approximations from local Taylor series (statement)

Item `APPROXTAYLOR` (`items/APPROXTAYLOR/ITEM.md`), library block `approxtaylor`. This file states; it
proves nothing. `QCertBench.APPROXTAYLOR.Main` states `statement : Statement`, which step 3 proves.

## The source

A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond: exponential
improvements for quantum matrix arithmetics*, arXiv:1806.01838v1 (`GSLW`), Corollary 66 with its proof
(pp. 54–55) and Theorem 68 with its proof (pp. 56–57).

Printed, Corollary 66: "Let `x₀ ∈ [−1, 1]`, `r ∈ (0, 2]`, `δ ∈ (0, r]` and let
`f : [−x₀ − r − δ, x₀ + r + δ] → ℂ` and be such that `f(x₀ + x) = ∑_{ℓ=0}^∞ a_ℓ x^ℓ` for all
`x ∈ [−r − δ, r + δ]`. Suppose `B > 0` is such that `∑_{ℓ=0}^∞ (r + δ)^ℓ |a_ℓ| ≤ B`. Let
`ε ∈ (0, 1/(2B)]`, then there is an efficiently computable polynomial `P ∈ ℂ[x]` of degree
`O((1/δ) log(B/ε))` such that
`‖f(x) − P(x)‖_{[x₀−r, x₀+r]} ≤ ε` (62),
`‖P(x)‖_{[−1,1]} ≤ ε + ‖f(x)‖_{[x₀−r−δ/2, x₀+r+δ/2]} ≤ ε + B` (63),
`‖P(x)‖_{[−1,1]∖[x₀−r−δ/2, x₀+r+δ/2]} ≤ ε` (64)."

Printed, Theorem 68: "Let `J ∈ ℕ`, `(x_j, r_j, δ_j) ∈ [−1, 1]^J × (0, 2]^J × (0, 1]^J`, such that
`x_j : j ∈ [J]` is monotone increasing, and `δ_j ≤ r_j` for all `j ∈ [J]`. Let
`I := ⋃_{j∈[J]} [x_j − r_j, x_j + r_j]` be the union of the intervals `[x_j − r_j, x_j + r_j]`, and
suppose that for all `i < j ∈ [J]` such that `j − i ≥ 2` we have that `r_j + r_j < x_j − x_j`. Let
`δ = min[min_{j∈[J]} δ_j, min_{j∈[J−1]} |x_{j+1} − x_j − (r_{j+1} + r_j)|]`. Let
`f : I + [−δ/2, δ/2] → ℂ`, `B ∈ ℝ₊` be such that for all `j ∈ [J]` we have
`f(x_j + x) = ∑_{k=0}^∞ a_k^{(j)} x^k` for all `x ∈ [x_j − r_j − δ_j/2, x_j + r_j + δ_j/2]` and
`∑_{k=0}^∞ (r_j + δ_j)^k |a_k^{(j)}| ≤ B`. Let `ε ∈ (0, 1/(2BJ)]`, then there is an efficiently
computable polynomial `P ∈ ℂ[x]` of degree `O((J/δ) log(BJ/ε))` such that
`‖f(x) − P(x)‖_I ≤ ε`, `‖P(x)‖_{[−1,1]} ≤ ‖f(x)‖_{I+[−δ/2,δ/2]}`,
`‖P(x)‖_{[−1,1]∖(I+[−δ/2,δ/2])} ≤ ε`."

## Model (each point is a reading choice in `ITEM.md`)

* `f : ℝ → ℂ`; only its values on the printed domain matter. Corollary 66's domain
  `[−x₀ − r − δ, x₀ + r + δ]` is a misprint for `[x₀ − r − δ, x₀ + r + δ]`, the interval the proof maps onto
  `[−1, 1]` (R2, APPROXTAYLOR-1).
* The series: `a : ℕ → ℂ`; "`∑_ℓ (r + δ)^ℓ |a_ℓ| ≤ B`" says the series converges and its sum is at most `B`
  (`LocalTaylor`) (R3).
* `‖g‖_S ≤ v` is pointwise on `S`. The maximum `‖f‖_S` in a bound enters as "every bound `M` on `‖f‖` over
  `S`", as in `APPROXSIGN` (R4). The second inequality of (63) is its own clause.
* Each `O(·)` is a constant `C`, chosen before every other quantity, uniform over the stated range; "degree"
  is `natDegree`; `log` is natural. **The printed `(1/δ) log(B/ε)` is read as `(1/δ) max(1, log(B/ε))`**,
  and `(J/δ) log(BJ/ε)` as `(J/δ) max(1, log(BJ/ε))` (R5, R14, APPROXTAYLOR-9): for `ε > B`, which the range
  `ε ≤ 1/(2B)` allows when `B < 1/√2`, `log(B/ε) < 0` and no polynomial has negative degree
  (`Sanity.printed_corollary66_false`). For `B/ε ≥ e` the bound is the printed one.
* (62) and Theorem 68's first bound hold on the whole printed intervals, also where they leave `[−1, 1]`
  (R6, R13).
* "Efficiently computable" is left out (R7).
* Theorem 68 (R8–R12): indices `0, …, J − 1` for `[J]`, `J ≥ 1`; "monotone increasing" is `x_j ≤ x_{j+1}`;
  the misprinted `r_j + r_j < x_j − x_j` is read `r_i + r_j < x_j − x_i` (APPROXTAYLOR-3); `δ` is the least
  element of the printed set, and `δ > 0` is explicit; the series identity holds on
  `[x_j − r_j − δ_j/2, x_j + r_j + δ_j/2]`, measured from `x_j`, where `f` is defined, that is, intersected
  with `I + [−δ/2, δ/2]` (APPROXTAYLOR-4). **Added hypothesis** (R10, APPROXTAYLOR-5): the left ends
  `x_j − r_j` and the right ends `x_j + r_j` are nondecreasing. Without it an interval can lie inside its
  neighbour, and the source's proof does not cover that case.
* `I + [−w, w] = ⋃_j [x_j − r_j − w, x_j + r_j + w]` is `unionIcc J x r w` (`Sanity.unionIcc_eq_add`).
-/

namespace QCertBench.APPROXTAYLOR

open Polynomial

noncomputable section

/-! ### Corollary 66 -/

/-- The hypotheses of `GSLW` Corollary 66 on `f`, with `ρ = r + δ`: `∑_ℓ ρ^ℓ |a_ℓ|` converges and is at
most `B`, and `f(x₀ + x) = ∑_ℓ a_ℓ x^ℓ` for every `x ∈ [−ρ, ρ]`. -/
def LocalTaylor (x₀ ρ B : ℝ) (f : ℝ → ℂ) (a : ℕ → ℂ) : Prop :=
  Summable (fun ℓ : ℕ => ‖a ℓ‖ * ρ ^ ℓ) ∧ ∑' ℓ : ℕ, ‖a ℓ‖ * ρ ^ ℓ ≤ B ∧
    ∀ x ∈ Set.Icc (-ρ) ρ, f (x₀ + x) = ∑' ℓ : ℕ, a ℓ * (x : ℂ) ^ ℓ

/-- **`GSLW` (arXiv:1806.01838v1) Corollary 66** (R2–R7; "efficiently computable" left out): for
`x₀ ∈ [−1, 1]`, `r ∈ (0, 2]`, `δ ∈ (0, r]`, `f` with a local Taylor series at `x₀` as above, `B > 0` and
`ε ∈ (0, 1/(2B)]`, there is `P ∈ ℂ[x]` of degree `O((1/δ) max(1, log(B/ε)))` with
(62) `|f(x) − P(x)| ≤ ε` on `[x₀ − r, x₀ + r]`;
(63) `|P(x)| ≤ ε + M` on `[−1, 1]` for every bound `M` on `|f|` over `[x₀ − r − δ/2, x₀ + r + δ/2]`, and
`|f| ≤ B` there;
(64) `|P(x)| ≤ ε` on `[−1, 1] ∖ [x₀ − r − δ/2, x₀ + r + δ/2]`. -/
def Corollary66 : Prop :=
  ∃ C : ℝ, ∀ x₀ r δ : ℝ, x₀ ∈ Set.Icc (-1 : ℝ) 1 → r ∈ Set.Ioc (0 : ℝ) 2 → δ ∈ Set.Ioc 0 r →
    ∀ (f : ℝ → ℂ) (a : ℕ → ℂ) (B : ℝ), 0 < B → LocalTaylor x₀ (r + δ) B f a →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (2 * B) →
      ∃ P : ℂ[X], (P.natDegree : ℝ) ≤ C * (1 / δ * max 1 (Real.log (B / ε))) ∧
        (∀ x ∈ Set.Icc (x₀ - r) (x₀ + r), ‖f x - P.eval (x : ℂ)‖ ≤ ε) ∧
        (∀ M : ℝ, (∀ y ∈ Set.Icc (x₀ - r - δ / 2) (x₀ + r + δ / 2), ‖f y‖ ≤ M) →
          ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ ε + M) ∧
        (∀ y ∈ Set.Icc (x₀ - r - δ / 2) (x₀ + r + δ / 2), ‖f y‖ ≤ B) ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1 \ Set.Icc (x₀ - r - δ / 2) (x₀ + r + δ / 2),
          ‖P.eval (x : ℂ)‖ ≤ ε

/-! ### Theorem 68 -/

/-- `⋃_{j<J} [x_j − r_j − w, x_j + r_j + w]`: the union `I` of Theorem 68 at `w = 0`, and
`I + [−w, w]` for `w ≥ 0` (`Sanity.unionIcc_eq_add`). -/
def unionIcc (J : ℕ) (x r : ℕ → ℝ) (w : ℝ) : Set ℝ :=
  {y | ∃ j < J, y ∈ Set.Icc (x j - r j - w) (x j + r j + w)}

/-- `x_{j+1} − x_j − (r_{j+1} + r_j)`: the gap between the `j`-th and `(j+1)`-th intervals, negative when
they overlap. -/
def gapAt (x r : ℕ → ℝ) (j : ℕ) : ℝ :=
  x (j + 1) - x j - (r (j + 1) + r j)

/-- **`GSLW` (arXiv:1806.01838v1) Theorem 68** (R8–R14; "efficiently computable" left out), with the
added hypothesis that the ends of the intervals are nondecreasing (R10): for `J ≥ 1` intervals
`[x_j − r_j, x_j + r_j]` with `x_j ∈ [−1, 1]`, `r_j ∈ (0, 2]`, `δ_j ∈ (0, 1]`, `δ_j ≤ r_j`, nondecreasing
centres, non-adjacent intervals apart, and `δ > 0` the least of the `δ_j` and of the
`|x_{j+1} − x_j − (r_{j+1} + r_j)|`; `f` with a local Taylor series around each `x_j`, of weight at most
`B > 0`; and `ε ∈ (0, 1/(2BJ)]`: there is `P ∈ ℂ[x]` of degree `O((J/δ) max(1, log(BJ/ε)))` with
`|f − P| ≤ ε` on `I`, `|P| ≤ M` on `[−1, 1]` for every bound `M` on `|f|` over `I + [−δ/2, δ/2]`, and
`|P| ≤ ε` on `[−1, 1] ∖ (I + [−δ/2, δ/2])`. -/
def Theorem68 : Prop :=
  ∃ C : ℝ, ∀ (J : ℕ) (x r d : ℕ → ℝ) (δ : ℝ), 1 ≤ J →
    (∀ j < J, x j ∈ Set.Icc (-1 : ℝ) 1 ∧ r j ∈ Set.Ioc (0 : ℝ) 2 ∧ d j ∈ Set.Ioc (0 : ℝ) 1 ∧
      d j ≤ r j) →
    (∀ j, j + 1 < J → x j ≤ x (j + 1)) →
    (∀ i j, i + 2 ≤ j → j < J → r i + r j < x j - x i) →
    IsLeast (d '' Set.Iio J ∪ (fun j => |gapAt x r j|) '' {j | j + 1 < J}) δ → 0 < δ →
    (∀ j, j + 1 < J → x j - r j ≤ x (j + 1) - r (j + 1) ∧ x j + r j ≤ x (j + 1) + r (j + 1)) →
    ∀ (f : ℝ → ℂ) (a : ℕ → ℕ → ℂ) (B : ℝ), 0 < B →
    (∀ j < J, Summable (fun k : ℕ => ‖a j k‖ * (r j + d j) ^ k) ∧
      ∑' k : ℕ, ‖a j k‖ * (r j + d j) ^ k ≤ B ∧
      ∀ y ∈ Set.Icc (x j - r j - d j / 2) (x j + r j + d j / 2) ∩ unionIcc J x r (δ / 2),
        f y = ∑' k : ℕ, a j k * ((y - x j : ℝ) : ℂ) ^ k) →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (2 * B * J) →
      ∃ P : ℂ[X], (P.natDegree : ℝ) ≤ C * (J / δ * max 1 (Real.log (B * J / ε))) ∧
        (∀ y ∈ unionIcc J x r 0, ‖f y - P.eval (y : ℂ)‖ ≤ ε) ∧
        (∀ M : ℝ, (∀ y ∈ unionIcc J x r (δ / 2), ‖f y‖ ≤ M) →
          ∀ y ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (y : ℂ)‖ ≤ M) ∧
        ∀ y ∈ Set.Icc (-1 : ℝ) 1 \ unionIcc J x r (δ / 2), ‖P.eval (y : ℂ)‖ ≤ ε

/-- **The target:** `GSLW` Corollary 66 and Theorem 68. -/
structure Statement : Prop where
  corollary66 : Corollary66
  theorem68 : Theorem68

end

end QCertBench.APPROXTAYLOR
