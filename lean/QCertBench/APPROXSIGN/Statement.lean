import QCertBench.APPROXSIGN.Model
import QCertBench.QSPCHAR.Statement

/-!
# APPROXSIGN: polynomial approximations of the sign and rectangle functions (statement)

Item `APPROXSIGN` (`items/APPROXSIGN/ITEM.md`), library block `approxsign`. This file states; it proves
nothing. `QCertBench.APPROXSIGN.Main` states `statement : Statement`, which step 3 proves. The definitions are
in `QCertBench.APPROXSIGN.Model` (frozen with this file) and the frozen `QCertBench.APPROXERF.Model`.

## The sources

A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond*,
arXiv:1806.01838v1 (`GSLW`), p. 26, Lemma 25 (stated without proof, "a result of Low and Chuang [LC17a,
Corollary 6]"), and p. 28–29, Lemma 29 with its proof. G. H. Low, I. L. Chuang, arXiv:1707.05391v1 (`LC17a`),
p. 25, Lemma 10 with its proof (and Lemma 11), and p. 29, Corollaries 6–7 with their proofs.

Printed, `GSLW` Lemma 25: "For all `δ > 0`, `ε ∈ (0, 1/2)` there exists an efficiently computable odd
polynomial `P ∈ ℝ[x]` of degree `n = O(log(1/ε)/δ)`, such that for all `x ∈ [−2, 2]`: `|P(x)| ≤ 1`, and for
all `x ∈ [−2, 2] \ (−δ, δ)`: `|P(x) − sign(x)| ≤ ε`."

Printed, `GSLW` Lemma 29: "Let `δ', ε' ∈ (0, 1/2)` and `t ∈ [−1, 1]`. There exist an even polynomial
`P' ∈ ℝ[x]` of degree `O(log(1/ε')/δ')`, such that `|P'(x)| ≤ 1` for all `x ∈ [−1, 1]`, and
`P'(x) ∈ [0, ε']` for all `x ∈ [−1, −t − δ'] ∪ [t + δ', 1]`, and `P'(x) ∈ [1 − ε', 1]` for all
`x ∈ [−t + δ', t − δ']`." (40). Proof: `P` from Lemma 25 at `ε'/2` and `δ'`,
`P'(x) := (1 − ε')(P(x + t) + P(−x + t))/2 + ε'`.

Printed, `LC17a` Lemma 10: "`∀κ > 0, x ∈ ℝ, ε ∈ (0, √(2/eπ)]`, let `k = (√2/κ) log^{1/2}(2/(πε²))`. Then
the function `f_{sgn,κ,ε}(x) = erf(kx)` satisfies `1 ≥ |f_{sgn,κ,ε}(x)|`,
`ε ≥ max_{|x|≥κ/2} |f_{sgn,κ,ε}(x) − sgn(x)|`", with `sgn(0) = 1/2`. (58)

Printed, `LC17a` Corollary 6: "`∀κ > 0, δ ∈ [−1, 1], ε ∈ (0, O(1)]` the polynomial
`p_{sgn,κ,δ,n}(x) = p_{erf,k,δ,n}(x)` of odd degree `n = O((1/κ) log(1/ε))`, where
`k = (√2/κ) log^{1/2}(2/(πε₁²))`, satisfies `ε_{sgn,κ,δ,n} = max_{x∈[−1,δ−κ/2]∪[δ+κ/2,1]}
|p_{erf,k,δ,n}(x) − sgn(x − δ)| ≤ ε_{erf,k,δ,n} + ε₁ ≤ 2ε_{erf,k,δ,n} ≤ ε`." (73) Proof: "The equation
for `k` comes from Lem. 10. We then choose `ε₁ = ε_{erf,k,δ,n}` which defines an implicit equation for `ε₁`
and doubles the error."

Printed, `LC17a` Corollary 7: "`∀κ ∈ (0, 2], w ∈ [0, 2 − κ], ε ∈ (0, O(1)]`, the even polynomial
`p_{rect,w,κ,n}(x) = ½(p_{sgn,κ,(w+κ)/2,n+1}(x) + p_{sgn,κ,(w+κ)/2,n+1}(−x))` of even degree
`n O((1/κ) log(1/ε))` satisfies `ε_{rect,w,κ,n} = max_{|x|∈[0,w/2]∪[w/2+κ,1]} |p_{rect,w,κ,n}(x) −
rect(x/w)| ≤ ε_{sgn,κ,δ,n} ≤ ε`." (74), with `rect(x) = 1, 0, 1/2` for `|x| <, >, = 1/2` (59).

## Reading choices (each is in `ITEM.md`)

* **`GSLW` Lemma 25 is quoted, not proved** (R2): `LC17a` Corollary 6 proves a different form (domain
  `[−1, 1]`, no bound `|p| ≤ 1`). `Lemma25` is in the target as a local derivation from Corollaries 5–6,
  Lemma 10 and `LC17a`'s rescaling remark after Corollary 8; "efficiently computable" is left out.
* "`max_S |…| ≤ v`" is pointwise on `S`; `ε_{erf,k,δ,n}` and `ε_{sgn,…}` enter as "every bound" (R4).
  `sgn` is `Real.sign`; no claim evaluates it at its jump (R5).
* Each `O(·)` is `∃ C` chosen first, uniform over the stated range; "degree `n`" is `natDegree ≤ n`; `log` is
  natural (R6).
* **Corollary 6's `κ > 0` is `κ ∈ (0, 4]`** (R7): over all `κ > 0` no odd `n ≤ C (1/κ) log(1/ε)` exists for
  large `κ` (`Sanity.corollary6_all_kappa_false`); for `κ > 4` the region is empty for every `δ ∈ [−1, 1]`.
* Corollaries 6–7's `ε ∈ (0, O(1)]` is `ε ∈ (0, 1/2]`, as `APPROXERF` R9 (R8).
* **`ε₁` is existential, `0 < ε₁ ≤ ε/2`** (R9); the implicit equation `ε₁ = ε_{erf,k,δ,n}` and the middle
  inequality `≤ 2ε_{erf,k,δ,n}` are not stated (APPROXSIGN-2). The chain's ends are: the error against
  `erf` is at most `ε/2` on `[−1, 1]`, and the error against `sgn(x − δ)` at most `ε` on the region.
* **Corollary 7 is false as printed** (R10, APPROXSIGN-3, APPROXSIGN-4): the printed shift `+(w + κ)/2` gives
  `−rect`, and at `|x| = w/2`, `rect(x/w) = 1/2` while the polynomial is near `1`. `pRect` takes Lemma 11's
  shift `−(w + κ)/2`; `Corollary7` claims `p ≈ 1` for `|x| ≤ w/2` and `p ≈ 0` for `w/2 + κ ≤ |x| ≤ 1`.
* **`GSLW` Lemma 29 as printed, `t ∈ [−1, 1]`** (R11): the printed construction fails for `t < 0` and can
  exceed `ε'` on the outer pieces (APPROXSIGN-5, APPROXSIGN-6); the proof uses `ε'/2` in its place, and the
  constant `ε'/2` for `t < 0`. In the gap `t − δ' < |x| < t + δ'` nothing is claimed beyond `|P'(x)| ≤ 1`.
-/

namespace QCertBench.APPROXSIGN

open Polynomial QCertBench.APPROXERF QCertBench.QSPCHAR

noncomputable section

/-! ### `LC17a` Lemma 10 -/

/-- **`LC17a` Lemma 10:** for `κ > 0` and `ε ∈ (0, √(2/eπ)]`, with `k = (√2/κ) log^{1/2}(2/(πε²))`,
`|erf(kx)| ≤ 1` for every real `x`, and `|erf(kx) − sgn(x)| ≤ ε` for `|x| ≥ κ/2`. -/
def Lemma10 : Prop :=
  ∀ κ ε : ℝ, 0 < κ → 0 < ε → ε ≤ Real.sqrt (2 / (Real.exp 1 * Real.pi)) →
    (∀ x : ℝ, |erf (kSgn κ ε * x)| ≤ 1) ∧
      ∀ x : ℝ, κ / 2 ≤ |x| → |erf (kSgn κ ε * x) - Real.sign x| ≤ ε

/-! ### `LC17a` Corollary 6: the sign function -/

/-- **`LC17a` Corollary 6:** for odd `n`, `p_{sgn,κ,δ,n}` has degree (at most) `n`. -/
def SgnShape : Prop :=
  ∀ (κ δ ε₁ : ℝ) (n : ℕ), Odd n → (pSgn κ δ ε₁ n).natDegree ≤ n

/-- **`LC17a` (73), the first inequality:** for `κ > 0`, `δ ∈ [−1, 1]`, `ε₁ ∈ (0, √(2/eπ)]` (Lemma 10's
range) and odd `n`, `ε_{sgn,κ,δ,n} ≤ ε_{erf,k,δ,n} + ε₁`: every bound `B` on `|p_{erf,k,δ,n}(x) −
erf(k(x − δ))|` over `x ∈ [−1, 1]` gives `|p_{erf,k,δ,n}(x) − sgn(x − δ)| ≤ B + ε₁` on
`[−1, δ − κ/2] ∪ [δ + κ/2, 1]` (R4). -/
def Eq73 : Prop :=
  ∀ (κ δ ε₁ : ℝ) (n : ℕ) (B : ℝ), 0 < κ → δ ∈ Set.Icc (-1 : ℝ) 1 → 0 < ε₁ →
    ε₁ ≤ Real.sqrt (2 / (Real.exp 1 * Real.pi)) → Odd n →
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, |(pSgn κ δ ε₁ n).eval x - erf (kSgn κ ε₁ * (x - δ))| ≤ B) →
      ∀ x ∈ Set.Icc (-1 : ℝ) (δ - κ / 2) ∪ Set.Icc (δ + κ / 2) 1,
        |(pSgn κ δ ε₁ n).eval x - Real.sign (x - δ)| ≤ B + ε₁

/-- **`LC17a` Corollary 6** (R7–R9): for `κ ∈ (0, 4]`, `δ ∈ [−1, 1]` and `ε ∈ (0, 1/2]` there are an odd
`n = O((1/κ) log(1/ε))` and `ε₁ ∈ (0, ε/2]` such that, with `k = (√2/κ) log^{1/2}(2/(πε₁²))`,
`p_{sgn,κ,δ,n} = p_{erf,k,δ,n}` has degree (at most) `n`, `ε_{erf,k,δ,n} ≤ ε/2`, and
`ε_{sgn,κ,δ,n} = max_{x∈[−1,δ−κ/2]∪[δ+κ/2,1]} |p_{erf,k,δ,n}(x) − sgn(x − δ)| ≤ ε`. -/
def Corollary6 : Prop :=
  ∃ C : ℝ, ∀ κ δ ε : ℝ, 0 < κ → κ ≤ 4 → δ ∈ Set.Icc (-1 : ℝ) 1 → 0 < ε → ε ≤ 1 / 2 →
    ∃ (n : ℕ) (ε₁ : ℝ), Odd n ∧ (n : ℝ) ≤ C * (1 / κ * Real.log (1 / ε)) ∧
      0 < ε₁ ∧ ε₁ ≤ ε / 2 ∧
      (pSgn κ δ ε₁ n).natDegree ≤ n ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |(pSgn κ δ ε₁ n).eval x - erf (kSgn κ ε₁ * (x - δ))| ≤ ε / 2) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) (δ - κ / 2) ∪ Set.Icc (δ + κ / 2) 1,
        |(pSgn κ δ ε₁ n).eval x - Real.sign (x - δ)| ≤ ε

/-! ### `LC17a` Corollary 7: the rectangle function (corrected, R10) -/

/-- **`LC17a` Corollary 7:** for even `n`, `p_{rect,w,κ,n}` is an even polynomial of degree (at most)
`n`. -/
def RectShape : Prop :=
  ∀ (κ w ε₁ : ℝ) (n : ℕ), Even n → IsEvenPoly (pRect κ w ε₁ n) ∧ (pRect κ w ε₁ n).natDegree ≤ n

/-- **`LC17a` (74), the first inequality, corrected** (R10): for `κ ∈ (0, 2]`, `w ∈ [0, 2 − κ]` and even
`n`, `ε_{rect,w,κ,n} ≤ ε_{sgn,κ,−(w+κ)/2,n+1}`: every bound `B` on the error of the sign polynomial
`p_{sgn,κ,−(w+κ)/2,n+1}` against `sgn(x + (w + κ)/2)` on its region `[−1, −w/2 − κ] ∪ [−w/2, 1]` gives
`|p_{rect,w,κ,n}(x) − 1| ≤ B` for `|x| ∈ [0, w/2]` and `|p_{rect,w,κ,n}(x) − 0| ≤ B` for
`|x| ∈ [w/2 + κ, 1]`. -/
def Eq74 : Prop :=
  ∀ (κ w ε₁ : ℝ) (n : ℕ) (B : ℝ), 0 < κ → κ ≤ 2 → w ∈ Set.Icc 0 (2 - κ) → Even n →
    (∀ x ∈ Set.Icc (-1 : ℝ) (-(w + κ) / 2 - κ / 2) ∪ Set.Icc (-(w + κ) / 2 + κ / 2) 1,
        |(pSgn κ (-(w + κ) / 2) ε₁ (n + 1)).eval x - Real.sign (x - -(w + κ) / 2)| ≤ B) →
      (∀ x : ℝ, |x| ∈ Set.Icc 0 (w / 2) → |(pRect κ w ε₁ n).eval x - 1| ≤ B) ∧
        ∀ x : ℝ, |x| ∈ Set.Icc (w / 2 + κ) 1 → |(pRect κ w ε₁ n).eval x| ≤ B

/-- **`LC17a` Corollary 7, corrected** (R7–R10): for `κ ∈ (0, 2]`, `w ∈ [0, 2 − κ]` and `ε ∈ (0, 1/2]`
there are an even `n = O((1/κ) log(1/ε))` and `ε₁ ∈ (0, ε/2]` such that `p_{rect,w,κ,n}` is an even
polynomial of degree (at most) `n`, the sign polynomial it is built from has `ε_{sgn,κ,−(w+κ)/2,n+1} ≤ ε`,
and `|p_{rect,w,κ,n}(x) − 1| ≤ ε` for `|x| ∈ [0, w/2]`, `|p_{rect,w,κ,n}(x)| ≤ ε` for
`|x| ∈ [w/2 + κ, 1]`. -/
def Corollary7 : Prop :=
  ∃ C : ℝ, ∀ κ w ε : ℝ, 0 < κ → κ ≤ 2 → w ∈ Set.Icc 0 (2 - κ) → 0 < ε → ε ≤ 1 / 2 →
    ∃ (n : ℕ) (ε₁ : ℝ), Even n ∧ (n : ℝ) ≤ C * (1 / κ * Real.log (1 / ε)) ∧
      0 < ε₁ ∧ ε₁ ≤ ε / 2 ∧
      IsEvenPoly (pRect κ w ε₁ n) ∧ (pRect κ w ε₁ n).natDegree ≤ n ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) (-(w + κ) / 2 - κ / 2) ∪ Set.Icc (-(w + κ) / 2 + κ / 2) 1,
        |(pSgn κ (-(w + κ) / 2) ε₁ (n + 1)).eval x - Real.sign (x - -(w + κ) / 2)| ≤ ε) ∧
      (∀ x : ℝ, |x| ∈ Set.Icc 0 (w / 2) → |(pRect κ w ε₁ n).eval x - 1| ≤ ε) ∧
      ∀ x : ℝ, |x| ∈ Set.Icc (w / 2 + κ) 1 → |(pRect κ w ε₁ n).eval x| ≤ ε

/-! ### `GSLW` Lemmas 25 and 29 -/

/-- **`GSLW` Lemma 25** (R2; "efficiently computable" left out): for `δ > 0` and `ε ∈ (0, 1/2)` there is an
odd polynomial `P ∈ ℝ[x]` of degree `O(log(1/ε)/δ)` with `|P(x)| ≤ 1` on `[−2, 2]` and
`|P(x) − sign(x)| ≤ ε` on `[−2, 2] \ (−δ, δ)`. -/
def Lemma25 : Prop :=
  ∃ C : ℝ, ∀ δ ε : ℝ, 0 < δ → 0 < ε → ε < 1 / 2 →
    ∃ P : ℝ[X], IsOddPoly P ∧ (P.natDegree : ℝ) ≤ C * (Real.log (1 / ε) / δ) ∧
      (∀ x ∈ Set.Icc (-2 : ℝ) 2, |P.eval x| ≤ 1) ∧
      ∀ x ∈ Set.Icc (-2 : ℝ) 2 \ Set.Ioo (-δ) δ, |P.eval x - Real.sign x| ≤ ε

/-- **`GSLW` Lemma 29** (R11): for `δ', ε' ∈ (0, 1/2)` and `t ∈ [−1, 1]` there is an even polynomial
`P' ∈ ℝ[x]` of degree `O(log(1/ε')/δ')` with `|P'(x)| ≤ 1` on `[−1, 1]`, `P'(x) ∈ [0, ε']` on
`[−1, −t − δ'] ∪ [t + δ', 1]`, and `P'(x) ∈ [1 − ε', 1]` on `[−t + δ', t − δ']` (40). -/
def Lemma29 : Prop :=
  ∃ C : ℝ, ∀ δ' ε' t : ℝ, 0 < δ' → δ' < 1 / 2 → 0 < ε' → ε' < 1 / 2 → t ∈ Set.Icc (-1 : ℝ) 1 →
    ∃ P : ℝ[X], IsEvenPoly P ∧ (P.natDegree : ℝ) ≤ C * (Real.log (1 / ε') / δ') ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) (-t - δ') ∪ Set.Icc (t + δ') 1, P.eval x ∈ Set.Icc 0 ε') ∧
      ∀ x ∈ Set.Icc (-t + δ') (t - δ'), P.eval x ∈ Set.Icc (1 - ε') 1

/-- **The target:** `LC17a` Lemma 10, Corollary 6 with the first inequality of (73), Corollary 7 corrected
with the first inequality of (74), and `GSLW` Lemmas 25 (derived from `LC17a`) and 29. -/
structure Statement : Prop where
  lemma10 : Lemma10
  sgnShape : SgnShape
  eq73 : Eq73
  corollary6 : Corollary6
  rectShape : RectShape
  eq74 : Eq74
  corollary7 : Corollary7
  lemma25 : Lemma25
  lemma29 : Lemma29

end

end QCertBench.APPROXSIGN
