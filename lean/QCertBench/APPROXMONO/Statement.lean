import Mathlib

/-!
# APPROXMONO: approximating `x^s` with degree about `√s` (statement)

Item `APPROXMONO` (`items/APPROXMONO/ITEM.md`), library block `approxmono`. This file states; it
proves nothing. `QCertBench.APPROXMONO.Main` states `statement : Statement`, which step 3 proves.

## The source

S. Sachdeva, N. K. Vishnoi, *Faster algorithms via approximation theory*, Found. Trends Theor.
Comput. Sci. 9(2) (2013), 125–210 (`SV14`), Chapter 3 ("Approximating Monomials"), in the authors' PDF
pp. 21–23: Theorems 3.1, 3.2 (cited, not proved there), Equation (3.1) with the sentence after it, and
Theorem 3.3. Negative indices: Chapter 2, `T_d := T_{|d|}` for `d < 0`.

Theorem 3.3, as printed: "For any positive integers `s` and `d`, the degree-`d` polynomial `p_{s,d}`
defined by Equation (3.1) satisfies `sup_{x∈[-1,1]} |p_{s,d}(x) − x^s| ≤ 2e^{−d²/2s}`. Hence, for any
`δ > 0`, and `d ≥ ⌈√(2s log(2/δ))⌉`, we have `sup_{x∈[-1,1]} |p_{s,d}(x) − x^s| ≤ δ`."

## Model (each point is a reading choice in `ITEM.md`)

* The signs are any random variables `Y i : Ω → ℤ` on any probability space, measurable, independent
  (`iIndepFun`), with `P[Y i = 1] = P[Y i = −1] = 1/2`, as Theorem 3.2 prints them (`IsSignFamily`, R1).
  `D_s` is `sumY Y`. They take integer values, because `D_s` is an index of `T`.
* `T_d` for `d : ℤ` is Mathlib's `Polynomial.Chebyshev.T ℝ d`. Its value at a negative index agrees with
  the source's `T_{|d|}` (`T_neg`; `Sanity`) (R2).
* `p_{s,d}` is the real polynomial `p s d`: the average over all `2^s` sign patterns of
  `T_D · 1_{|D| ≤ d}`. That it equals the source's expectation (3.1), for every family of signs and
  every real `x`, is the claim `Eq31` (R3).
* "Degree at most `d`" is `natDegree ≤ d` (`Degree`), the sentence before Theorem 3.3. "The degree-`d`
  polynomial" in Theorem 3.3 is read that way: the exact degree can be smaller (R4).
* `sup_{x∈[-1,1]} |…| ≤ B` is `∀ x ∈ [−1, 1], |…| ≤ B`, which is equivalent for a bounded family on a
  nonempty set (`Sanity` proves the literal `⨆` from it) (R5).
* Theorem 3.3 has the printed range: positive `s`, positive `d` (R6). `s = 0` and `d = 0` are outside it,
  and they are not claims of this statement.
* In "Hence", `δ > 0` is the printed range. For `δ > 2` the printed `log(2/δ)` is negative and the
  printed root has no real value; Mathlib's `Real.sqrt` gives `0` there, so the condition reads `d ≥ 0`
  and the conclusion is the weak one `2e^{−d²/2s} ≤ 2 < δ` (R7).
* The Chernoff bound `Theorem32` is cited by the source, so it is proved here (rule 4). It has the source's
  one-sided form, with `a ≥ 0` real and `s > 0` (at `s = 0` the printed exponent has no value) (R8).
* The source's sentence on `d̂` between Theorem 3.2 and Equation (3.1) is an informal preview of
  Theorem 3.3 ("We now prove this formally"), and is not a separate claim (R9).
* Gilyén et al. Theorem 63's "efficiently computable" is not in `SV14` and is not stated (R10).
-/

namespace QCertBench.APPROXMONO

open MeasureTheory ProbabilityTheory Polynomial

noncomputable section

universe u

/-- The value of one sign: `true ↦ 1`, `false ↦ −1`. -/
def signVal (b : Bool) : ℤ := if b then 1 else -1

/-- `D = ∑ᵢ σᵢ` for a sign pattern `σ`. -/
def patternSum {s : ℕ} (σ : Fin s → Bool) : ℤ := ∑ i, signVal (σ i)

/-- **`p_{s,d}`** (`SV14` Equation (3.1)), as a real polynomial: the average over all `2^s` sign patterns
of `T_D · 1_{|D| ≤ d}`. Claim `Eq31` relates it to the expectation over random signs. -/
def p (s d : ℕ) : ℝ[X] :=
  ∑ σ : Fin s → Bool,
    if |patternSum σ| ≤ (d : ℤ) then C (((2 : ℝ) ^ s)⁻¹) * Chebyshev.T ℝ (patternSum σ) else 0

/-- `Y₁, …, Y_s` are independent, each `1` and `−1` with probability `1/2` (`SV14` Chapter 3, opening,
and Theorem 3.2). -/
structure IsSignFamily {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {s : ℕ}
    (Y : Fin s → Ω → ℤ) : Prop where
  measurable : ∀ i, Measurable (Y i)
  indep : iIndepFun Y P
  prob_one : ∀ i, P.real {ω | Y i ω = 1} = 1 / 2
  prob_neg_one : ∀ i, P.real {ω | Y i ω = -1} = 1 / 2

/-- `D_s = ∑ᵢ Y_i`, with `D_0 = 0`. -/
def sumY {Ω : Type*} {s : ℕ} (Y : Fin s → Ω → ℤ) (ω : Ω) : ℤ := ∑ i, Y i ω

/-- **`SV14` Theorem 3.1:** for any integer `s ≥ 0`, `E[T_{D_s}(x)] = x^s`. The random variable is
integrable, so the integral is a real expectation. -/
def Theorem31 : Prop :=
  ∀ (s : ℕ) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Fin s → Ω → ℤ), IsSignFamily P Y → ∀ x : ℝ,
    Integrable (fun ω => (Chebyshev.T ℝ (sumY Y ω)).eval x) P ∧
      ∫ ω, (Chebyshev.T ℝ (sumY Y ω)).eval x ∂P = x ^ s

/-- **`SV14` Theorem 3.2 (Chernoff bound):** for `a ≥ 0`,
`P[∑ Y_i ≥ a] = P[∑ Y_i ≤ −a] ≤ e^{−a²/2s}`. -/
def Theorem32 : Prop :=
  ∀ (s : ℕ) (_ : 0 < s) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Fin s → Ω → ℤ), IsSignFamily P Y → ∀ a : ℝ, 0 ≤ a →
    P.real {ω | a ≤ (sumY Y ω : ℝ)} = P.real {ω | (sumY Y ω : ℝ) ≤ -a} ∧
      P.real {ω | a ≤ (sumY Y ω : ℝ)} ≤ Real.exp (-a ^ 2 / (2 * s))

/-- **`SV14` Equation (3.1):** `p_{s,d}(x) = E[T_{D_s}(x) · 1_{|D_s| ≤ d}]`. -/
def Eq31 : Prop :=
  ∀ (s d : ℕ) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Fin s → Ω → ℤ), IsSignFamily P Y → ∀ x : ℝ,
    Integrable (fun ω => (Chebyshev.T ℝ (sumY Y ω)).eval x *
        if |sumY Y ω| ≤ (d : ℤ) then 1 else 0) P ∧
      (p s d).eval x = ∫ ω, (Chebyshev.T ℝ (sumY Y ω)).eval x *
        (if |sumY Y ω| ≤ (d : ℤ) then 1 else 0) ∂P

/-- **`SV14`, the sentence after Equation (3.1):** `p_{s,d}` is a polynomial of degree at most `d`. -/
def Degree : Prop :=
  ∀ s d : ℕ, (p s d).natDegree ≤ d

/-- **`SV14` Theorem 3.3, first part:** for positive integers `s, d`,
`sup_{x∈[-1,1]} |p_{s,d}(x) − x^s| ≤ 2e^{−d²/2s}`. -/
def Theorem33 : Prop :=
  ∀ s d : ℕ, 0 < s → 0 < d → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
    |(p s d).eval x - x ^ s| ≤ 2 * Real.exp (-(d : ℝ) ^ 2 / (2 * s))

/-- **`SV14` Theorem 3.3, "Hence":** for `δ > 0` and `d ≥ ⌈√(2s log(2/δ))⌉`,
`sup_{x∈[-1,1]} |p_{s,d}(x) − x^s| ≤ δ`. -/
def Theorem33Hence : Prop :=
  ∀ s d : ℕ, 0 < s → 0 < d → ∀ δ : ℝ, 0 < δ →
    ⌈Real.sqrt (2 * s * Real.log (2 / δ))⌉₊ ≤ d →
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(p s d).eval x - x ^ s| ≤ δ

/-- **The target:** `SV14` Theorems 3.1, 3.2, Equation (3.1), the degree bound, and Theorem 3.3 with its
"Hence". -/
structure Statement : Prop where
  theorem31 : Theorem31.{u}
  theorem32 : Theorem32.{u}
  eq31 : Eq31.{u}
  degree : Degree
  theorem33 : Theorem33
  theorem33Hence : Theorem33Hence

end

end QCertBench.APPROXMONO
