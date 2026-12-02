import QCertBench.APPROXERF.Model

/-!
# APPROXERF: polynomial approximations of the Gaussian and the error function (statement)

Item `APPROXERF` (`items/APPROXERF/ITEM.md`), library block `approxerf`. This file states; it proves
nothing. `QCertBench.APPROXERF.Main` states `statement : Statement`, which step 3 proves. The definitions are
in `QCertBench.APPROXERF.Model` (frozen with this file).

## The source

G. H. Low, I. L. Chuang, *Hamiltonian simulation by uniform spectral amplification*, arXiv:1707.05391v1
(`LC17a`), Appendix A, pp. 26–28: Eqs. (61)–(63), Lemma 13 with its proof sketch, Lemma 14 with its proof
and Eqs. (67)–(68), Corollaries 3–5 with their proofs and Eqs. (69)–(72). Lemma 13 is "adapted from [29]",
Sachdeva–Vishnoi (`SV14`) Lemma 4.2, which `QCertBench.APPROXEXP` proves (`q`, `chosenT`, `chosenD`).

Printed, Lemma 13: "`∀β > 0, ε ∈ (0, 1/2]`, there exists a polynomial `p_n` of degree
`n = ⌈√(2⌈max[βe², log(2/ε)]⌉ log(4/ε))⌉` such that `max_{x∈[−1,1]} |p_n(x) − e^{−β(x−1)}| ≤ ε`." (64)

Printed, Lemma 14: "`∀β > 0, ε ∈ (0, 1/2]`, the choice `n = ⌈√(2⌈max[βe², log(2/ε)]⌉ log(4/ε))⌉ =
O(√((β + log(1/ε)) log(1/ε)))`, guarantees that `ε_{exp,β,n} ≤ ε`."

Printed, Corollary 3: "`∀γ ≥ 0, ε ∈ (0, 1/2]` the even polynomial `p_{gauss,γ,n}` of even degree
`n = O(√((γ² + log(1/ε)) log(1/ε)))` satisfies (69): `p_{gauss,γ,n}(x) = p_{exp,γ²/2,n/2}(2x² − 1) =
e^{−γ²/2}(I_0(γ²/2) + 2∑_{j=1}^{n/2} I_j(γ²/2)(−1)^j T_{2j}(x))`,
`ε_{gauss,γ,n} = max_{x∈[−1,1]} |p_{gauss,γ,n}(x) − e^{−(γx)²}| = ε_{exp,γ²/2,n/2} ≤ ε`."

Printed, Corollary 4: "`∀k > 0, ε ∈ (0, O(1)]` the odd polynomial `p_{erf,k,n}` of odd degree
`n = O(√((k² + log(1/ε)) log(1/ε)))` satisfies (70) [`pErf`],
`ε_{erf,k,n} = max_{x∈[−1,1]} |p_{erf,k,n}(x) − erf(kx)| ≤ (4k/(√π n)) ε_{gauss,k,n−1} ≤ ε`."

Printed, Corollary 5: "`∀k > 0, δ ∈ [−1, 1], ε ∈ (0, O(1)]` the polynomial `p_{erf,k,δ,n}(x) =
p_{erf,2k,n}((x − δ)/2)` of odd degree `n = O(√((k² + log(1/ε)) log(1/ε)))` satisfies (72)
`ε_{erf,k,δ,n} = max_{x∈[−1,1]} |p_{erf,k,δ,n}(x) − erf(k(x − δ))| ≤ ε_{erf,2k,n} ≤ ε`."

## Reading choices (each is in `ITEM.md`)

* **Lemma 13's (64) is false as printed** (R6, issue APPROXERF-1): `e^{−β(x−1)} = e^{β(1−x)}` reaches `e^{2β}`
  at `x = −1`, and no polynomial of the printed degree is `ε`-close to it for large `β`
  (`Sanity.lemma13_printed_false`, at `β = 20`, `ε = 1/2`). The lemma's title, Eq. (61) and the proof's Taylor
  series are all `e^{−β(x+1)}`; `Lemma13` states that, which `SV14`'s proof gives.
* "Of degree `n`" is `natDegree ≤ n` throughout (R7), as in `APPROXMONO` R4 and `APPROXEXP` R5.
* Each `O(·)` is `∃ C`, chosen before every parameter, uniform over the printed range (R8); `log` is natural.
* Corollaries 4–5's `ε ∈ (0, O(1)]` is `ε ∈ (0, 1/2]`, the range of Corollary 3 and Lemma 14 that the proofs
  go through (R9).
* `ε_{gauss,k,n−1}` in Corollary 4 is written `epsExp (k²/2) ((n−1)/2)`, which Corollary 3 proves equal to it
  (`GaussError`; the source's own last line of the proof writes it so) (R10).
* "`ε_{erf,k,δ,n} ≤ ε_{erf,2k,n}`" is: every bound on the unshifted error over `[−1, 1]` bounds the shifted
  one (`Eq72`) (R11).
* Not stated (R12–R13): the proof internals (65)–(67) and the equality in (68); the efficiency remarks; the
  integration identity `∫₀ˣ T_j = ½(T_{j+1}/(j+1) − T_{j−1}/(j−1))` as printed for every `j` (false for odd
  `j`, APPROXERF-5); the last equality of (71) (off by a factor 2, APPROXERF-6). See `ITEM.md`.
-/

namespace QCertBench.APPROXERF

open Polynomial QCertBench.QSPCHAR

noncomputable section

/-! ### The Bessel functions and Eqs. (61)–(63) -/

/-- **"`I_j(β)` are modified Bessel functions of the first kind"** (`LC17a`, after (61)): the series
`besselI` is `(−i)^j J_j(iβ)`, with Mathlib's Bessel function `Complex.besselJ`. -/
def BesselIJ : Prop :=
  ∀ (j : ℕ) (β : ℝ),
    ((besselI j β : ℝ) : ℂ) = (-Complex.I) ^ j * Complex.besselJ (j : ℂ) (Complex.I * (β : ℂ))

/-- **`LC17a`, after (63):** "all the coefficients `I_j(β) ≥ 0` when `β ≥ 0`". -/
def BesselINonneg : Prop :=
  ∀ (j : ℕ) (β : ℝ), 0 ≤ β → 0 ≤ besselI j β

/-- **`LC17a` (61), the Jacobi–Anger expansion:** for `x ∈ [−1, 1]`,
`e^{−β(x+1)} = e^{−β}(I_0(β) + 2∑_{j=1}^∞ I_j(β) T_j(−x))`, the series converging. -/
def Eq61 : Prop :=
  ∀ (β x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
    Summable (fun j : ℕ => besselI (j + 1) β * (Chebyshev.T ℝ ((j : ℤ) + 1)).eval (-x)) ∧
      fExp β x = Real.exp (-β) *
        (besselI 0 β + 2 * ∑' j : ℕ, besselI (j + 1) β * (Chebyshev.T ℝ ((j : ℤ) + 1)).eval (-x))

/-- **`LC17a` (62):** `p_{exp,β,n}` is a polynomial of degree (at most) `n`. -/
def ExpDegree : Prop :=
  ∀ (β : ℝ) (n : ℕ), (pExp β n).natDegree ≤ n

/-- **`LC17a` (63):** for `β ≥ 0`, `ε_{exp,β,n} = max_{x∈[−1,1]} |p_{exp,β,n} − f_{exp,β}| =
2e^{−β} ∑_{j=n+1}^∞ |I_j(β)|`, the series converging. -/
def Eq63 : Prop :=
  ∀ (β : ℝ) (n : ℕ), 0 ≤ β →
    Summable (fun j : ℕ => |besselI (n + 1 + j) β|) ∧
      IsGreatest (errImage (pExp β n) (fExp β)) (epsExp β n)

/-! ### Lemmas 13 and 14 -/

/-- **`LC17a` Lemma 13**, with `e^{−β(x+1)}` (its title, (61) and its proof) in place of the printed
`e^{−β(x−1)}` of (64), which is false (R6, APPROXERF-1): for `β > 0` and `ε ∈ (0, 1/2]` there is a polynomial
of degree at most `n = ⌈√(2⌈max[βe², log(2/ε)]⌉ log(4/ε))⌉` with `max_{x∈[−1,1]} |p_n(x) − e^{−β(x+1)}| ≤ ε`. -/
def Lemma13 : Prop :=
  ∀ β ε : ℝ, 0 < β → 0 < ε → ε ≤ 1 / 2 →
    ∃ p : ℝ[X], p.natDegree ≤ APPROXEXP.chosenD β ε ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x - fExp β x| ≤ ε

/-- **`LC17a` (68), the inequality:** for `β ≥ 0` and every `t, n`, `ε_{exp,β,n} ≤ ε_{sach,β,n} =
max_{x∈[−1,1]} |p̃_n(x) − e^{−β(x+1)}|`, with `p̃_n = q_{β,t,n}` of `SV14` (`APPROXEXP.q`). Stated as: every
bound on the error of `q_{β,t,n}` over `[−1, 1]` bounds `ε_{exp,β,n}`. -/
def Eq68 : Prop :=
  ∀ (β : ℝ) (t n : ℕ), 0 ≤ β → ∀ B : ℝ,
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, |(APPROXEXP.q β t n).eval x - fExp β x| ≤ B) →
      epsExp β n ≤ B

/-- **`LC17a` Lemma 14:** for `β > 0` and `ε ∈ (0, 1/2]`, the choice
`n = ⌈√(2⌈max[βe², log(2/ε)]⌉ log(4/ε))⌉` guarantees `ε_{exp,β,n} ≤ ε`. -/
def Lemma14 : Prop :=
  ∀ β ε : ℝ, 0 < β → 0 < ε → ε ≤ 1 / 2 → epsExp β (APPROXEXP.chosenD β ε) ≤ ε

/-- **`LC17a` Lemma 14, the `O`:** `⌈√(2⌈max[βe², log(2/ε)]⌉ log(4/ε))⌉ = O(√((β + log(1/ε)) log(1/ε)))`,
uniformly over `β > 0`, `ε ∈ (0, 1/2]`. -/
def Lemma14BigO : Prop :=
  ∃ C : ℝ, ∀ β ε : ℝ, 0 < β → 0 < ε → ε ≤ 1 / 2 →
    (APPROXEXP.chosenD β ε : ℝ) ≤ C * Real.sqrt ((β + Real.log (1 / ε)) * Real.log (1 / ε))

/-! ### Corollary 3: the Gaussian -/

/-- **`LC17a` (69), the second form:** for even `n`,
`p_{exp,γ²/2,n/2}(2x² − 1) = e^{−γ²/2}(I_0(γ²/2) + 2∑_{j=1}^{n/2} I_j(γ²/2)(−1)^j T_{2j}(x))`. -/
def Eq69 : Prop :=
  ∀ (γ : ℝ) (n : ℕ), Even n →
    pGauss γ n = Polynomial.C (Real.exp (-γ ^ 2 / 2)) *
      (Polynomial.C (besselI 0 (γ ^ 2 / 2)) +
        2 * ∑ j ∈ Finset.Icc 1 (n / 2),
          Polynomial.C (besselI j (γ ^ 2 / 2) * (-1) ^ j) * Chebyshev.T ℝ (2 * (j : ℤ)))

/-- **`LC17a` Corollary 3:** for even `n`, `p_{gauss,γ,n}` is an even polynomial of degree (at most) `n`. -/
def GaussShape : Prop :=
  ∀ (γ : ℝ) (n : ℕ), Even n → IsEvenPoly (pGauss γ n) ∧ (pGauss γ n).natDegree ≤ n

/-- **`LC17a` Corollary 3, the error:** for `γ ≥ 0` and even `n`,
`ε_{gauss,γ,n} = max_{x∈[−1,1]} |p_{gauss,γ,n}(x) − e^{−(γx)²}| = ε_{exp,γ²/2,n/2}`. -/
def GaussError : Prop :=
  ∀ (γ : ℝ) (n : ℕ), 0 ≤ γ → Even n →
    IsGreatest (errImage (pGauss γ n) (fun x => Real.exp (-(γ * x) ^ 2))) (epsExp (γ ^ 2 / 2) (n / 2))

/-- **`LC17a` Corollary 3:** for `γ ≥ 0` and `ε ∈ (0, 1/2]` there is an even `n = O(√((γ² + log(1/ε))
log(1/ε)))` with `ε_{gauss,γ,n} = ε_{exp,γ²/2,n/2} ≤ ε`. -/
def Corollary3 : Prop :=
  ∃ C : ℝ, ∀ γ ε : ℝ, 0 ≤ γ → 0 < ε → ε ≤ 1 / 2 →
    ∃ n : ℕ, Even n ∧
      (n : ℝ) ≤ C * Real.sqrt ((γ ^ 2 + Real.log (1 / ε)) * Real.log (1 / ε)) ∧
      epsExp (γ ^ 2 / 2) (n / 2) ≤ ε ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(pGauss γ n).eval x - Real.exp (-(γ * x) ^ 2)| ≤ ε

/-! ### Corollary 4: the error function -/

/-- **`LC17a` Corollary 4:** for odd `n`, `p_{erf,k,n}` is an odd polynomial of degree (at most) `n`. -/
def ErfShape : Prop :=
  ∀ (k : ℝ) (n : ℕ), Odd n → IsOddPoly (pErf k n) ∧ (pErf k n).natDegree ≤ n

/-- **`LC17a` Corollary 4 and (71), the bound:** for `k > 0` and odd `n`,
`max_{x∈[−1,1]} |p_{erf,k,n}(x) − erf(kx)| ≤ (4k/(√π n)) ε_{gauss,k,n−1}`, with
`ε_{gauss,k,n−1} = ε_{exp,k²/2,(n−1)/2}` (`GaussError`). -/
def Eq71 : Prop :=
  ∀ (k : ℝ) (n : ℕ), 0 < k → Odd n → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
    |(pErf k n).eval x - erf (k * x)| ≤
      4 * k / (Real.sqrt Real.pi * n) * epsExp (k ^ 2 / 2) ((n - 1) / 2)

/-- **`LC17a` Corollary 4:** for `k > 0` and `ε ∈ (0, 1/2]` (R9) there is an odd
`n = O(√((k² + log(1/ε)) log(1/ε)))` with `(4k/(√π n)) ε_{gauss,k,n−1} ≤ ε`, so
`max_{x∈[−1,1]} |p_{erf,k,n}(x) − erf(kx)| ≤ ε`. -/
def Corollary4 : Prop :=
  ∃ C : ℝ, ∀ k ε : ℝ, 0 < k → 0 < ε → ε ≤ 1 / 2 →
    ∃ n : ℕ, Odd n ∧
      (n : ℝ) ≤ C * Real.sqrt ((k ^ 2 + Real.log (1 / ε)) * Real.log (1 / ε)) ∧
      4 * k / (Real.sqrt Real.pi * n) * epsExp (k ^ 2 / 2) ((n - 1) / 2) ≤ ε ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(pErf k n).eval x - erf (k * x)| ≤ ε

/-! ### Corollary 5: the shifted error function -/

/-- **`LC17a` (72), the first inequality:** for `k > 0`, `δ ∈ [−1, 1]` and odd `n`,
`ε_{erf,k,δ,n} ≤ ε_{erf,2k,n}`: every bound `B` on `|p_{erf,2k,n}(y) − erf(2ky)|` over `y ∈ [−1, 1]` bounds
`|p_{erf,k,δ,n}(x) − erf(k(x − δ))|` over `x ∈ [−1, 1]` (R11). -/
def Eq72 : Prop :=
  ∀ (k δ : ℝ) (n : ℕ) (B : ℝ), 0 < k → δ ∈ Set.Icc (-1 : ℝ) 1 → Odd n →
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, |(pErf (2 * k) n).eval y - erf (2 * k * y)| ≤ B) →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(pErfShift k δ n).eval x - erf (k * (x - δ))| ≤ B

/-- **`LC17a` Corollary 5:** for `k > 0`, `δ ∈ [−1, 1]` and `ε ∈ (0, 1/2]` (R9) there is an odd
`n = O(√((k² + log(1/ε)) log(1/ε)))` such that `p_{erf,k,δ,n}` has degree (at most) `n`,
`ε_{erf,2k,n} ≤ ε`, and `ε_{erf,k,δ,n} = max_{x∈[−1,1]} |p_{erf,k,δ,n}(x) − erf(k(x − δ))| ≤ ε`. -/
def Corollary5 : Prop :=
  ∃ C : ℝ, ∀ k δ ε : ℝ, 0 < k → δ ∈ Set.Icc (-1 : ℝ) 1 → 0 < ε → ε ≤ 1 / 2 →
    ∃ n : ℕ, Odd n ∧
      (n : ℝ) ≤ C * Real.sqrt ((k ^ 2 + Real.log (1 / ε)) * Real.log (1 / ε)) ∧
      (pErfShift k δ n).natDegree ≤ n ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, |(pErf (2 * k) n).eval y - erf (2 * k * y)| ≤ ε) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(pErfShift k δ n).eval x - erf (k * (x - δ))| ≤ ε

/-- **The target:** `LC17a` Appendix A, Eqs. (61)–(63), Lemma 13 (with `e^{−β(x+1)}`, R6), the inequality
of (68), Lemma 14, and Corollaries 3–5 with (69), (71) and (72). -/
structure Statement : Prop where
  besselIJ : BesselIJ
  besselINonneg : BesselINonneg
  eq61 : Eq61
  expDegree : ExpDegree
  eq63 : Eq63
  lemma13 : Lemma13
  eq68 : Eq68
  lemma14 : Lemma14
  lemma14BigO : Lemma14BigO
  eq69 : Eq69
  gaussShape : GaussShape
  gaussError : GaussError
  corollary3 : Corollary3
  erfShape : ErfShape
  eq71 : Eq71
  corollary4 : Corollary4
  eq72 : Eq72
  corollary5 : Corollary5

end

end QCertBench.APPROXERF
