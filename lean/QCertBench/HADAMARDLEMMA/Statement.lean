import Mathlib

/-!
# HADAMARDLEMMA: the Hadamard lemma and the commutator expansion of a conjugation (statement)

Item `HADAMARDLEMMA` (`items/HADAMARDLEMMA/ITEM.md`), library block `hadamardlemma`, which uses
block `matexp` (Mathlib's `NormedSpace.exp`). This file states; it proves nothing.
`QCertBench.HADAMARDLEMMA.Main` proves `statement : Statement`.

## Sources

S. Kimmel, C. Y.-Y. Lin, G. H. Low, M. Ozols, T. J. Yoder, *Hamiltonian simulation with optimal
sample complexity*, arXiv:1608.00281v1 (library source `KLLR17`, registry key
`arxiv:1608.00281`), Appendix A, p. 26:
* **Lemma 19** (Hadamard Lemma). "Let `ad_A(B) := [A, B]` (also known as the adjoint
  representation of a Lie algebra). Then (89) `e^A B e^{−A} = e^{ad_A}(B) = B + [A, B] +
  (1/2!)[A, [A, B]] + ⋯`."
* Its proof: `f(t) := e^{tA} B e^{−tA}`; "Since `(d/dt) e^{tA} = Ae^{tA} = e^{tA}A`", (90)
  `(d/dt) f(t) = e^{tA}ABe^{−tA} − e^{tA}BAe^{−tA} = e^{tA}[A, B]e^{−tA}`; "Repeating the same
  argument inductively, the `n`-th derivative of `f(t)`, for any `n ≥ 0`, is" (91)
  `f^{(n)}(t) := (dⁿ/dtⁿ) f(t) = e^{tA}[A, B]_n e^{−tA}`, "where `[A, B]_n := [A, [A, B]_{n−1}]`
  and `[A, B]_0 := B`"; (92) `f^{(n)}(0) = [A, B]_n = ad_A^n(B)`; "The Taylor expansion of `f(t)`
  at `t = 0` then is" (93) `f(t) = ∑_{n≥0} f^{(n)}(0) tⁿ/n! = ∑_{n≥0} [A, B]_n tⁿ/n! =
  ∑_{n≥0} [tA, B]_n/n! = ∑_{n≥0} ad_{tA}^n(B)/n! = e^{ad_{tA}}(B)`; "Recall that
  `f(t) = e^{tA}Be^{−tA}`, so the result follows by equating the two expression for `f(1)`."

A. M. Childs, Y. Su, M. C. Tran, N. Wiebe, S. Zhu, *A theory of Trotter error*,
arXiv:1912.08854v3 (library source `CSTWZ19`, registry key `arxiv:1912.08854`), §3.4,
pp. 19–21:
* (37) "a single conjugation of matrix exponentials `e^{τA_s} ⋯ e^{τA₂}e^{τA₁}Be^{−τA₁}e^{−τA₂}
  ⋯ e^{−τA_s}`, where `A₁, A₂, …, A_s, B` are operators and `τ ∈ ℝ`."
* (39) "Applying Taylor's theorem to order `p − 1` with integral form of the remainder", with
  "the abbreviation `ad_{A₁}(B) = [A₁, B]`":
  `e^{τA₁}Be^{−τA₁} = B + ad_{A₁}(B)τ + ⋯ + ad_{A₁}^{p−1}(B) τ^{p−1}/(p−1)!
    + ∫₀^τ dτ₂ e^{(τ−τ₂)A₁} ad_{A₁}^p(B) e^{−(τ−τ₂)A₁} τ₂^{p−1}/(p−1)!`.
* **Theorem 10** (Commutator expansion of a conjugation of matrix exponentials). "Let `A₁, A₂,
  …, A_s` and `B` be operators. Then the conjugation `e^{τA_s} ⋯ e^{τA₂}e^{τA₁}Be^{−τA₁}e^{−τA₂}
  ⋯ e^{−τA_s}` (`τ ∈ ℝ`) has the expansion (46) `e^{τA_s} ⋯ e^{−τA_s} = C₀ + C₁τ + ⋯ +
  C_{p−1}τ^{p−1} + 𝒞(τ)`. Here, `C₀, …, C_{p−1}` are operators independent of `τ`. The
  operator-valued function `𝒞(τ)` is given by (47)
  `𝒞(τ) := ∑_{k=1}^{s} ∑_{q₁+⋯+q_k=p, q_k≠0} e^{τA_s} ⋯ e^{τA_{k+1}}
     · ∫₀^τ dτ₂ e^{τ₂A_k} ad_{A_k}^{q_k} ⋯ ad_{A₁}^{q₁}(B) e^{−τ₂A_k}
         · (τ−τ₂)^{q_k−1} τ^{q₁+⋯+q_{k−1}} / ((q_k−1)! q_{k−1}! ⋯ q₁!)
     · e^{−τA_{k+1}} ⋯ e^{−τA_s}`.
  Furthermore, we have the spectral-norm bound (48)
  `‖𝒞(τ)‖ ≤ α_comm(A_s, …, A₁, B) |τ|^p/p! e^{2|τ| ∑_{k=1}^{s} ‖A_k‖}` for general operators and
  (49) `‖𝒞(τ)‖ ≤ α_comm(A_s, …, A₁, B) |τ|^p/p!` when `A_k` (`k = 1, …, s`) are anti-Hermitian,
  where (50) `α_comm(A_s, …, A₁, B) = ∑_{q₁+⋯+q_s=p} (p choose q₁ ⋯ q_s)
  ‖ad_{A_s}^{q_s} ⋯ ad_{A₁}^{q₁}(B)‖`."
  The derivation (38)–(45) precedes the theorem ("We have therefore established:").

Formulas checked against rendered PDF pages on 2026-11-03 (KLLR17 p. 26; CSTWZ19 pp. 19–21).

## Model (each point is a reading choice listed in `ITEM.md`)

* **KLLR17** (`Eq89`–`Eq93`): `A, B` in a complete normed algebra `𝔸` over `ℝ` (a real Banach
  algebra; complex matrices with any algebra norm are one), `t ∈ ℝ`, derivatives in `t`.
* `ad A : 𝔸 →L[ℝ] 𝔸` is `B ↦ AB − BA = ⁅A, B⁆`. Its powers `ad_A^n` and its exponential
  `e^{ad_A} = NormedSpace.exp (ad A)` are taken in the Banach algebra `𝔸 →L[ℝ] 𝔸` (operator norm).
* The series `B + [A, B] + (1/2!)[A, [A, B]] + ⋯` is the `HasSum` of `n ↦ (1/n!) ad_A^n(B)`.
* `[A, B]_n` is `bracketN A B n`, KLLR17's recursion.
* **CSTWZ19** (`Eq39`, `Theorem10`): operators are complex matrices `Matrix ι ι ℂ` over a finite
  type `ι`, with Mathlib's L2 operator norm (`open scoped Matrix.Norms.L2Operator`), the spectral
  norm; `τ ∈ ℝ`; `∫₀^τ` is the oriented interval integral `∫ τ₂ in 0..τ` (also for `τ < 0`).
* Layers are indexed from `0`: `A : Fin s → Matrix ι ι ℂ`, and `A i` is CSTWZ's `A_{i+1}`. A
  composition `q₁ + ⋯ + q_k = p` is `q : Fin k → ℕ` in `Finset.Nat.antidiagonalTuple k p`, with
  `q i` for `q_{i+1}`; CSTWZ's `q_k` is `q (Fin.last _)`.
* `p ≥ 1` in (39) and (46) ("Taylor's theorem to order `p − 1`"); for `p = 0`, (46) is false
  (`𝒞 = 0` and the polynomial part is empty). The bounds (48)–(49) are stated for every `p`.
* "Anti-Hermitian" is `Aᴴ = −A`.
-/

namespace QCertBench.HADAMARDLEMMA

open Matrix
open scoped Matrix.Norms.L2Operator Nat ContDiff

section Banach

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- `ad_A(B) := [A, B] = AB − BA` (KLLR17 Lemma 19, CSTWZ19 (39)), as a continuous `ℝ`-linear
operator on `𝔸`: left multiplication by `A` minus right multiplication by `A`. Its powers
`ad_A^n` and its exponential `e^{ad_A}` live in the Banach algebra `𝔸 →L[ℝ] 𝔸`. -/
noncomputable def ad (A : 𝔸) : 𝔸 →L[ℝ] 𝔸 :=
  ContinuousLinearMap.mul ℝ 𝔸 A - (ContinuousLinearMap.mul ℝ 𝔸).flip A

/-- KLLR17's nested commutators (91): `[A, B]_0 := B` and `[A, B]_n := [A, [A, B]_{n−1}]`. -/
def bracketN (A B : 𝔸) : ℕ → 𝔸
  | 0 => B
  | n + 1 => ⁅A, bracketN A B n⁆

/-- KLLR17's `f(t) := e^{tA} B e^{−tA}`. -/
noncomputable def conjPath (A B : 𝔸) (t : ℝ) : 𝔸 :=
  NormedSpace.exp (t • A) * B * NormedSpace.exp (-(t • A))

end Banach

/-- **KLLR17 Lemma 19, Eq. (89)**: in a real Banach algebra, `e^A B e^{−A} = e^{ad_A}(B)`, and the
series `B + [A, B] + (1/2!)[A, [A, B]] + ⋯ = ∑_{n≥0} (1/n!) ad_A^n(B)` converges to it. -/
def Eq89 : Prop :=
  ∀ (𝔸 : Type) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸),
    NormedSpace.exp A * B * NormedSpace.exp (-A) = NormedSpace.exp (ad A) B ∧
    HasSum (fun n : ℕ => ((n ! : ℝ)⁻¹) • (ad A ^ n) B)
      (NormedSpace.exp A * B * NormedSpace.exp (-A))

/-- **KLLR17 Eq. (90)**: `f(t) = e^{tA}Be^{−tA}` has derivative
`e^{tA}ABe^{−tA} − e^{tA}BAe^{−tA} = e^{tA}[A, B]e^{−tA}` at every `t`. -/
def Eq90 : Prop :=
  ∀ (𝔸 : Type) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) (t : ℝ),
    HasDerivAt (conjPath A B)
        (NormedSpace.exp (t • A) * A * B * NormedSpace.exp (-(t • A)) -
          NormedSpace.exp (t • A) * B * A * NormedSpace.exp (-(t • A))) t ∧
      NormedSpace.exp (t • A) * A * B * NormedSpace.exp (-(t • A)) -
          NormedSpace.exp (t • A) * B * A * NormedSpace.exp (-(t • A)) =
        NormedSpace.exp (t • A) * ⁅A, B⁆ * NormedSpace.exp (-(t • A))

/-- **KLLR17 Eq. (91)**: `f` is smooth, and for every `n ≥ 0` and every `t`,
`f^{(n)}(t) = e^{tA}[A, B]_n e^{−tA}`. -/
def Eq91 : Prop :=
  ∀ (𝔸 : Type) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸),
    ContDiff ℝ ∞ (conjPath A B) ∧
      ∀ (n : ℕ) (t : ℝ), iteratedDeriv n (conjPath A B) t =
        NormedSpace.exp (t • A) * bracketN A B n * NormedSpace.exp (-(t • A))

/-- **KLLR17 Eq. (92)**: `f^{(n)}(0) = [A, B]_n = ad_A^n(B)`. -/
def Eq92 : Prop :=
  ∀ (𝔸 : Type) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) (n : ℕ),
    iteratedDeriv n (conjPath A B) 0 = bracketN A B n ∧ bracketN A B n = (ad A ^ n) B

/-- **KLLR17 Eq. (93)**: for every `t`, the Taylor series of `f` at `0` converges to `f(t)`,
`f(t) = ∑_{n≥0} f^{(n)}(0) tⁿ/n!`; termwise `[A, B]_n tⁿ = [tA, B]_n = ad_{tA}^n(B)`; and
`f(t) = ∑_{n≥0} ad_{tA}^n(B)/n! = e^{ad_{tA}}(B)`. -/
def Eq93 : Prop :=
  ∀ (𝔸 : Type) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) (t : ℝ),
    HasSum (fun n : ℕ => ((n ! : ℝ)⁻¹ * t ^ n) • iteratedDeriv n (conjPath A B) 0)
        (conjPath A B t) ∧
      (∀ n : ℕ, t ^ n • bracketN A B n = bracketN (t • A) B n ∧
        bracketN (t • A) B n = (ad (t • A) ^ n) B) ∧
      HasSum (fun n : ℕ => ((n ! : ℝ)⁻¹) • (ad (t • A) ^ n) B) (conjPath A B t) ∧
      conjPath A B t = NormedSpace.exp (ad (t • A)) B

/-- KLLR17 Lemma 19 with the displayed steps (90)–(93) of its proof. -/
def Lemma19 : Prop :=
  Eq89 ∧ Eq90 ∧ Eq91 ∧ Eq92 ∧ Eq93

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- CSTWZ19 (37): the conjugation `e^{τA_s} ⋯ e^{τA₁} B e^{−τA₁} ⋯ e^{−τA_s}`, with `A i` for
CSTWZ's `A_{i+1}`. The left product is `e^{τA (s−1)} ⋯ e^{τA 0}`, the right one
`e^{−τA 0} ⋯ e^{−τA (s−1)}`. -/
noncomputable def conj {s : ℕ} (A : Fin s → Matrix ι ι ℂ) (B : Matrix ι ι ℂ) (τ : ℝ) :
    Matrix ι ι ℂ :=
  (List.ofFn fun i => NormedSpace.exp (τ • A i)).reverse.prod * B *
    (List.ofFn fun i => NormedSpace.exp (-(τ • A i))).prod

/-- The nested commutator `ad_{A_k}^{q_k} ⋯ ad_{A₁}^{q₁}(B)` of CSTWZ19 (47) and (50), for layers
`A 0, …, A (k−1)` (CSTWZ's `A₁, …, A_k`) and exponents `q 0, …, q (k−1)` (CSTWZ's
`q₁, …, q_k`): `ad_{A 0}^{q 0}` is applied first. -/
noncomputable def nestedAd {k : ℕ} (A : Fin k → Matrix ι ι ℂ) (q : Fin k → ℕ)
    (B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (List.ofFn fun i => ad (A i) ^ q i).reverse.prod B

/-- CSTWZ19 (47): the operator-valued function `𝒞(τ)`. The outer sum runs over the layer
`k : Fin s` (CSTWZ's `k + 1`); the inner one over `q₁ + ⋯ + q_{k+1} = p` with `q_{k+1} ≠ 0`,
where `q_{k+1}` is `q (Fin.last k)` and `q₁, …, q_k` are `q (Fin.castSucc i)`, `i : Fin k`. The
outer factors are `e^{τA_s} ⋯ e^{τA_{k+2}}` and `e^{−τA_{k+2}} ⋯ e^{−τA_s}` (the layers `i > k`;
a layer `i ≤ k` contributes the factor `1`). The nested commutator is taken over the first `k + 1`
layers, `A (Fin.castLE _ i)` for `i : Fin (k + 1)`. -/
noncomputable def remainder {s : ℕ} (A : Fin s → Matrix ι ι ℂ) (B : Matrix ι ι ℂ) (p : ℕ)
    (τ : ℝ) : Matrix ι ι ℂ :=
  ∑ k : Fin s,
    ∑ q ∈ (Finset.Nat.antidiagonalTuple ((k : ℕ) + 1) p).filter
        (fun q => q (Fin.last (k : ℕ)) ≠ 0),
      (List.ofFn fun i : Fin s => if k < i then NormedSpace.exp (τ • A i) else 1).reverse.prod *
        (∫ τ₂ in (0 : ℝ)..τ,
          ((τ - τ₂) ^ (q (Fin.last (k : ℕ)) - 1) *
                τ ^ (∑ i : Fin (k : ℕ), q (Fin.castSucc i)) /
              (((q (Fin.last (k : ℕ)) - 1)! * ∏ i : Fin (k : ℕ), (q (Fin.castSucc i))! : ℕ) :
                ℝ)) •
            (NormedSpace.exp (τ₂ • A k) *
              nestedAd (fun i : Fin ((k : ℕ) + 1) => A (Fin.castLE k.isLt i)) q B *
              NormedSpace.exp (-(τ₂ • A k)))) *
        (List.ofFn fun i : Fin s => if k < i then NormedSpace.exp (-(τ • A i)) else 1).prod

/-- CSTWZ19 (45) and (50): `α_comm(A_s, …, A₁, B) = ∑_{q₁+⋯+q_s=p} (p choose q₁ ⋯ q_s)
‖ad_{A_s}^{q_s} ⋯ ad_{A₁}^{q₁}(B)‖`, with the multinomial coefficient `Nat.multinomial`. -/
noncomputable def alphaComm {s : ℕ} (A : Fin s → Matrix ι ι ℂ) (B : Matrix ι ι ℂ) (p : ℕ) : ℝ :=
  ∑ q ∈ Finset.Nat.antidiagonalTuple s p, (Nat.multinomial Finset.univ q : ℝ) * ‖nestedAd A q B‖

end Matrix

/-- **CSTWZ19 Eq. (39)**: for `p ≥ 1` and every real `τ`,
`e^{τA}Be^{−τA} = ∑_{n=0}^{p−1} ad_A^n(B) τⁿ/n!
  + ∫₀^τ dτ₂ e^{(τ−τ₂)A} ad_A^p(B) e^{−(τ−τ₂)A} τ₂^{p−1}/(p−1)!`. -/
def Eq39 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) (p : ℕ), 1 ≤ p → ∀ τ : ℝ,
    NormedSpace.exp (τ • A) * B * NormedSpace.exp (-(τ • A)) =
      ∑ n ∈ Finset.range p, (τ ^ n / n !) • (ad A ^ n) B +
        ∫ τ₂ in (0 : ℝ)..τ, (τ₂ ^ (p - 1) / (p - 1)!) •
          (NormedSpace.exp ((τ - τ₂) • A) * (ad A ^ p) B *
            NormedSpace.exp (-((τ - τ₂) • A)))

/-- **CSTWZ19 Theorem 10**, Eqs. (46)–(50). For matrices `A₁, …, A_s, B` and every `p`:
(46) if `p ≥ 1`, there are `C₀, …, C_{p−1}`, independent of `τ`, with
`e^{τA_s} ⋯ e^{τA₁}Be^{−τA₁} ⋯ e^{−τA_s} = C₀ + C₁τ + ⋯ + C_{p−1}τ^{p−1} + 𝒞(τ)` for every real
`τ`, where `𝒞` is (47);
(48) `‖𝒞(τ)‖ ≤ α_comm |τ|^p/p! e^{2|τ| ∑_k ‖A_k‖}` for every real `τ`; and
(49) `‖𝒞(τ)‖ ≤ α_comm |τ|^p/p!` for every real `τ` when every `A_k` is anti-Hermitian. -/
def Theorem10 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (s : ℕ) (A : Fin s → Matrix ι ι ℂ)
    (B : Matrix ι ι ℂ) (p : ℕ),
    (1 ≤ p → ∃ C : Fin p → Matrix ι ι ℂ, ∀ τ : ℝ,
        conj A B τ = ∑ j : Fin p, (τ ^ (j : ℕ)) • C j + remainder A B p τ) ∧
      (∀ τ : ℝ, ‖remainder A B p τ‖ ≤
        alphaComm A B p * |τ| ^ p / p ! * Real.exp (2 * |τ| * ∑ k, ‖A k‖)) ∧
      ((∀ k, (A k)ᴴ = -A k) → ∀ τ : ℝ,
        ‖remainder A B p τ‖ ≤ alphaComm A B p * |τ| ^ p / p !)

/-- The statement of item `HADAMARDLEMMA`: KLLR17 Lemma 19 with (90)–(93), CSTWZ19 (39), and
CSTWZ19 Theorem 10 with (46)–(50). -/
def Statement : Prop :=
  Lemma19 ∧ Eq39 ∧ Theorem10

end QCertBench.HADAMARDLEMMA
