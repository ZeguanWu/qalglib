import QCertBench.SYMMPOLY.Defs

/-!
# SYMMPOLY: the statement

The claims of item `SYMMPOLY` about the definitions in `QCertBench.SYMMPOLY.Defs`. Source: R. Beals,
H. Buhrman, R. Cleve, M. Mosca, R. de Wolf, *Quantum lower bounds by polynomials*,
arXiv:quant-ph/9802049v3 (`BBCMW01`), §3.1, p. 3: the symmetrization, Lemma 3.2 (Minsky, Papert) and
its proof.

* `SymValue`: the value of `p^{sym}` at `X` is `(∑_{π ∈ S_N} p(π(X)))/N!` (the printed definition).
* `SymDegree`: "`p^{sym}` is a polynomial of degree at most the degree of `p`".
* `SymSymmetric`: `p^{sym}` is symmetric ("Since `p^{sym}` is symmetrical").
* `SymExpansion`: for multilinear `p`, `p^{sym} = a₀ + a₁V₁ + … + a_dV_d` with `d` the degree of
  `p^{sym}` and `V_j` the elementary symmetric polynomials.
* `EsymmValue`: "`V_j` assumes value `(|X| choose j)` on `X`".
* `ChoosePoly`: `(k choose j) = k(k − 1)…(k − j + 1)/j!` "is a polynomial of degree `j`" of `k`.
* `Lemma32` (Minsky, Papert): "If `p` is a multilinear polynomial, then there exists a polynomial
  `q : ℝ → ℝ`, of degree at most the degree of `p`, such that `p^{sym}(X) = q(|X|)` for all
  `X ∈ {0, 1}^N`."

The first six are the steps of the printed proof of Lemma 3.2, which asserts them with "Note that"
and "Since"; they are local derivations the proof uses (AGENTS.md rule 4).

## Not stated (reading choice R8 in `ITEM.md`)

* **Theorem 3.3 (Paturi), p. 3**, quoted from "[27, Theorem 1]", and **Theorem 4.12 (Ehlich, Zeller;
  Rivlin, Cheney), p. 7**, quoted from "[11, 28]": BBCMW01 cites them without proof (rule 5).
* The definitions that only Theorem 3.3 uses (symmetric `f`, `f_k`, `Γ(f)`) and the examples after it,
  whose degree conclusions rest on Theorem 3.3.

## Modeling choices (reading choices in `ITEM.md`)

* Polynomials are `MvPolynomial (Fin N) ℝ` with `totalDegree`, and multilinear is item `QUERYPOLY`'s
  `IsMultilinear` (R2). The printed "`p : ℝ^n → ℝ`" in Lemma 3.2 is read with `n = N` (issue SP-1).
* `p^{sym}` is the polynomial `sym p` (R3); `SymValue` ties it to the printed average.
* `X ∈ {0, 1}^N` is `x : Fin N → Fin 2` through `QUERYPOLY.cube`, and `|X|` is `weight x` (R4).
* `q` is a real polynomial `Polynomial ℝ` with degree `natDegree` (R5).
* The expansion of the proof is a polynomial identity with `d = totalDegree (sym p)` (R6).
* Every `N`, although §3.1 says "For convenience we will assume `N` even" (R7).

Auto-approved 2026-11-10 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.SYMMPOLY

open MvPolynomial QCertBench.QUERYPOLY

noncomputable section

/-- **The definition of `p^{sym}`** (p. 3): `p^{sym}(X) = (∑_{π ∈ S_N} p(π(X)))/N!` at every
`X ∈ ℝ^N`, with `π(X) = (x_{π(0)}, …, x_{π(N−1)}) = X ∘ π`. -/
def SymValue : Prop :=
  ∀ (N : ℕ) (p : MvPolynomial (Fin N) ℝ) (X : Fin N → ℝ),
    eval X (sym p) = (∑ π : Equiv.Perm (Fin N), eval (X ∘ π) p) / (N.factorial : ℝ)

/-- **"Note that `p^{sym}` is a polynomial of degree at most the degree of `p`"** (p. 3), for every
real polynomial `p`. -/
def SymDegree : Prop :=
  ∀ (N : ℕ) (p : MvPolynomial (Fin N) ℝ), (sym p).totalDegree ≤ p.totalDegree

/-- **"Since `p^{sym}` is symmetrical"** (p. 3, proof of Lemma 3.2): `p^{sym}` is unchanged by every
permutation of the variables, for every real polynomial `p`. -/
def SymSymmetric : Prop :=
  ∀ (N : ℕ) (p : MvPolynomial (Fin N) ℝ), (sym p).IsSymmetric

/-- **"… it can be written as `p^{sym}(X) = a₀ + a₁V₁ + a₂V₂ + … + a_dV_d`, for some `a_i ∈ ℝ`"**
(p. 3, proof of Lemma 3.2), where `d` is the degree of `p^{sym}` and `V_j` is the sum of the products
of `j` different variables (`esymm`), for every multilinear real `p`, as polynomials. -/
def SymExpansion : Prop :=
  ∀ (N : ℕ) (p : MvPolynomial (Fin N) ℝ), IsMultilinear p →
    ∃ a : ℕ → ℝ, sym p =
      ∑ j ∈ Finset.range ((sym p).totalDegree + 1), C (a j) * esymm (Fin N) ℝ j

/-- **"Note that `V_j` assumes value `(|X| choose j)` on `X`"** (p. 3, proof of Lemma 3.2), at every
`X ∈ {0, 1}^N` and every `j`. -/
def EsymmValue : Prop :=
  ∀ (N j : ℕ) (x : Fin N → Fin 2),
    eval (cube ℝ x) (esymm (Fin N) ℝ j) = ((weight x).choose j : ℝ)

/-- **"`(|X| choose j) = |X|(|X| − 1)(|X| − 2)…(|X| − j + 1)/j!` …, which is a polynomial of degree
`j` of `|X|`"** (p. 3, proof of Lemma 3.2): `chooseP j` has degree `j` and gives `(k choose j)` at
every natural number `k`. -/
def ChoosePoly : Prop :=
  ∀ j : ℕ, (chooseP j).natDegree = j ∧ ∀ k : ℕ, (chooseP j).eval (k : ℝ) = (k.choose j : ℝ)

/-- **`BBCMW01` Lemma 3.2 (Minsky, Papert)**, p. 3: "If `p : ℝ^n → ℝ` is a multilinear polynomial,
then there exists a polynomial `q : ℝ → ℝ`, of degree at most the degree of `p`, such that
`p^{sym}(X) = q(|X|)` for all `X ∈ {0, 1}^N`", for every `N`, with `n = N` (issue SP-1). -/
def Lemma32 : Prop :=
  ∀ (N : ℕ) (p : MvPolynomial (Fin N) ℝ), IsMultilinear p →
    ∃ q : Polynomial ℝ, q.natDegree ≤ p.totalDegree ∧
      ∀ x : Fin N → Fin 2, eval (cube ℝ x) (sym p) = q.eval (weight x : ℝ)

/-- The statement of item `SYMMPOLY`. -/
def Statement : Prop :=
  SymValue ∧ SymDegree ∧ SymSymmetric ∧ SymExpansion ∧ EsymmValue ∧ ChoosePoly ∧ Lemma32

end

end QCertBench.SYMMPOLY
