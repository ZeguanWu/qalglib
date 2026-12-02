import QCertBench.ROT2.Statement

/-!
# BBHTAVG: average success over random iteration counts (statement)

Item `BBHTAVG` (`items/BBHTAVG/ITEM.md`), library block `bbhtavg`, using block `rot2`
(`QCertBench.ROT2.Statement`). This file states; it proves nothing. `QCertBench.BBHTAVG.Main`
states `statement : Statement`, which step 3 proves.

## Source

M. Boyer, G. Brassard, P. Høyer, A. Tapp, *Tight bounds on quantum searching*,
arXiv:quant-ph/9605034v1 (library source `BBHT`, registry key `arxiv:quant-ph/9605034`), §4, p. 3:
* **Lemma 1**: "For any real numbers `α` and `β`, and any positive integer `m`,
  `∑_{j=0}^{m−1} cos(α + 2βj) = sin(mβ) cos(α + (m − 1)β) / sin β`. In particular, when `α = β`,
  `∑_{j=0}^{m−1} cos((2j + 1)α) = sin(2mα) / (2 sin α)`."
* **Lemma 2**: "Let `t` be the (unknown) number of solutions and let `θ` be such that
  `sin²θ = t/N`. Let `m` be an arbitrary positive integer. Let `j` be an integer chosen at random
  according to the uniform distribution between `0` and `m − 1`. If we observe the register after
  applying `j` iterations of Grover's algorithm starting from the initial state
  `|Ψ₀⟩ = ∑_i (1/√N)|i⟩`, the probability of obtaining a solution is exactly
  `P_m = 1/2 − sin(4mθ) / (4m sin(2θ))`. In particular `P_m ≥ 1/4` when `m ≥ 1/sin(2θ)`."
* the proof's first line: `P_m = ∑_{j=0}^{m−1} (1/m) sin²((2j + 1)θ)`.

Formulas were checked against the rendered PDF page on 2026-10-31.

The library block `bbhtavg` states Lemma 2 for any process whose success probability after `j`
iterations is `sin²((2j + 1)θ)`; that is `Average`.

## Model (each point is a reading choice listed in `items/BBHTAVG/ITEM.md`)

* `sin β ≠ 0`, `sin α ≠ 0` and `sin(2θ) ≠ 0` are explicit hypotheses: the printed formulas divide
  by these numbers. `sin(2θ) ≠ 0` means `0 < t < N` when `sin²θ = t/N`.
* The "in particular" of Lemma 2 needs `0 < sin(2θ)`, an explicit hypothesis of that part.
* `θ` is any real number with `sin²θ = t/N` (the source gives no range), and `m` is a natural
  number with `0 < m`.
* "`j` uniform, then observe" is the average `average m p` of the probabilities `p j` after `j`
  iterations, the first line of the source's proof.
* The register has `N` basis states, `Fin N`, for any `N` (BBHT's table `T[0 … N − 1]`). The
  solutions are any set `A` of labels (BBHT's `A = {i | T[i] = x}`), and `t = A.card`.
* Grover's iteration is item `ROT2`'s `iter` for the span of the solutions and `|Ψ₀⟩`; `Sanity.lean`
  checks BBHT's recurrence for it.
* A claim holds for every `N`, `A`, `θ` and `m`. Lemmas 1 and 2 carry no cost claim, so none is
  stated here.
-/

namespace QCertBench.BBHTAVG

noncomputable section

/-- The average of `p j` over `j` uniform in `{0, …, m − 1}`: `∑_{j=0}^{m−1} (1/m) p j`. -/
def average (m : ℕ) (p : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (1 / (m : ℝ)) * p j

/-- The printed closed form `P_m = 1/2 − sin(4mθ) / (4m sin(2θ))`. -/
def closedForm (m : ℕ) (θ : ℝ) : ℝ :=
  1 / 2 - Real.sin (4 * m * θ) / (4 * m * Real.sin (2 * θ))

/-- The register of BBHT's search: one basis state for each label `0 ≤ i < N`. -/
abbrev Register (N : ℕ) : Type := EuclideanSpace ℂ (Fin N)

/-- The basis state `|i⟩`. -/
def basisState {N : ℕ} (i : Fin N) : Register N :=
  EuclideanSpace.single i 1

/-- `|Ψ₀⟩ = ∑_i (1/√N)|i⟩`. -/
def initialState (N : ℕ) : Register N :=
  ∑ i, (((1 / Real.sqrt N : ℝ) : ℂ)) • basisState i

/-- The span of the solution states `|i⟩`, `i ∈ A`. -/
def solutionSpace {N : ℕ} (A : Finset (Fin N)) : Submodule ℂ (Register N) :=
  Submodule.span ℂ (basisState '' (A : Set (Fin N)))

/-- One iteration of Grover's algorithm: item `ROT2`'s `Q = −R_ψ R_K`, with `K` the span of the
solutions and `ψ = |Ψ₀⟩`. -/
def groverIteration {N : ℕ} (A : Finset (Fin N)) : Register N →L[ℂ] Register N :=
  ROT2.iter (solutionSpace A) (initialState N)

/-- The probability that observing the register in state `φ` gives a solution. -/
def solutionProb {N : ℕ} (A : Finset (Fin N)) (φ : Register N) : ℝ :=
  ∑ i ∈ A, ‖φ i‖ ^ 2

/-- **BBHT Lemma 1**, first display. -/
def Lemma1 : Prop :=
  ∀ (α β : ℝ) (m : ℕ), 0 < m → Real.sin β ≠ 0 →
    ∑ j ∈ Finset.range m, Real.cos (α + 2 * β * j) =
      Real.sin (m * β) * Real.cos (α + (m - 1) * β) / Real.sin β

/-- **BBHT Lemma 1**, second display (`α = β`). -/
def Lemma1Special : Prop :=
  ∀ (α : ℝ) (m : ℕ), 0 < m → Real.sin α ≠ 0 →
    ∑ j ∈ Finset.range m, Real.cos ((2 * j + 1) * α) = Real.sin (2 * m * α) / (2 * Real.sin α)

/-- **Library block `bbhtavg`**: if the success probability after `j` iterations is
`sin²((2j + 1)θ)` for each `j < m`, the average over `j` uniform in `{0, …, m − 1}` is the closed
form; and it is at least `1/4` once `m ≥ 1/sin(2θ)`, for `sin(2θ) > 0`. -/
def Average : Prop :=
  ∀ (θ : ℝ) (m : ℕ) (p : ℕ → ℝ), 0 < m → Real.sin (2 * θ) ≠ 0 →
    (∀ j < m, p j = Real.sin ((2 * j + 1) * θ) ^ 2) →
    average m p = closedForm m θ ∧
      (0 < Real.sin (2 * θ) → 1 / Real.sin (2 * θ) ≤ m → 1 / 4 ≤ average m p)

/-- **BBHT Lemma 2**: for `t = A.card` solutions among `N` labels and `sin²θ = t/N`, the
probability of obtaining a solution, for `j` uniform in `{0, …, m − 1}`, after `j` iterations
from `|Ψ₀⟩`, is exactly the closed form; and it is at least `1/4` once `m ≥ 1/sin(2θ)`, for
`sin(2θ) > 0`. -/
def Lemma2 : Prop :=
  ∀ (N : ℕ) (A : Finset (Fin N)) (θ : ℝ) (m : ℕ),
    Real.sin θ ^ 2 = (A.card : ℝ) / N → 0 < m → Real.sin (2 * θ) ≠ 0 →
    let P := average m (fun j => solutionProb A ((groverIteration A ^ j) (initialState N)))
    P = closedForm m θ ∧ (0 < Real.sin (2 * θ) → 1 / Real.sin (2 * θ) ≤ m → 1 / 4 ≤ P)

/-- The statement of item `BBHTAVG`: BBHT Lemmas 1 and 2 and the block's form of Lemma 2. -/
def Statement : Prop :=
  Lemma1 ∧ Lemma1Special ∧ Average ∧ Lemma2

end

end QCertBench.BBHTAVG
