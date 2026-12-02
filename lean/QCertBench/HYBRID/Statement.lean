import Mathlib

/-!
# HYBRID: error accumulation in products of unitaries (statement)

Item `HYBRID` (`items/HYBRID/ITEM.md`), library block `hybrid`, which uses block `opnorm`
(Mathlib's matrix L2 operator norm). This file states; it proves nothing.
`QCertBench.HYBRID.Main` states `statement : Statement ι α`, which step 3 proves.

## Sources

L. Lin, *Lecture notes on quantum algorithms for scientific computation*, arXiv:2201.08309v1
(library source `LL`, registry key `arxiv:2201.08309`), §1.6, p. 19:
* **Proposition 1.12 (Hybrid argument).** Given unitaries `U₁, Ũ₁, …, U_K, Ũ_K ∈ ℂ^{N×N}`
  satisfying (1.65) `‖Uᵢ − Ũᵢ‖ ≤ ε` for all `i = 1, …, K`, we have
  (1.66) `‖U_K ⋯ U₁ − Ũ_K ⋯ Ũ₁‖ ≤ Kε`.
* The proof ends with Eq. (1.68): `‖U_K ⋯ U₁ − Ũ_K ⋯ Ũ₁‖ ≤ ∑_{i=1}^K ‖Uᵢ − Ũᵢ‖ ≤ Kε`.
* `‖A‖ = sup_{⟨ψ|ψ⟩=1} ‖A|ψ⟩‖` is the operator norm (p. 20, after Eq. (1.74); §1.11).

R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6 (library source `dW`,
registry key `arxiv:1907.09415`), Ch. 9, footnote 4, p. 72: an `(n+a)`-qubit unitary `Ũ` that
approximates an `n`-qubit unitary `U`, with `a` auxiliary qubits that "start in state `|0^a⟩` and
should end in something close to state `|0^a⟩`", has error
`max_ψ ‖(U|ψ⟩)|0^a⟩ − Ũ(|ψ⟩|0^a⟩)‖`, measured on the subspace where the last `a` qubits are
`|0⟩`; "this way of measuring error still allows you to analyze a sequence of approximate
unitaries using triangle inequality in a way that the errors add up at most linearly (as in
Ex 4.4)."

Formulas checked against rendered PDF pages on 2026-10-28 (LL p. 19, dW p. 72).

## Model (each point is a reading choice listed in `ITEM.md`)

* Matrices over `ℂ` indexed by a finite type: `ι` for LL's `ℂ^{N×N}` (`ι = Fin N`) and for
  de Wolf's `n` qubits (`ι = Fin (2^n)`). The ancilla form uses `ι × α`: system `ι`, ancilla `α`,
  and a basis label `a₀ : α` for de Wolf's `|0^a⟩`.
* `‖·‖` is Mathlib's L2 operator norm on matrices, also rectangular ones
  (`Matrix.instL2OpNormedAddCommGroup`, opened by `open scoped Matrix.Norms.L2Operator`).
  It is the only norm on `Matrix` in scope here.
* `V i` is the source's `Ũᵢ` (a Lean name cannot carry the tilde). Sequences are indexed
  `1, …, K` as in LL: `U V : ℕ → Matrix _ _ ℂ`, and only `U 1, …, U K`, `V 1, …, V K` enter.
-/

namespace QCertBench.HYBRID

open Matrix
open scoped Matrix.Norms.L2Operator

/-- `orderedProd U K = U K * ⋯ * U 2 * U 1`, LL's `U_K ⋯ U₁`: `U 1` acts first.
`orderedProd U 0 = 1`, the empty product. -/
def orderedProd {n : Type*} [Fintype n] [DecidableEq n] (U : ℕ → Matrix n n ℂ) :
    ℕ → Matrix n n ℂ
  | 0 => 1
  | k + 1 => U (k + 1) * orderedProd U k

/-- `J : |ψ⟩ ↦ |ψ⟩|a₀⟩`, the system `ι` placed in `ι × α` with the ancilla in `a₀` (de Wolf's
`|ψ⟩|0^a⟩`). The entry at `((j, a), i)` is `1` if `(j, a) = (i, a₀)` and `0` otherwise.
`ι` is explicit because nothing else fixes it: with `ι` unknown, `ancillaIn a₀ * U` elaborates
with the product of Mathlib's type synonym `CStarMatrix` instead of `Matrix`'s. -/
def ancillaIn (ι : Type*) {α : Type*} [DecidableEq ι] [DecidableEq α] (a₀ : α) :
    Matrix (ι × α) ι ℂ :=
  Matrix.of fun p i => if p = (i, a₀) then 1 else 0

/-- de Wolf's error on the subspace where the ancilla is `a₀` (Ch. 9 footnote 4), for `U` on the
system and `V` on system and ancilla: `max_ψ ‖(U|ψ⟩)|a₀⟩ − V(|ψ⟩|a₀⟩)‖ = ‖J U − V J‖`. -/
noncomputable def ancillaErr {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (a₀ : α) (U : Matrix ι ι ℂ) (V : Matrix (ι × α) (ι × α) ℂ) : ℝ :=
  ‖ancillaIn ι a₀ * U - V * ancillaIn ι a₀‖

variable (ι α : Type*) [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- **LL Proposition 1.12** (Eqs. (1.65)–(1.66)): if `‖Uᵢ − Vᵢ‖ ≤ ε` for the unitaries
`U₁, V₁, …, U_K, V_K`, then `‖U_K ⋯ U₁ − V_K ⋯ V₁‖ ≤ Kε`. -/
def Prop112 : Prop :=
  ∀ (K : ℕ) (U V : ℕ → Matrix ι ι ℂ) (ε : ℝ),
    (∀ i ∈ Finset.Icc 1 K, U i ∈ unitaryGroup ι ℂ ∧ V i ∈ unitaryGroup ι ℂ) →
    (∀ i ∈ Finset.Icc 1 K, ‖U i - V i‖ ≤ ε) →
    ‖orderedProd U K - orderedProd V K‖ ≤ K * ε

/-- **LL Eq. (1.68)**, its first inequality: for unitaries `U₁, V₁, …, U_K, V_K`,
`‖U_K ⋯ U₁ − V_K ⋯ V₁‖ ≤ ∑_{i=1}^K ‖Uᵢ − Vᵢ‖`. This is the block's form, with
`εᵢ = ‖Uᵢ − Vᵢ‖`. -/
def Eq168 : Prop :=
  ∀ (K : ℕ) (U V : ℕ → Matrix ι ι ℂ),
    (∀ i ∈ Finset.Icc 1 K, U i ∈ unitaryGroup ι ℂ ∧ V i ∈ unitaryGroup ι ℂ) →
    ‖orderedProd U K - orderedProd V K‖ ≤ ∑ i ∈ Finset.Icc 1 K, ‖U i - V i‖

/-- **de Wolf Ch. 9 footnote 4**: errors measured on the ancilla-`a₀` subspace add up at most
linearly. For unitaries `Uᵢ` on the system and `Vᵢ` on system and ancilla, the error of
`V_K ⋯ V₁` against `U_K ⋯ U₁` is at most the sum of the errors of the steps. -/
def AncillaForm : Prop :=
  ∀ (a₀ : α) (K : ℕ) (U : ℕ → Matrix ι ι ℂ) (V : ℕ → Matrix (ι × α) (ι × α) ℂ),
    (∀ i ∈ Finset.Icc 1 K, U i ∈ unitaryGroup ι ℂ ∧ V i ∈ unitaryGroup (ι × α) ℂ) →
    ancillaErr a₀ (orderedProd U K) (orderedProd V K) ≤
      ∑ i ∈ Finset.Icc 1 K, ancillaErr a₀ (U i) (V i)

/-- The statement of item `HYBRID`: LL Proposition 1.12, LL Eq. (1.68), and de Wolf's
ancilla-subspace form. -/
def Statement : Prop :=
  Prop112 ι ∧ Eq168 ι ∧ AncillaForm ι α

end QCertBench.HYBRID
