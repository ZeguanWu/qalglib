import QCertBench.HELSTROM.Model

/-!
# ADVPOS: the lower-bound query model and the adversary's progress measure (definitions)

Item `ADVPOS` (`items/ADVPOS/ITEM.md`), library block `advpos`, the first target of family `ADV`.
This file only defines; it states and proves nothing. `QCertBench.ADVPOS.Statement` states the
item's claims about these definitions. The second target `advgen` and other lower-bound items can
build on this file, so every definition below is part of the frozen statement.

## Source

A. Ambainis, *Quantum lower bounds by quantum arguments*, arXiv:quant-ph/0002066v1 (library source
`Amb02`), checked against rendered PDF pages on 2026-11-01:

* §2, p. 2: "A quantum computation with `T` queries is just a sequence of unitary transformations
  `U₀ → O → U₁ → O → … → U_{T-1} → O → U_T`. `U_j`'s can be arbitrary unitary transformations that
  do not depend on the input bits". Basis states are `|i, b, z⟩`, "`b` is one bit and `z` consists
  of all other bits"; `O` maps `|i, b, z⟩` to `|i, b ⊕ x_i, z⟩`. "Also, we can define that `O` maps
  `|i, b, z⟩` to `(-1)^{b·x_i}|i, b, z⟩`". "The computation starts with a state `|0⟩`. Then, we apply
  `U₀, O, …, O, U_T` and measure the final state."
* §2, p. 3: `f` is computed with bounded error "if, for every `x`, the probability that the rightmost
  bit of `U_T O_x U_{T-1} … O_x U₀|0⟩` equals `f(x)` is at least `1 - ε` for some fixed `ε < 1/2`".
* §3, p. 4, Lemma 1 and its proof: `(ρ_end)_{xy} = α_x α_y ∑_{z,v} a*_{z,v} b_{z,v}`.
* §5.1, pp. 6–7, Theorem 2 and its proof: the superposition `(2|X|)^{-1/2} ∑_{x∈X}|x⟩ +
  (2|Y|)^{-1/2} ∑_{y∈Y}|y⟩`, and `S_i` "the sum of `|(ρ_i)_{xy}|` over all `x, y` such that
  `(x, y) ∈ R`".
* §6.1, pp. 9–10, Theorem 6: `l_{x,i}`, `l_{y,i}`, `l_max`, and the query `|i, a, z⟩ ↦ |i, a ⊕ x_i, z⟩`
  with `a` a string of bits.
* §7, p. 12, prints `(ρ_t)_{xy} = (1/(4|X||Y|)) ⟨φ^t_x|φ^t_y⟩`, in a remark without proof. That is not what
  the superposition above gives, so it is not used (`ITEM.md`, issue ADVPOS-1).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Algorithms** (`Algorithm`) are the source's sequence: a start label `|0⟩`, the unitary `U₀`, and
  the list `U₁, …, U_T`, on a workspace with any finite set `W` of basis labels. An `Algorithm` holds
  no query and no input, so it is chosen before the input and cannot depend on it. The `U_j` are
  arbitrary elements of Mathlib's `Matrix.unitaryGroup`. This is why the program model
  `QCertBench.Query.Program` of item `AA` is not used: its operators between queries are circuits
  over a fixed gate alphabet on qubits, too narrow to quantify over "arbitrary unitary
  transformations"; see `ITEM.md`, reading R2, for the relation between the two.
* **The query count** is `Algorithm.queries`, the length of `U₁, …, U_T`. The same list gives the
  states `Algorithm.stateAfter`, so count and semantics come from one program.
* **Queries.** The workspace labels of a query are `P × A × Z`: a position `i : P`, a query register
  `a : A`, the rest `z : Z`, any finite `Z`. `xorQuery` is `|i, a, z⟩ ↦ |i, a + x_i, z⟩`, the source's
  `⊕` when `A` is `Fin 2` (Theorem 2) or `Fin k → Fin 2` (Theorem 6). `phaseQuery` is the phase query
  `|i, b, z⟩ ↦ (-1)^{b·x_i}|i, b, z⟩` (Theorem 2 and its proof). No inverse or controlled query is
  granted beyond these operators (the source grants none; both operators are their own inverse on
  bits).
* **The output** is any measurement `μ` of item `HELSTROM` (`IsMeasurement`, TQI Definition 2.34), with
  outcomes `α`, performed on the final state; outcome `a` has the Born probability
  `outcomeProb μ (ketbra ψ) a`. The source's "measure the final state and read the rightmost bit" is
  the special case `labelMeasurement`, with `g` the last bit of a label.
* **Bounded error** (`ComputesOn`): on every input in the domain `D`, the correct value has
  probability at least `1 - ε`. `D = Set.univ` is the source's "for every `x`".
* **The relation** (`IsAdversaryRelation`, `LocalBounds`, `lx`, `ly`, `lmax`) is printed in Theorems 2
  and 6. `X`, `Y` are non-empty and the degrees are natural numbers.
* **The progress measure.** `amp X Y` is the source's superposition over inputs, `rho` the entries of
  the source's `ρ_t` in the form of Lemma 1's proof, and `progress` is `S_t`. Only the absolute values
  of `rho` enter, so the quantum adversary's bipartite system is not modeled further; `Sanity.lean`
  shows that `rho` is an entry of the reduced density matrix of that system.
-/

namespace QCertBench.ADVPOS

open Matrix Finset QCertBench.DENSITY QCertBench.HELSTROM
open scoped InnerProductSpace

noncomputable section

/-! ## Algorithms and their states -/

section Algorithms

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The operator `U` acting on the states of the workspace. -/
def opAct (U : Matrix W W ℂ) : EuclideanSpace ℂ W →L[ℂ] EuclideanSpace ℂ W :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := W) U

/-- **`Amb02` §2, p. 2**: a quantum computation with `T` queries,
`U₀ → O → U₁ → O → … → U_{T-1} → O → U_T`, started in the basis state `|0⟩`. The workspace has the
basis labels `W`. The `U_j` are arbitrary unitaries, and they do not depend on the input, because
an `Algorithm` holds no input. -/
structure Algorithm (W : Type*) [Fintype W] [DecidableEq W] where
  /-- The label of the start state `|0⟩`. -/
  zero : W
  /-- The unitary `U₀`, applied before the first query. -/
  first : Matrix.unitaryGroup W ℂ
  /-- The unitaries `U₁, …, U_T` in time order; `U_j` follows the `j`-th query. -/
  rest : List (Matrix.unitaryGroup W ℂ)

namespace Algorithm

/-- The number of queries `T`, computed from the program. -/
def queries (A : Algorithm W) : ℕ :=
  A.rest.length

/-- The state of the algorithm after `t` queries when the query operator is `O`, the source's
`U_t O U_{t-1} ⋯ O U₀|0⟩`. It includes the unitary `U_t` that follows the `t`-th query, and for
`t ≥ T` it is the final state. -/
def stateAfter (A : Algorithm W) (O : Matrix W W ℂ) (t : ℕ) : EuclideanSpace ℂ W :=
  (A.rest.take t).foldl (fun ψ U => opAct (U : Matrix W W ℂ) (opAct O ψ))
    (opAct (A.first : Matrix W W ℂ) (EuclideanSpace.single A.zero 1))

/-- The final state `U_T O U_{T-1} ⋯ O U₀|0⟩` (`Amb02` §2, p. 3). -/
def finalState (A : Algorithm W) (O : Matrix W W ℂ) : EuclideanSpace ℂ W :=
  A.stateAfter O A.queries

end Algorithm

/-- **Bounded error** (`Amb02` §2, p. 3). On every input `x ∈ D`, performing the measurement `μ` on
the final state gives the correct value `f x` with probability at least `1 - ε`. The query operator
on input `x` is `Q x`. The probability is the Born rule of item `HELSTROM`, `⟨μ(a), |ψ⟩⟨ψ|⟩`. -/
def ComputesOn {I α : Type*} (A : Algorithm W) (Q : I → Matrix W W ℂ) (μ : α → Matrix W W ℂ)
    (f : I → α) (D : Set I) (ε : ℝ) : Prop :=
  ∀ x ∈ D, 1 - ε ≤ outcomeProb μ (ketbra (A.finalState (Q x))) (f x)

/-- The source's way of reading the output: measure all of the workspace in the basis of labels and
report `g w` for the label `w` obtained (`Amb02` §2, p. 2: "The result of the computation is the
rightmost bit of the state obtained by the measurement", where `g` is the last bit of a label). -/
def labelMeasurement {α : Type*} [DecidableEq α] (g : W → α) (a : α) : Matrix W W ℂ :=
  Matrix.diagonal fun w => if g w = a then 1 else 0

end Algorithms

/-! ## The query operators (`Amb02` §2, p. 2; §6.1, p. 10) -/

section Queries

variable {P A : Type*} (Z : Type*) [DecidableEq P] [DecidableEq A] [DecidableEq Z]

/-- **`Amb02` §2, p. 2, and §6.1, p. 10**: the query `O_x : |i, a, z⟩ ↦ |i, a + x_i, z⟩`, the
permutation matrix of that map on the labels `P × A × Z`. For `A = Fin 2` and for
`A = Fin k → Fin 2`, the sum `a + x_i` is the source's `a ⊕ x_i`. -/
def xorQuery [Add A] (x : P → A) : Matrix (P × A × Z) (P × A × Z) ℂ :=
  Matrix.of fun w' w => if w' = (w.1, w.2.1 + x w.1, w.2.2) then 1 else 0

/-- **`Amb02` §2, p. 2**, the first definition: the bit query `|i, b, z⟩ ↦ |i, b ⊕ x_i, z⟩`. -/
abbrev bitQuery (x : P → Fin 2) : Matrix (P × Fin 2 × Z) (P × Fin 2 × Z) ℂ :=
  xorQuery Z x

/-- **`Amb02` §2, p. 2**, the second definition: the phase query
`|i, b, z⟩ ↦ (-1)^{b·x_i}|i, b, z⟩`. -/
def phaseQuery (x : P → Fin 2) : Matrix (P × Fin 2 × Z) (P × Fin 2 × Z) ℂ :=
  Matrix.diagonal fun w => (-1 : ℂ) ^ ((w.2.1 : ℕ) * (x w.1 : ℕ))

end Queries

/-! ## The relation (`Amb02` Theorems 2 and 6) -/

section Relation

variable {P L α : Type*} [Fintype P] [DecidableEq L]

/-- **`Amb02` Theorem 6**: `l_{x,i}`, the number of `y ∈ Y` such that `(x, y) ∈ R` and `x_i ≠ y_i`. -/
def lx (Y : Finset (P → L)) (R : Finset ((P → L) × (P → L))) (x : P → L) (i : P) : ℕ :=
  #{y ∈ Y | (x, y) ∈ R ∧ x i ≠ y i}

/-- **`Amb02` Theorem 6**: `l_{y,i}`, the number of `x ∈ X` such that `(x, y) ∈ R` and `x_i ≠ y_i`. -/
def ly (X : Finset (P → L)) (R : Finset ((P → L) × (P → L))) (y : P → L) (i : P) : ℕ :=
  #{x ∈ X | (x, y) ∈ R ∧ x i ≠ y i}

/-- **`Amb02` Theorem 6**: `l_max`, "the maximum of `l_{x,i} l_{y,i}` over all `(x, y) ∈ R` and
`i ∈ {1, …, N}` such that `x_i ≠ y_i`" (`0` when there is no such pair). -/
def lmax [DecidableEq P] (X Y : Finset (P → L)) (R : Finset ((P → L) × (P → L))) : ℕ :=
  ({p ∈ R ×ˢ (Finset.univ : Finset P) | p.1.1 p.2 ≠ p.1.2 p.2}).sup
    fun p => lx Y R p.1.1 p.2 * ly X R p.1.2 p.2

/-- **`Amb02` Theorems 2 and 6, the common hypotheses**: `X`, `Y` are non-empty sets of inputs,
`f x ≠ f y` for `x ∈ X`, `y ∈ Y`, and `R ⊆ X × Y` is such that every `x ∈ X` has at least `m`
different `y ∈ Y` with `(x, y) ∈ R` (item 1), and every `y ∈ Y` at least `m'` different `x ∈ X`
with `(x, y) ∈ R` (item 2). -/
def IsAdversaryRelation (f : (P → L) → α) (X Y : Finset (P → L))
    (R : Finset ((P → L) × (P → L))) (m m' : ℕ) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧ (∀ x ∈ X, ∀ y ∈ Y, f x ≠ f y) ∧ R ⊆ X ×ˢ Y ∧
    (∀ x ∈ X, m ≤ #{y ∈ Y | (x, y) ∈ R}) ∧ (∀ y ∈ Y, m' ≤ #{x ∈ X | (x, y) ∈ R})

/-- **`Amb02` Theorem 2, items 3 and 4**: for every `x ∈ X` and position `i`, at most `l` different
`y ∈ Y` have `(x, y) ∈ R` and `x_i ≠ y_i`, and for every `y ∈ Y` and `i`, at most `l'` different
`x ∈ X` do. -/
def LocalBounds (X Y : Finset (P → L)) (R : Finset ((P → L) × (P → L))) (l l' : ℕ) : Prop :=
  (∀ x ∈ X, ∀ i, lx Y R x i ≤ l) ∧ (∀ y ∈ Y, ∀ i, ly X R y i ≤ l')

end Relation

/-! ## The progress measure (`Amb02` §5.1) -/

section Progress

variable {W I : Type*} [Fintype W] [DecidableEq W] [DecidableEq I]

/-- **`Amb02` §5.1, p. 6**: the amplitude `α_x` of `|x⟩` in the superposition
`(2|X|)^{-1/2} ∑_{x∈X}|x⟩ + (2|Y|)^{-1/2} ∑_{y∈Y}|y⟩` over the inputs `S = X ∪ Y`. -/
def amp (X Y : Finset I) (x : I) : ℝ :=
  if x ∈ X then (√(2 * #X))⁻¹ else if x ∈ Y then (√(2 * #Y))⁻¹ else 0

/-- The entry `(ρ_t)_{xy}` of the density matrix of the input register after `t` queries, for the
amplitudes `a`, in the form of the proof of **`Amb02` Lemma 1**:
`(ρ_t)_{xy} = α_x α_y ∑_{z,v} a*_{z,v} b_{z,v} = α_x α_y ⟨ψ^t_x|ψ^t_y⟩`. -/
def rho (A : Algorithm W) (Q : I → Matrix W W ℂ) (a : I → ℝ) (t : ℕ) (x y : I) : ℂ :=
  (a x : ℂ) * (a y : ℂ) * ⟪A.stateAfter (Q x) t, A.stateAfter (Q y) t⟫_ℂ

/-- **`Amb02` §5.1, p. 6**: the progress measure `S_t`, "the sum of `|(ρ_t)_{xy}|` over all `x, y`
such that `(x, y) ∈ R`". -/
def progress (A : Algorithm W) (Q : I → Matrix W W ℂ) (X Y : Finset I) (R : Finset (I × I))
    (t : ℕ) : ℝ :=
  ∑ p ∈ R, ‖rho A Q (amp X Y) t p.1 p.2‖

end Progress

/-- The constant of the `Ω`, read from the source's proof with its factor corrected (`ITEM.md`,
reading R5 and issue ADVPOS-1): `(1 - 2√(ε(1 - ε))) / 2`. It depends on `ε` only. -/
def advConstant (ε : ℝ) : ℝ :=
  (1 - 2 * √(ε * (1 - ε))) / 2

end

end QCertBench.ADVPOS
