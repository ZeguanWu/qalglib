import QCertBench.DENSITY.Model

/-!
# LOCC: majorization and deterministic LOCC between bipartite pure states (definitions)

Item `LOCC` (`items/LOCC/ITEM.md`), library block `locc` (family MBRES). This file only defines; it states and proves
nothing. `QCertBench.LOCC.Statement` states the item's claims.

## Source

M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniversary edition (library source
`NC`), §12.5.1, book pp. 573–577 (PDF pp. 601–605), checked on rendered pages (2026-11-13):
* the majorization `x ≺ y` of `d`-dimensional real vectors (p. 573), through `x↓`, "`x` re-ordered so the
  components are in decreasing order";
* `H ≺ K` for Hermitian `H`, `K`: `λ(H) ≺ λ(K)`, with `λ(H)` "the vector of eigenvalues" of `H` (p. 575);
* `ρ_ψ ≡ tr_B(|ψ⟩⟨ψ|)`, "the corresponding reduced density matrices of Alice's system", and `λ_ψ` "the vectors whose
  entries are the eigenvalues of `ρ_ψ`" (p. 573);
* LOCC, "local operations and classical communication" (p. 573), described informally; protocols in which Alice and
  Bob measure in turns and send their results (pp. 575–576); measurements by measurement operators `M_j` with the
  completeness relation `Σ_j M_j†M_j = I` (§2.2.3 and (12.165)).

## Model (reading choices R2–R6 in `ITEM.md`)

* **Majorization** follows NC's definition literally: `x↓` is built from Mathlib's `Tuple.sort` (which sorts
  increasingly), and `x ≺ y` compares the sums of the first `k` components of `x↓` and `y↓` for `k = 1, …, d`, with
  equality at `k = d`.
* `λ(H)` is Mathlib's `eigenvalues₀`, the eigenvalues in decreasing order; the order does not matter, since `≺`
  re-sorts.
* **Bipartite pure states** live on `ℂ^{ιA} ⊗ ℂ^{ιB}` for any finite `ιA` (Alice) and `ιB` (Bob), given by their
  coefficients `ψ(a, b)` in the product basis; a state has `Σ |ψ(a, b)|² = 1`. `ρ_ψ` has the entries
  `Σ_b ψ(a, b) conj ψ(a', b)` of the partial trace (DENSITY's `trB`, TQI (2.34)).
* **Deterministic LOCC** (issue MBR-1): a protocol is a finite tree. At each node one party performs a measurement
  on its own system (operators with `Σ_j M_j†M_j = I`, acting as `M_j ⊗ I` or `I ⊗ M_j`), and there is one subtree for
  each outcome: both parties know every earlier outcome, so later steps may depend on all of them. A local unitary is
  a one-outcome measurement. The protocol transforms `|ψ⟩` into `|φ⟩` when the (unnormalized) state at the end of
  every branch is a scalar multiple of `|φ⟩`: every branch of positive probability ends in `|φ⟩` up to a global
  phase.
* **Proposition 12.14's protocols** (`oneWay`): Alice performs one measurement `{M_j}`, sends `j`, and Bob applies a
  unitary `U_j`.
-/

namespace QCertBench.LOCC

open Matrix
open scoped Kronecker ComplexOrder

universe u v

noncomputable section

/-! ## Majorization (NC p. 573) -/

/-- `x↓` (NC p. 573): `x` re-ordered so that its components are in decreasing order (`x↓_1` is the largest).
Mathlib's `Tuple.sort x` orders `x` increasingly, so `x↓_j = x (sort x (rev j))`. -/
def sortDesc {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ := fun j => x (Tuple.sort x j.rev)

/-- `Σ_{j=1}^k x↓_j`: the sum of the first `k` components of `x↓`. -/
def topSum {d : ℕ} (x : Fin d → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < k), sortDesc x j

/-- **Majorization** (NC p. 573): `x ≺ y` if `Σ_{j=1}^k x↓_j ≤ Σ_{j=1}^k y↓_j` for `k = 1, …, d`, with equality
instead of inequality when `k = d`. -/
def Majorized {d : ℕ} (x y : Fin d → ℝ) : Prop :=
  (∀ k : ℕ, 1 ≤ k → k ≤ d → topSum x k ≤ topSum y k) ∧ topSum x d = topSum y d

/-- **`H ≺ K` for Hermitian operators** (NC p. 575): `λ(H) ≺ λ(K)`, with `λ(H)` the vector of eigenvalues of `H`
(Mathlib's `eigenvalues₀`, in decreasing order). -/
def HMajorized {ι : Type*} [Fintype ι] [DecidableEq ι] (H K : Matrix ι ι ℂ) : Prop :=
  ∃ (hH : H.IsHermitian) (hK : K.IsHermitian), Majorized hH.eigenvalues₀ hK.eigenvalues₀

/-! ## Bipartite pure states (NC §12.5.1) -/

section States

variable {ιA : Type u} {ιB : Type v} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

/-- A state of `ℂ^{ιA} ⊗ ℂ^{ιB}`: a unit vector, given by its coefficients `ψ(a, b)` in the product basis. -/
def IsState (ψ : ιA × ιB → ℂ) : Prop := ∑ x, ‖ψ x‖ ^ 2 = 1

/-- **`ρ_ψ ≡ tr_B(|ψ⟩⟨ψ|)`** (NC p. 573), Alice's reduced density matrix:
`(ρ_ψ)_{a a'} = Σ_b ψ(a, b) conj ψ(a', b)` (the entries of the partial trace, TQI (2.34), DENSITY's `trB`). -/
def reducedA (ψ : ιA × ιB → ℂ) : Matrix ιA ιA ℂ :=
  Matrix.of fun a a' => ∑ b, ψ (a, b) * star (ψ (a', b))

/-- Alice applies the operator `K` to her system: `(K ⊗ I)|ψ⟩`. -/
def onA (K : Matrix ιA ιA ℂ) (ψ : ιA × ιB → ℂ) : ιA × ιB → ℂ :=
  (K ⊗ₖ (1 : Matrix ιB ιB ℂ)) *ᵥ ψ

/-- Bob applies the operator `L` to his system: `(I ⊗ L)|ψ⟩`. -/
def onB (L : Matrix ιB ιB ℂ) (ψ : ιA × ιB → ℂ) : ιA × ιB → ℂ :=
  ((1 : Matrix ιA ιA ℂ) ⊗ₖ L) *ᵥ ψ

end States

/-- **Measurement operators** `{M_j}` on `ℂ^ι` (NC §2.2.3): the completeness relation `Σ_j M_j†M_j = I`. -/
def IsMeasurement {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (M : Fin k → Matrix ι ι ℂ) : Prop :=
  ∑ j, (M j)ᴴ * M j = 1

/-! ## Deterministic LOCC protocols (reading choice R5, issue MBR-1) -/

/-- **A deterministic LOCC protocol** between Alice (system `ℂ^{ιA}`) and Bob (system `ℂ^{ιB}`): a finite tree.
`alice k M next`: Alice measures with the operators `M j` (`j < k`) and the protocol continues with `next j`;
`bob k M next` likewise for Bob; `done` ends the protocol. Both parties know every earlier outcome. -/
inductive Protocol (ιA : Type u) (ιB : Type v) : Type (max u v)
  | done : Protocol ιA ιB
  | alice (k : ℕ) (M : Fin k → Matrix ιA ιA ℂ) (next : Fin k → Protocol ιA ιB) : Protocol ιA ιB
  | bob (k : ℕ) (M : Fin k → Matrix ιB ιB ℂ) (next : Fin k → Protocol ιA ιB) : Protocol ιA ιB

section Protocols

variable {ιA : Type u} {ιB : Type v} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

/-- Every measurement of the protocol satisfies the completeness relation. -/
def Protocol.Valid : Protocol ιA ιB → Prop
  | .done => True
  | .alice _ M next => IsMeasurement M ∧ ∀ j, (next j).Valid
  | .bob _ M next => IsMeasurement M ∧ ∀ j, (next j).Valid

/-- Started at the (unnormalized) vector `ψ`, every branch of the protocol ends at a scalar multiple of `φ`: the
branch of outcomes `j₁, j₂, …` applies `M_{j₁} ⊗ I` (or `I ⊗ M_{j₁}`), then the next operator, and so on. -/
def Protocol.Ends : Protocol ιA ιB → (ιA × ιB → ℂ) → (ιA × ιB → ℂ) → Prop
  | .done, ψ, φ => ∃ c : ℂ, ψ = c • φ
  | .alice _ M next, ψ, φ => ∀ j, (next j).Ends (onA (M j) ψ) φ
  | .bob _ M next, ψ, φ => ∀ j, (next j).Ends (onB (M j) ψ) φ

/-- **`|ψ⟩` can be transformed to `|φ⟩` by LOCC** (deterministically): some protocol ends in `|φ⟩` (up to a global
phase) on every branch of positive probability. -/
def LOCCTransforms (ψ φ : ιA × ιB → ℂ) : Prop :=
  ∃ P : Protocol ιA ιB, P.Valid ∧ P.Ends ψ φ

/-- **Proposition 12.14's protocol**: Alice performs the measurement `{M_j}`, sends the result `j` to Bob, who performs
the unitary `U_j` on his system. -/
def oneWay {k : ℕ} (M : Fin k → Matrix ιA ιA ℂ) (U : Fin k → Matrix ιB ιB ℂ) : Protocol ιA ιB :=
  .alice k M fun j => .bob 1 (fun _ => U j) fun _ => .done

/-- `|ψ⟩` can be transformed to `|φ⟩` by a protocol of Proposition 12.14's form, with `{M_j}` a measurement and each
`U_j` unitary. -/
def OneWayTransforms (ψ φ : ιA × ιB → ℂ) : Prop :=
  ∃ (k : ℕ) (M : Fin k → Matrix ιA ιA ℂ) (U : Fin k → Matrix ιB ιB ℂ),
    IsMeasurement M ∧ (∀ j, U j ∈ unitaryGroup ιB ℂ) ∧ (oneWay M U).Ends ψ φ

end Protocols

end

end QCertBench.LOCC
