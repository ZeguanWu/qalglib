import QAlgLib.CTMODEL.Statement
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# TANPROD: a product of multi-controlled single-qubit unitaries (statement)

Item `TANPROD` (`items/TANPROD/ITEM.md`), library block `tanprod` (wave 12), family `USYN`. This
file defines the operators and states the claims; it proves nothing. Every definition below is part
of the frozen statement. The Clifford+T model is item `CTMODEL`'s.

## Source (formulas checked on rendered pages on 2026-12-08)

X. Tan, *Unitary synthesis with fewer T gates*, arXiv:2509.25702v1 (registry key
`arxiv:2509.25702`, library label `Tan25`).

* **Lemma 2.2** (p. 4): "The monomials generating unitary of degree `n` given by
  `|x₁, …, x_n⟩ ⊗ ⨂_{a ∈ {0,1}ⁿ, wt(a) ≥ 2} |y_a⟩ ↦
  |x₁, …, x_n⟩ ⊗ ⨂_{a ∈ {0,1}ⁿ, wt(a) ≥ 2} |y_a ⊕ x₁^{a₁} x₂^{a₂} ⋯ x_n^{a_n}⟩`, where
  `x₁, …, x_n, y_a ∈ {0,1}`, can be written exactly as a product of `2ⁿ − n − 1` Toffoli gates."
* **Notation** (p. 7): `U_i = ∑_{x ∈ {0,1}^{n−1}} |x⟩⟨x| ⊗ [V_{i,x}]_{t(i)}`, "where the subscript
  `t(i)` in `[A]_{t(i)}` indicates that `A` actually acts on the qubit indexed by `t(i)` and the
  control qubits are indexed by `[n] ∖ {t(i)}`".
* **Lemma 4.1** (p. 7): "Let `n, m, k` be positive integers and `k < n`. For each `i ∈ [m]`, let
  `U_i = ∑_{x ∈ {0,1}^{n−1}} |x⟩⟨x| ⊗ [R_{i,x}]_{h_i}`, where `R_{i,x} ∈ SU(2)` and `h_i ∈ [k]`. Let
  `U = U₁U₂ ⋯ U_m`. Then for any `ε > 0`, there exists `Ũ ∈ U(2ⁿ)` such that `‖U − Ũ‖ ≤ ε` and `Ũ`
  admits an exact Clifford+T implementation using
  `O(2^{n/2} · √(m · log(m/ε)) + 2^k · m · log(m/ε))` T gates and ancillae." Proof on pp. 7–9.

## Model (each point is a reading choice listed in `items/TANPROD/ITEM.md`)

* **Qubits.** Tan's qubit `q ∈ [n]` is wire `q − 1`, so `h_i ∈ [k]` is `(h i : ℕ) < k`: the targets
  are among the first `k` qubits, as printed and as the proof uses it ("Since all the targeting
  qubits `h_i` can only be in the first `k` qubits", p. 8).
* **`mcOne t V`** is `∑_x |x⟩⟨x| ⊗ [V_x]_t`: `V_x` acts on wire `t`, `x` is read on the other wires.
  It has the same text as item `RECURSIVECSD`'s definition of the same name.
* **`U = U₁ ⋯ U_m`** is the matrix product in the printed order (`U_m` acts first), and `‖·‖` is the
  operator norm (Mathlib's `Matrix.Norms.L2Operator`), the global phase counted.
* **"`Ũ` admits an exact Clifford+T implementation using … T gates and ancillae"** (Tan25 Def. 1.2)
  is `CTMODEL.HasExactImpl Ũ ℓ M`: one program on `n + M` wires with `ℓ` `T` letters that maps
  `ψ ⊗ |0^M⟩` to `(Ũψ) ⊗ |0^M⟩` for every `ψ`. All `M` ancillas start in `|0⟩` and come back to
  `|0⟩` jointly with the output.
* **`O(…)`**: one constant `C`, chosen before `n`, `m`, `k`, `h`, `R` and `ε`, bounds both `ℓ` and
  `M` by `C · tanBound n m k ε`.
* **`log(m/ε)` is read as `log₂(2m/ε)` and `ε` ranges over `0 < ε < m`.** For `ε ≥ m` the printed
  `log(m/ε)` is at most `0` and gives no count. With one constant, the printed bound is false for
  `m = 1` and `ε` just below `1`: it then allows no T gate and no ancilla, so `Ũ` is a Clifford
  operator. The `2^{2^{n−1}}` unitaries `∑_x |x⟩⟨x| ⊗ (−1)^{f(x)} I` are at distance `2` from each
  other, so each Clifford operator is within `ε < 1` of at most one of them, and for `n = 9` there are
  fewer Clifford operators than functions `f` (`ITEM.md`, R4). The proof applies Lemma 2.4 with error
  `ε/m` and uses `L` Hadamard and `L` T gates with `L = ⌈c · log(m/ε)⌉ ≥ 1`. For `ε ≤ m/2`,
  `log₂(2m/ε) ≤ 2 log₂(m/ε)`, so there the bound is the printed one with constant `2C`
  (`Sanity.lean`).
* **Lemma 2.2 is stated at `y = 0`**, the case its proof proves and the only one the proof of
  Lemma 4.1 uses. As printed, for every `y`, it is false for every `n ≥ 3` (issue USYN-4): each
  `y_a` must be the target of a gate, so each is the target of exactly one and no `x_i` is; the gate on
  a `y_a` with `wt(a) = 3` then adds a product of two among `x_i`, `y_b`, `y_b ⊕ x^b`, which is
  `x_i x_j` or depends on some `y_b`, and never `x^a` (`ITEM.md`, R6).

## Claims

* `MonomialsAtZero`: Lemma 2.2 at `y = 0`, with the printed number of gates.
* `TanLemma41`: Lemma 4.1.

The main theorem is `statement : FLAGGED.SingleQubitCliffordTApprox → Statement`: Tan's Lemma 2.4
(single-qubit synthesis) is a flagged hypothesis by the owner's decision of 2026-12-07
(`items/FLAGGED_RESULTS.md`). `MonomialsAtZero` does not use it.
-/

namespace QAlgLib.TANPROD

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Lemma 2.2 at `y = 0` -/

/-- **`wt(a)`**, the number of `1`s in the bitstring `a` (Tan25 p. 4). -/
def wt {n : ℕ} (a : Qubits n) : ℕ :=
  (Finset.univ.filter fun i => a i = 1).card

/-- **The monomial `x₁^{a₁} x₂^{a₂} ⋯ x_n^{a_n}`**, a bit (the product is that of `Fin 2`, the AND of
the `x_i` with `a_i = 1`). -/
def monomial {n : ℕ} (a x : Qubits n) : Fin 2 :=
  ∏ i, x i ^ (a i : ℕ)

/-- **A Toffoli gate** with controls on the wires `w 0`, `w 1` and target `w 2` (three distinct
wires): `CIRCUIT`'s `ctrl (ctrl X)` on these wires. -/
def toffoli {N : ℕ} (w : Fin 3 ↪ Fin N) : Op N :=
  embed w (Gate.ctrl (Gate.ctrl Gate.X)).mat

/-- **Tan25 Lemma 2.2 at `y = 0`**: for every `n` and every ordering `e` of the bitstrings of weight
at least `2` on `2ⁿ − n − 1` wires, some product of `2ⁿ − n − 1` Toffoli gates on
`n + (2ⁿ − n − 1)` wires maps `|x⟩ ⊗ |0…0⟩` to `|x⟩ ⊗ ⨂_a |x₁^{a₁} ⋯ x_n^{a_n}⟩` for every
`x ∈ {0,1}ⁿ`. -/
def MonomialsAtZero : Prop :=
  ∀ (n : ℕ) (e : {a : Qubits n // 2 ≤ wt a} ≃ Fin (2 ^ n - n - 1)),
    ∃ w : Fin (2 ^ n - n - 1) → (Fin 3 ↪ Fin (n + (2 ^ n - n - 1))),
      ∀ x : Qubits n,
        act (List.ofFn fun i => toffoli (w i)).prod (ket (Fin.append x 0)) =
          ket (Fin.append x fun j => monomial (e.symm j).1 x)

/-! ## Lemma 4.1 -/

/-- **The multi-controlled single-qubit unitary `∑_x |x⟩⟨x| ⊗ [V_x]_t`** (Tan25 p. 7, Notation):
`V_x` acts on wire `t`, and `x` is read on the wires other than `t`. -/
def mcOne {n : ℕ} (t : Fin n) (V : ({j : Fin n // j ≠ t} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    Op n :=
  Matrix.of fun x y => if ∀ j, j ≠ t → x j = y j then V (fun j => x j.1) (x t) (y t) else 0

/-- **Tan25 Lemma 4.1's bound** `2^{n/2} √(m log(m/ε)) + 2^k m log(m/ε)`, with `log(m/ε)` read as
`log₂(2m/ε)`. -/
def tanBound (n m k : ℕ) (ε : ℝ) : ℝ :=
  (2 : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt (m * Real.logb 2 (2 * m / ε)) +
    2 ^ k * m * Real.logb 2 (2 * m / ε)

/-- **Tan25 Lemma 4.1**: there is an absolute constant `C` such that for all `n`, `m ≥ 1`,
`1 ≤ k < n`, all targets `h_i` among the first `k` qubits, all `R_{i,x} ∈ SU(2)` and every
`0 < ε < m`, there is a unitary `Ũ` on `n` qubits with `‖U₁U₂ ⋯ U_m − Ũ‖ ≤ ε`,
`U_i = ∑_x |x⟩⟨x| ⊗ [R_{i,x}]_{h_i}`, that has an exact Clifford+T implementation with at most
`C · tanBound n m k ε` T gates and at most `C · tanBound n m k ε` clean ancillas. -/
def TanLemma41 : Prop :=
  ∃ C : ℝ, ∀ (n m k : ℕ), 1 ≤ m → 1 ≤ k → k < n →
    ∀ h : Fin m → Fin n, (∀ i, (h i : ℕ) < k) →
      ∀ R : ∀ i, ({j : Fin n // j ≠ h i} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ i x, R i x ∈ specialUnitaryGroup (Fin 2) ℂ) →
          ∀ ε : ℝ, 0 < ε → ε < m →
            ∃ Ut ∈ unitaryGroup (Qubits n) ℂ,
              ‖(List.ofFn fun i => mcOne (h i) (R i)).prod - Ut‖ ≤ ε ∧
                ∃ ℓ M : ℕ, HasExactImpl Ut ℓ M ∧
                  (ℓ : ℝ) ≤ C * tanBound n m k ε ∧ (M : ℝ) ≤ C * tanBound n m k ε

/-- **The statement of item `TANPROD`** (block `tanprod`). -/
def Statement : Prop :=
  MonomialsAtZero ∧ TanLemma41

end

end QAlgLib.TANPROD
