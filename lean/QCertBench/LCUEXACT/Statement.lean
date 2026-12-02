import QCertBench.LCUEXACT.Model

/-!
# LCUEXACT: the LCU lemma (statement)

Item `LCUEXACT` (`items/LCUEXACT/ITEM.md`), library block `lcuexact`. The definitions are in
`QCertBench.LCUEXACT.Model`, whose header records the model and quotes the sources. This file
states; it proves nothing. `QCertBench.LCUEXACT.Main` states `statement : Statement`, which
step 3 proves.

## What is stated

The block: "For `L = ∑_{i=1}^m a_iU_i` with `a_i ≥ 0`, let PREPARE be a unitary with
`A|0⟩ = ∑_i √(a_i/‖a‖₁)|i⟩` and SELECT be `V = ∑_i |i⟩⟨i| ⊗ U_i`. Then
`(⟨0| ⊗ I)(A† ⊗ I)V(A ⊗ I)(|0⟩ ⊗ I) = L/‖a‖₁`, so `A†VA` is an `(‖a‖₁, ⌈log₂ m⌉, 0)`-block-encoding
of `L`; postselecting the index register on `|0⟩` applies `L/‖a‖₁`."

* `LCULemma`, for an index register of any `b` qubits with `m ≤ 2^b`:
  1. the identity (LC16 Eq. (10); AGGW17 Lemma 38);
  2. its form on states (AGGW17 Lemma 38, "i.e.");
  3. PREPARE and SELECT encode `L/‖a‖₁` in LC16's standard form (LC16 Lemma 5);
  4. `(A† ⊗ I)V(A ⊗ I)` is an `(‖a‖₁, b, 0)`-block-encoding of `L` (the block);
  5. postselection (the block's last clause, in item `CIRCUIT`'s measurement model).
* `LogAncilla`: the block's `(‖a‖₁, ⌈log₂ m⌉, 0)`-block-encoding, with `⌈log₂ m⌉` written
  `Nat.clog 2 m` (for `m = 1`, no index qubit).

Not stated (`ITEM.md`, issue LCU-3): LC16's gate counts for `Ĝ` (`O(d)`) and `Û` (`O(dC)`),
asserted without proof before the lemma.
-/

namespace QCertBench.LCUEXACT

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped Matrix.Norms.L2Operator

/-- **LC16 Lemma 5 with Eq. (10); AGGW17 Lemma 38; the block `lcuexact`**, on an index register
of `b` qubits with `m ≤ 2^b`. For weights `a_i ≥ 0`, not all `0`, unitaries `U_i` on `s` qubits,
and a unitary `A` with `A|0⟩ = ∑_i √(a_i/‖a‖₁)|i⟩`:
1. `(⟨0| ⊗ I)(A† ⊗ I)V(A ⊗ I)(|0⟩ ⊗ I) = L/‖a‖₁`;
2. for every `ψ`, `(A† ⊗ I)V(A ⊗ I)|0⟩|ψ⟩ = |0⟩(L/‖a‖₁)|ψ⟩ + |Φ⊥⟩` with
   `(|0⟩⟨0| ⊗ I)|Φ⊥⟩ = 0`;
3. `A` and `V` encode `L/‖a‖₁` in LC16's standard form;
4. `(A† ⊗ I)V(A ⊗ I)` is an `(‖a‖₁, b, 0)`-block-encoding of `L`;
5. postselection: on `|0⟩|ψ⟩` with `‖ψ‖ = 1`, the output `φ` is a unit vector, measuring the index
   register gives `0` with probability `‖Lψ‖²/‖a‖₁²`, and that outcome leaves `|0⟩ ⊗ Lψ/‖Lψ‖`. -/
def LCULemma : Prop :=
  ∀ (m b s : ℕ) (a : Fin m → ℝ) (U : Fin m → Op s) (A : Op b),
    m ≤ 2 ^ b → (∀ i, 0 ≤ a i) → a ≠ 0 → (∀ i, U i ∈ unitaryGroup (Qubits s) ℂ) →
    A ∈ unitaryGroup (Qubits b) ℂ → act A (ket 0) = prepState b a →
    block (lcuOp A (select b U)) = ((normOne a : ℂ))⁻¹ • lcu a U ∧
    (∀ ψ : State s, ∃ Φ : State (b + s),
      act (lcuOp A (select b U)) (tensor (ket 0) ψ) =
          tensor (ket 0) (act (((normOne a : ℂ))⁻¹ • lcu a U) ψ) + Φ ∧
        measProj (Fin.castAddEmb s) (0 : Qubits b) Φ = 0) ∧
    IsStandardForm (((normOne a : ℂ))⁻¹ • lcu a U) A (select b U) ∧
    IsBlockEncoding (normOne a) b 0 (lcu a U) (lcuOp A (select b U)) ∧
    (∀ ψ : State s, ‖ψ‖ = 1 →
      ‖act (lcuOp A (select b U)) (tensor (ket 0) ψ)‖ = 1 ∧
      prob (measProj (Fin.castAddEmb s)) (act (lcuOp A (select b U)) (tensor (ket 0) ψ))
          (0 : Qubits b) = ‖act (lcu a U) ψ‖ ^ 2 / normOne a ^ 2 ∧
      (prob (measProj (Fin.castAddEmb s)) (act (lcuOp A (select b U)) (tensor (ket 0) ψ))
          (0 : Qubits b) ≠ 0 →
        post (measProj (Fin.castAddEmb s)) (act (lcuOp A (select b U)) (tensor (ket 0) ψ))
            (0 : Qubits b) =
          tensor (ket 0) (((‖act (lcu a U) ψ‖ : ℂ))⁻¹ • act (lcu a U) ψ)))

/-- **The block `lcuexact`**: `A†VA` is an `(‖a‖₁, ⌈log₂ m⌉, 0)`-block-encoding of `L`, with the
index register on `⌈log₂ m⌉ = Nat.clog 2 m` qubits (`Nat.clog 2 m` is the least `b` with
`m ≤ 2^b`). -/
def LogAncilla : Prop :=
  ∀ (m s : ℕ) (a : Fin m → ℝ) (U : Fin m → Op s) (A : Op (Nat.clog 2 m)),
    (∀ i, 0 ≤ a i) → a ≠ 0 → (∀ i, U i ∈ unitaryGroup (Qubits s) ℂ) →
    A ∈ unitaryGroup (Qubits (Nat.clog 2 m)) ℂ → act A (ket 0) = prepState (Nat.clog 2 m) a →
    IsBlockEncoding (normOne a) (Nat.clog 2 m) 0 (lcu a U) (lcuOp A (select (Nat.clog 2 m) U))

/-- The statement of item `LCUEXACT`: the LCU lemma and its `⌈log₂ m⌉`-qubit form. -/
def Statement : Prop :=
  LCULemma ∧ LogAncilla

end QCertBench.LCUEXACT
