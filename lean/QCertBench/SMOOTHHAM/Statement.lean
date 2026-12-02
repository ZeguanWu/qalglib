import QCertBench.SMOOTHHAM.Model

/-!
# SMOOTHHAM: smooth functions of a Hamiltonian (statement)

Item `SMOOTHHAM` (`items/SMOOTHHAM/ITEM.md`), the first part of library block `aggwsdp`. The definitions are in
`QCertBench.SMOOTHHAM.Model`. This file states; it proves nothing. `QCertBench.SMOOTHHAM.Main` proves
`statement : Statement`.

## The claim (reading choices R1–R9 in `ITEM.md`)

AGGW17 (arXiv:1705.01843v4) **Theorem 40**, p. 52, first paragraph, as printed: "Let `x₀ ∈ ℝ` and `r > 0` be such
that `f(x₀ + x) = ∑_{ℓ=0}^∞ a_ℓ x^ℓ` for all `x ∈ [−r, r]`. Suppose `B > 0` and `δ ∈ (0, r]` are such that
`∑_{ℓ=0}^∞ (r + δ)^ℓ |a_ℓ| ≤ B`. If `‖H − x₀I‖ ≤ r` and `ε ∈ (0, 1/2]`, then we can implement a unitary `Ũ` such that
`‖(⟨0| ⊗ I)Ũ(|0⟩ ⊗ I) − f(H)/B‖ ≤ ε`, using `O(r/δ log(r/(δε)) log(1/ε))` gates and a single use of a circuit for
controlled `(O(r log(1/ε)/δ), O(1/r), ε/2)`-simulation of `H`." In the form of CGJ Theorem 53 (R2):

* the controlled simulation is any `(1, a, ε/2)`-block-encoding `V` of Definition 35's `W` (`a = 0` is AGGW17's
  `‖W̃ − W‖ ≤ ε/2`);
* `Ũ` is a `(B, b, Bε)`-block-encoding of `f(H)`, which is AGGW17's `‖(⟨0| ⊗ I)Ũ(|0⟩ ⊗ I) − f(H)/B‖ ≤ ε`, with CGJ's
  ancilla count `b = a + O(log(r log(1/ε)/δ))`.

* **One use of `V`** (R3): `Ũ = Y₂ (V on the wires w) Y₁` for fixed unitaries `Y₁, Y₂` and a fixed placement `w`,
  all chosen before `H` and `V`.
* **`O(·)`** (R5): one constant `C`, chosen first: `M = 2^J ≤ C (r/δ) log(1/ε)`, `|γ| ≤ C/r`,
  `b ≤ a + C (log((r/δ) log(1/ε)) + 1)`. With `ε ≤ 1/2` and `δ ≤ r`, `(r/δ) log(1/ε) ≥ log 2 > 0`.
* **`f`** (R4): `f : ℝ → ℝ` with real coefficients (`g : [−1 + δ′, 1 − δ′] → ℝ` in the proof); `f(H)` is Mathlib's
  continuous functional calculus `cfc f H`.

**Not claimed** (R6–R8): the gate count (Lemma 39's state preparation "by the techniques of [GR02]" is a sketch);
the second paragraph (`d`-sparse access through Lemma 36); the cost of computing `c`.
-/

namespace QCertBench.SMOOTHHAM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped Matrix.Norms.L2Operator

/-- **AGGW17 Theorem 40** (smooth functions of a Hamiltonian), first paragraph, in the form of CGJ Theorem 53,
without its gate count. -/
def Theorem40 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (a s : ℕ) (f : ℝ → ℝ) (coef : ℕ → ℝ) (x₀ r δ B ε : ℝ),
      0 < r → 0 < δ → δ ≤ r → 0 < B → 0 < ε → ε ≤ 1 / 2 →
      (∀ x ∈ Set.Icc (-r) r, HasSum (fun ℓ => coef ℓ * x ^ ℓ) (f (x₀ + x))) →
      Summable (fun ℓ => (r + δ) ^ ℓ * |coef ℓ|) → ∑' ℓ, (r + δ) ^ ℓ * |coef ℓ| ≤ B →
      ∃ (J : ℕ) (γ : ℝ) (b : ℕ) (w : Fin (a + ((J + 1) + s)) ↪ Fin (b + s)) (Y₁ Y₂ : Op (b + s)),
        Y₁ ∈ unitaryGroup (Qubits (b + s)) ℂ ∧ Y₂ ∈ unitaryGroup (Qubits (b + s)) ℂ ∧
        (2 : ℝ) ^ J ≤ C * (r / δ) * Real.log (1 / ε) ∧ |γ| ≤ C / r ∧
        (b : ℝ) ≤ a + C * (Real.log (r / δ * Real.log (1 / ε)) + 1) ∧
        ∀ (H : Op s) (V : Op (a + ((J + 1) + s))), H.IsHermitian →
          ‖H - (x₀ : ℂ) • (1 : Op s)‖ ≤ r →
          IsBlockEncoding 1 a (ε / 2) (ctrlSim J γ H) V →
          IsBlockEncoding B b (B * ε) (cfc f H) (Y₂ * embed w V * Y₁)

/-- **The statement of item `SMOOTHHAM`.** -/
def Statement : Prop :=
  Theorem40

end QCertBench.SMOOTHHAM
