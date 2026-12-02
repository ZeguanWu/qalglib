import QCertBench.CIRCUIT.Model

/-!
# CIRCUIT: quantum circuit model, measurement and postselection (statement)

Item `CIRCUIT` (`items/CIRCUIT/ITEM.md`), library blocks `circuit` and `measure`, with block
`tensor`. The definitions are in `QCertBench.CIRCUIT.Model`, whose header records the model.
This file states; it proves nothing. `QCertBench.CIRCUIT.Main` states `statement : Statement`,
which step 3 proves.

## What is stated

Most of the two blocks is definitions. The claims below are the theorem-level content the
sources give for them, each with its locator. Formulas were checked against rendered PDF pages
of de Wolf (arXiv:1907.09415v6) and Lin Lin (arXiv:2201.08309v1) on 2026-10-28.

* `Register`, `Tensor` (block `tensor`): basis labels and integers, product states, and
  "an operator on a subsystem acts as `U ⊗ I`".
* `GatesUnitary`, `GateActions`, `Controlled` (block `circuit`): the elementary gates and the
  controlled version of any unitary.
* `Sequential`, `Parallel`, `Inverse` (block `circuit`): circuits compose by matrix products and
  tensor products, and the reversed sequence of adjoint gates inverts a circuit with the same
  gate count.
* `BornRule`, `RegisterMeasurement`, `Postselection`, `FlagMeasurement`, `RepeatUntilSuccess`
  (block `measure`).
-/

namespace QCertBench.CIRCUIT

open Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker ENNReal InnerProductSpace

noncomputable section

/-- **Block `tensor`** (de Wolf §1.3, §4.5; Lin Lin (1.30)–(1.31)): the labels of `n` qubits are
the integers `0, …, 2^n - 1`; the label of two registers side by side is `x · 2^n + y`; and
`|x⟩ ⊗ |y⟩` is the basis state of the joined label. -/
def Register : Prop :=
  ∀ m n : ℕ,
    Set.BijOn (toNat (n := n)) Set.univ (Set.Iio (2 ^ n)) ∧
    (∀ (x : Qubits m) (y : Qubits n), toNat (Fin.append x y) = toNat x * 2 ^ n + toNat y) ∧
    (∀ (x : Qubits m) (y : Qubits n), tensor (ket x) (ket y) = ket (Fin.append x y))

/-- **Block `tensor`**: an operator on the first register acts as `U ⊗ I`, one on the second as
`I ⊗ V`, and on product states `(U ⊗ V)(|u⟩ ⊗ |v⟩) = U|u⟩ ⊗ V|v⟩`. -/
def Tensor : Prop :=
  ∀ (k m : ℕ) (U : Op k) (V : Op m),
    embed (Fin.castAddEmb m) U =
        reindex (Fin.appendEquiv k m) (Fin.appendEquiv k m) (U ⊗ₖ (1 : Op m)) ∧
    embed (Fin.natAddEmb k) V =
        reindex (Fin.appendEquiv k m) (Fin.appendEquiv k m) ((1 : Op k) ⊗ₖ V) ∧
    ∀ (u : State k) (v : State m),
      act (embed (Fin.castAddEmb m) U * embed (Fin.natAddEmb k) V) (tensor u v) =
        tensor (act U u) (act V v)

/-- **Elementary gates are unitary** (Lin Lin (1.10): "a unitary matrix is often referred to as
a gate"; de Wolf §1.2.3, §2.1.2), and each symbol's adjoint symbol has the conjugate transpose as
its matrix. -/
def GatesUnitary : Prop :=
  ∀ (k : ℕ) (g : Gate k), g.mat ∈ unitaryGroup (Qubits k) ℂ ∧ g.adjoint.mat = g.matᴴ

/-- **Actions of the elementary gates on basis states**: `H|a⟩ = (|0⟩ + (-1)^a|1⟩)/√2`,
`X|a⟩ = |1 - a⟩` (de Wolf §1.4); `R_φ|0⟩ = |0⟩`, `R_φ|1⟩ = e^{iφ}|1⟩` (de Wolf §1.4) and
`R_s = diag(1, e^{2πi/2^s})` (de Wolf §4.5); `CNOT|a⟩|b⟩ = |a⟩|a ⊕ b⟩` (Lin Lin (1.35);
de Wolf §1.4) and `SWAP|a⟩|b⟩ = |b⟩|a⟩` (Lin Lin §1.3). In `Fin 2`, `a + b` is `a ⊕ b`. -/
def GateActions : Prop :=
  (∀ a : Fin 2, act Gate.H.mat (ket ![a]) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0] + ((-1 : ℂ) ^ (a : ℕ)) • ket ![1])) ∧
  (∀ a : Fin 2, act Gate.X.mat (ket ![a]) = ket ![1 - a]) ∧
  (∀ φ : ℝ, act (Gate.phase φ).mat (ket ![0]) = ket ![0] ∧
      act (Gate.phase φ).mat (ket ![1]) =
        Complex.exp ((φ : ℂ) * Complex.I) • ket ![1]) ∧
  (∀ s : ℕ, (Gate.R s).mat =
      op1 !![1, 0; 0, Complex.exp (2 * Real.pi * Complex.I / 2 ^ s)]) ∧
  (∀ a b : Fin 2, act Gate.CNOT.mat (ket ![a, b]) = ket ![a, a + b]) ∧
  (∀ a b : Fin 2, act Gate.SWAP.mat (ket ![a, b]) = ket ![b, a])

/-- **Block `circuit`: any `U` has a controlled version** (de Wolf §1.4; Lin Lin §1.3). For a
unitary `U`, `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U` is unitary and maps `|a⟩|v⟩` to `|a⟩ U^a|v⟩`
(Lin Lin: "`U^a = I` if `a = 0`"). -/
def Controlled : Prop :=
  ∀ (k : ℕ) (U : Op k), U ∈ unitaryGroup (Qubits k) ℂ →
    controlled U ∈ unitaryGroup (Qubits (1 + k)) ℂ ∧
    ∀ (a : Fin 2) (v : State k),
      act (controlled U) (tensor (ket ![a]) v) =
        tensor (ket ![a]) (act (U ^ (a : ℕ)) v)

/-- **Block `circuit`: computations are products of elementary unitaries** (de Wolf §2.1.2:
gates applied sequentially compose by "ordinary matrix products"). Running `C₁` and then `C₂`
has the operator `U_{C₂} U_{C₁}`, and a circuit whose gates are unitary is unitary. Stated for
any alphabet and interpretation, so it also covers circuits with oracle symbols. -/
def Sequential : Prop :=
  ∀ (G : ℕ → Type) (I : ∀ k, G k → Op k) (n : ℕ),
    (∀ C₁ C₂ : Circuit G n, Circuit.eval I (C₁ ++ C₂) = Circuit.eval I C₂ * Circuit.eval I C₁) ∧
    ((∀ (k : ℕ) (g : G k), I k g ∈ unitaryGroup (Qubits k) ℂ) →
      ∀ C : Circuit G n, Circuit.eval I C ∈ unitaryGroup (Qubits n) ℂ)

/-- **Parallel composition** (de Wolf §2.1.2: gates "applied in parallel to different parts of
the register" compose by tensor products): `C₁` on the first `m` wires and `C₂` on the last `n`
give `U_{C₁} ⊗ U_{C₂}`, with gate count `|C₁| + |C₂|`. -/
def Parallel : Prop :=
  ∀ (G : ℕ → Type) (I : ∀ k, G k → Op k) (m n : ℕ) (C₁ : Circuit G m) (C₂ : Circuit G n),
    Circuit.eval I (C₁.mapWires (Fin.castAddEmb n) ++ C₂.mapWires (Fin.natAddEmb m)) =
        reindex (Fin.appendEquiv m n) (Fin.appendEquiv m n)
          (Circuit.eval I C₁ ⊗ₖ Circuit.eval I C₂) ∧
    Circuit.size (C₁.mapWires (Fin.castAddEmb n) ++ C₂.mapWires (Fin.natAddEmb m)) =
        Circuit.size C₁ + Circuit.size C₂

/-- **Block `circuit`: the inverse of a circuit is the reversed sequence of adjoint gates**
(de Wolf §2.1.2: "just reverse the order of the gates, and take the inverse of each gate", "with
the same complexity"; §4.5). If each symbol's adjoint symbol is interpreted by the conjugate
transpose, the reversed circuit of adjoints has operator `U_C†`, which inverts `U_C` when the
gates are unitary; it has the same gate count, and the same count of every kind of gate that is
closed under adjoints. -/
def Inverse : Prop :=
  ∀ (G : ℕ → Type) (I : ∀ k, G k → Op k) (adj : ∀ k, G k → G k) (n : ℕ) (C : Circuit G n),
    (∀ (k : ℕ) (g : G k), I k (adj k g) = (I k g)ᴴ) →
    Circuit.eval I (C.inverse adj) = (Circuit.eval I C)ᴴ ∧
    ((∀ (k : ℕ) (g : G k), I k g ∈ unitaryGroup (Qubits k) ℂ) →
      Circuit.eval I (C.inverse adj) * Circuit.eval I C = 1 ∧
      Circuit.eval I C * Circuit.eval I (C.inverse adj) = 1) ∧
    Circuit.size (C.inverse adj) = Circuit.size C ∧
    ∀ p : ∀ k, G k → Bool, (∀ (k : ℕ) (g : G k), p k (adj k g) = p k g) →
      Circuit.count p (C.inverse adj) = Circuit.count p C

/-- **Born rule for a projective measurement** (de Wolf §1.2.2; Lin Lin (1.20)–(1.23)): on a
unit vector, outcome `m` has probability `‖P_m φ‖² = ⟨φ|P_m|φ⟩`, the probabilities sum to `1`,
and an outcome of nonzero probability leaves the unit vector `P_m φ/‖P_m φ‖` in the range of
`P_m`. -/
def BornRule.{u} : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M : Type) [Fintype M] (P : M → E →L[ℂ] E) (φ : E), IsProjMeas P → ‖φ‖ = 1 →
    (∀ m, prob P φ m = RCLike.re ⟪φ, P m φ⟫_ℂ) ∧
    ∑ m, prob P φ m = 1 ∧
    ∀ m, prob P φ m ≠ 0 → ‖post P φ m‖ = 1 ∧ P m (post P φ m) = post P φ m

/-- **Measuring some qubits in the computational basis** (de Wolf §1.2.2, §1.3): the projections
`|a⟩⟨a| ⊗ I` on the wires `w` form a projective measurement, and outcome `a` has probability
`∑ |φ_x|²` over the basis labels `x` that read `a` on the wires `w`. -/
def RegisterMeasurement : Prop :=
  ∀ (m n : ℕ) (w : Fin m ↪ Fin n),
    IsProjMeas (measProj w) ∧
    ∀ (φ : State n) (a : Qubits m),
      prob (measProj w) φ a = ∑ x ∈ Finset.univ.filter (fun x : Qubits n => x ∘ w = a), ‖φ x‖ ^ 2

/-- **Postselection on a flag register** (Lin Lin Example 2.5, Eqs. (2.30)–(2.32)): if
`φ = √p |a⟩|ψ⟩ + √(1-p) |⊥⟩` with `(|a⟩⟨a| ⊗ I)|⊥⟩ = 0`, then `φ` is a unit vector, measuring the
flag (the first `m` wires) gives `a` with probability `p`, and that outcome leaves `|a⟩|ψ⟩`. -/
def Postselection : Prop :=
  ∀ (m k : ℕ) (a : Qubits m) (p : ℝ) (ψ : State k) (χ : State (m + k)),
    0 ≤ p → p ≤ 1 → ‖ψ‖ = 1 → ‖χ‖ = 1 → measProj (Fin.castAddEmb k) a χ = 0 →
    ‖(Real.sqrt p : ℂ) • tensor (ket a) ψ + (Real.sqrt (1 - p) : ℂ) • χ‖ = 1 ∧
    prob (measProj (Fin.castAddEmb k)) ((Real.sqrt p : ℂ) • tensor (ket a) ψ +
      (Real.sqrt (1 - p) : ℂ) • χ) a = p ∧
    (p ≠ 0 → post (measProj (Fin.castAddEmb k)) ((Real.sqrt p : ℂ) • tensor (ket a) ψ +
      (Real.sqrt (1 - p) : ℂ) • χ) a = tensor (ket a) ψ)

/-- **Repeating until success** (block `measure`; Lin Lin Example 2.5: "the expected number of
measurements needed to obtain `|ψ_good⟩` is `1/p₀`"). For independent runs that each succeed with
probability `q`, the number `N` of runs up to and including the first success is geometric,
`P(N = k + 1) = (1-q)^k q`, and `E[N] = 1/q` in `[0, ∞]`. For `q = 0` no run ever succeeds and
`E[N] = ∞`. -/
def RepeatUntilSuccess.{u} : Prop :=
  ∀ (q : ℝ), 0 ≤ q → q ≤ 1 →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : ℕ → Set Ω),
    (∀ i, MeasurableSet (S i)) → iIndepSet S P → (∀ i, P (S i) = ENNReal.ofReal q) →
    (∀ k : ℕ, P {ω | runsUntil S ω = ((k + 1 : ℕ) : ℕ∞)} = ENNReal.ofReal ((1 - q) ^ k * q)) ∧
    ∫⁻ ω, (runsUntil S ω : ℝ≥0∞) ∂P = (ENNReal.ofReal q)⁻¹

/-- **Block `measure`, as the library states it.** Measuring the flag (wire `0`) of
`√p |1⟩|ψ₁⟩ + √(1-p) |0⟩|ψ₀⟩` gives `1` with probability `p` (and `0` with probability `1 - p`)
and leaves `|1⟩|ψ₁⟩`. Repeating until success, with independent runs whose success events have
the probability of outcome `1`, takes `1/p` runs in expectation. -/
def FlagMeasurement.{u} : Prop :=
  ∀ (k : ℕ) (p : ℝ) (ψ₀ ψ₁ : State k), 0 ≤ p → p ≤ 1 → ‖ψ₀‖ = 1 → ‖ψ₁‖ = 1 →
    let φ : State (1 + k) :=
      (Real.sqrt p : ℂ) • tensor (ket ![1]) ψ₁ + (Real.sqrt (1 - p) : ℂ) • tensor (ket ![0]) ψ₀
    prob (measProj (Fin.castAddEmb k)) φ ![1] = p ∧
    prob (measProj (Fin.castAddEmb k)) φ ![0] = 1 - p ∧
    (p ≠ 0 → post (measProj (Fin.castAddEmb k)) φ ![1] = tensor (ket ![1]) ψ₁) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : ℕ → Set Ω),
      (∀ i, MeasurableSet (S i)) → iIndepSet S P →
      (∀ i, P (S i) = ENNReal.ofReal (prob (measProj (Fin.castAddEmb k)) φ ![1])) →
      ∫⁻ ω, (runsUntil S ω : ℝ≥0∞) ∂P = (ENNReal.ofReal p)⁻¹

/-- The statement of item `CIRCUIT`. -/
def Statement.{u, v} : Prop :=
  Register ∧ Tensor ∧ GatesUnitary ∧ GateActions ∧ Controlled ∧
  Sequential ∧ Parallel ∧ Inverse ∧
  BornRule.{u} ∧ RegisterMeasurement ∧ Postselection ∧ FlagMeasurement.{v} ∧
  RepeatUntilSuccess.{v}

end

end QCertBench.CIRCUIT
