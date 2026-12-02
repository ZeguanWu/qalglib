import QCertBench.BBSTATEPREP.Defs

/-!
# BBSTATEPREP: black-box state preparation without arithmetic (statement)

Item `BBSTATEPREP` (`items/BBSTATEPREP/ITEM.md`), library block `bbstateprep`, the second target of
family SP. The definitions are in `QCertBench.BBSTATEPREP.Defs`, whose header records the model.
The transduction, the comparator and its states are AMPTRANS's (accepted 2026-11-03), and the
iterate, `aaProgram`, `goodProb` and the query model AA's (accepted 2026-10-28). The measurement is
CIRCUIT's. This file states; it proves nothing. `QCertBench.BBSTATEPREP.Main` states
`statement : Statement`.

## Target

Y. R. Sanders, G. H. Low, A. Scherer, D. W. Berry, arXiv:1807.03206v2 (library source `SLSB18`): the
linear-coefficients problem, Eqs. (1)–(2), the three steps, the amplitude amplification and the
reset (pp. 1–3), the output "exactly proportional to `∑_ℓ α_ℓ^(n)|ℓ⟩`" and the `2^{−n}` error
(p. 4), and the cost (p. 3). Formulas were checked against rendered pages on 2026-11-10.

* `Oracle`: an operator with the action of Eq. (1) is unitary and its own inverse.
* `Prepare`: `𝒜` (the three steps) on `|0⟩` gives Eq. (7). Its part with `ref` and `flag` in `|0⟩`
  is `d^{−1/2} ∑_ℓ α̃_ℓ |ℓ⟩|α_ℓ^(n)⟩|0⟩|0⟩|0⟩`, so the initial success probability is
  `a = ‖α̃‖₂²/d`. Each outcome string of the measured comparator has the factor `2^{−n/2}`.
* `ReduceToAA`: for every number `m` of rounds and every outcome vector, a run is `amp` after AA's
  program `Q^m 𝒜` with `𝒜 = prepOp`, times `2^{−n(2m+1)/2}`.
* `Amplify`: after `m` rounds and the reset, the state is
  `sin((2m+1)θ) (α̃/‖α̃‖₂) ⊗ |0⟩ + cos((2m+1)θ) |bad⟩`, with `sin²θ = a`.
* `Success`: the probability of success is `sin²((2m+1)θ)`. At `m = ⌊π/4θ⌋` it is at least
  `max(1 − a, a)`, by AA's Theorem 2. On success the state of `out` is exactly `α̃/‖α̃‖₂`, up to a
  global phase.
* `Distance`: `‖α̃/‖α̃‖₂ − α/‖α‖₂‖ < 2√d · 2^{−n}/‖α‖₂`. This is a local derivation of "scales as
  `2^{−n}`".
* `Cost`: `2m + 2` calls of `amp`, `n(2m + 1)` Toffoli gates and `n(2m + 1)` measurements on every
  run. At `m = ⌊π/4θ⌋` these are at most `(π/2)√d/‖α̃‖₂ + 2` and `(π/2) n √d/‖α̃‖₂ + n`.

## Not stated (see `ITEM.md`)

* "The number of rounds ... and hence the number of uses of `amp`, is provably optimal [16]" (p. 1):
  cited, not proved (rule 5).
* "During each round of amplitude amplification, the only non-Clifford operations are `comp` and
  `amp`" (p. 3), and with it the printed total `(π/2) n √d/‖α‖₂ + O(1)` Toffoli gates as a count of
  all non-Clifford gates. Each round also has the reflections `S_χ` and `S₀`, multi-controlled `Z`
  gates. They are counted apart, not as Toffoli gates.
* The root-coefficients problem (Eqs. (8)–(9), `unif`), complex amplitudes, Grover's `rot` and
  Table I: not in the block.
* `d` not a power of two.
-/

namespace QCertBench.BBSTATEPREP

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AMPTRANS Matrix

noncomputable section

/-- **Eq. (1)**: `U` acts as `amp` for the values `val`: `|ℓ⟩|z⟩ ↦ |ℓ⟩|z ⊕ α_ℓ^(n)⟩`, bitwise `⊕` being
`+` in `Fin 2`. -/
def IsAmp {k n : ℕ} (val : Qubits k → Qubits n) (U : Op (k + n)) : Prop :=
  ∀ (e : Qubits k) (z : Qubits n), act U (ket (Fin.append e z)) = ket (Fin.append e (z + val e))

/-- **The values of Eq. (1)**: `0 ≤ α_ℓ < 1` and `val ℓ` holds `α_ℓ^(n) = ⌊2^n α_ℓ⌋`. -/
def IsValue {k n : ℕ} (α : Qubits k → ℝ) (val : Qubits k → Qubits n) : Prop :=
  (∀ e, 0 ≤ α e ∧ α e < 1) ∧ ∀ e, toNat (val e) = ⌊(2 : ℝ) ^ n * α e⌋₊

/-- **The oracle.** An operator with the action of Eq. (1) is unitary and its own inverse, so "`amp`
and its inverse" are two calls of `amp`. -/
def Oracle : Prop :=
  ∀ (k n : ℕ) (val : Qubits k → Qubits n) (U : Op (k + n)), IsAmp val U →
    U ∈ unitaryGroup (Qubits (k + n)) ℂ ∧ U * U = 1

/-- **The three steps** (pp. 1–2, Eq. (7)). For every outcome string, the run of `𝒜` on `|0⟩` is
`2^{−n/2}` times `prepOp` on `|0⟩`. That state is AMPTRANS's `outState` of the uniform superposition
written by `amp`, `d^{−1/2} ∑_ℓ |ℓ⟩|α_ℓ^(n)⟩`. Its part with `ref` and `flag` in `|0⟩` is
`d^{−1/2} ∑_ℓ α̃_ℓ |ℓ⟩|α_ℓ^(n)⟩|0⟩|0⟩|0⟩`, and the probability of that part is `‖α̃‖₂²/d`. -/
def Prepare : Prop :=
  ∀ (k n : ℕ) (val : Qubits k → Qubits n) (U : Op (k + n)), IsAmp val U →
    (∀ o : Fin n → Fin 2,
      act ((prepA k n o).eval U) (ket 0) = branchScale n • act (prepOp U) (ket 0)) ∧
    act (prepOp U) (ket 0) =
      outState (∑ e, ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹ • ket (Fin.append e (val e))) ∧
    measProj (rfW k n) 0 (act (prepOp U) (ket 0)) =
      ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹ • ∑ e, ((tilde val e : ℝ) : ℂ) • ket (label e (val e) 0 0 0) ∧
    AA.goodProb (goodχ k n) (act (prepOp U) (ket 0)) = norm2 (tilde val) ^ 2 / 2 ^ k

/-- **The algorithm is amplitude amplification** ("the remainder of the algorithm works as before").
For every `m` and every outcome vector `o`, the run on `|0⟩` is `2^{−n(2m+1)/2}` times `amp` applied to
the state of AA's program `Q^m 𝒜` on `|0⟩`, with `𝒜 = prepOp` and the good labels `goodχ`. -/
def ReduceToAA : Prop :=
  ∀ (k n : ℕ) (val : Qubits k → Qubits n) (U : Op (k + n)), IsAmp val U →
    ∀ (m : ℕ) (o : Fin (2 * m + 1) → Fin n → Fin 2),
      act ((bbRun k n m o).eval U) (ket 0) =
        branchScale n ^ (2 * m + 1) •
          act (embed (edW k n) U)
            ((AA.aaProgram (Size k n) m).run (AA.boxes (prepOp U) (goodχ k n)) (ket 0))

/-- **The amplified state.** Let some `α_ℓ^(n)` be nonzero and `sin²θ = a = ‖α̃‖₂²/d` with
`0 ≤ θ ≤ π/2`. There is a unit state `|bad⟩` with no part where `ref` and `flag` are `0` such that,
for every `m` and every outcome vector, the run ends in
`2^{−n(2m+1)/2} (sin((2m+1)θ) (α̃/‖α̃‖₂) ⊗ |0⟩ + cos((2m+1)θ) |bad⟩)`. -/
def Amplify : Prop :=
  ∀ (k n : ℕ) (val : Qubits k → Qubits n) (U : Op (k + n)), IsAmp val U → (∃ e, val e ≠ 0) →
    ∀ θ : ℝ, Real.sin θ ^ 2 = norm2 (tilde val) ^ 2 / 2 ^ k → 0 ≤ θ → θ ≤ Real.pi / 2 →
    ∃ bad : State (Size k n), ‖bad‖ = 1 ∧ measProj (rfW k n) 0 bad = 0 ∧
      ∀ (m : ℕ) (o : Fin (2 * m + 1) → Fin n → Fin 2),
        act ((bbRun k n m o).eval U) (ket 0) =
          branchScale n ^ (2 * m + 1) •
            ((Real.sin ((2 * m + 1) * θ) : ℂ) • placed (normalized (tilde val)) +
              (Real.cos ((2 * m + 1) * θ) : ℂ) • bad)

/-- **Success.** With the hypotheses of `Amplify`, for every `m`, the probability over all outcome
vectors of measuring `0` on `ref` and `flag` at the end is `sin²((2m+1)θ)`. With `m = ⌊π/4θ⌋` it is at
least `max(1 − a, a)` (AA's Theorem 2, BHMT Theorem 2). On success the state is exactly
`(α̃/‖α̃‖₂) ⊗ |0⟩`, up to a global phase ("exactly proportional to `∑_ℓ α_ℓ^(n)|ℓ⟩`", p. 4). -/
def Success : Prop :=
  ∀ (k n : ℕ) (val : Qubits k → Qubits n) (U : Op (k + n)), IsAmp val U → (∃ e, val e ≠ 0) →
    ∀ θ : ℝ, Real.sin θ ^ 2 = norm2 (tilde val) ^ 2 / 2 ^ k → 0 ≤ θ → θ ≤ Real.pi / 2 →
      (∀ m : ℕ, succProb k n m U = Real.sin ((2 * m + 1) * θ) ^ 2) ∧
      max (1 - norm2 (tilde val) ^ 2 / 2 ^ k) (norm2 (tilde val) ^ 2 / 2 ^ k) ≤
        succProb k n ⌊Real.pi / (4 * θ)⌋₊ U ∧
      ∀ (m : ℕ) (o : Fin (2 * m + 1) → Fin n → Fin 2), Real.sin ((2 * m + 1) * θ) ≠ 0 →
        ∃ s : ℂ, ‖s‖ = 1 ∧
          post (measProj (rfW k n)) (act ((bbRun k n m o).eval U) (ket 0)) 0 =
            s • placed (normalized (tilde val))

/-- **The distance to the target** (p. 4: "This error scales as `2^{−n}`", made explicit by a local
derivation). For values as in Eq. (1) with some `α_ℓ^(n)` nonzero: `‖α‖₂ > 0` and the state reached,
`α̃/‖α̃‖₂`, is within `2√d · 2^{−n}/‖α‖₂` of `|target⟩ = α/‖α‖₂` (Eq. (2)). -/
def Distance : Prop :=
  ∀ (k n : ℕ) (α : Qubits k → ℝ) (val : Qubits k → Qubits n), IsValue α val → (∃ e, val e ≠ 0) →
    0 < norm2 α ∧
    ‖normalized (tilde val) - normalized α‖ < 2 * Real.sqrt (2 ^ k) * (1 / 2 ^ n) / norm2 α

/-- **The cost**, from the same runs. For every `m` and every outcome vector:
* `2m + 2` calls of `amp`: one in `𝒜`, two in each round (`𝒜⁻¹` and `𝒜`), and one for the reset;
* `n(2m + 1)` Toffoli gates and `n(2m + 1)` measurements, from the `2m + 1` measured comparators,
  each with `n` Toffoli gates (AMPTRANS).

The reflections `S_χ` and `S₀` add no Toffoli gate; they are AA's `zeroRefl` circuits. At `m = ⌊π/4θ⌋`
with `sin²θ = ‖α̃‖₂²/d`, `0 ≤ θ ≤ π/2`, the calls of `amp` are at most `(π/2)√d/‖α̃‖₂ + 2` and the
Toffoli gates at most `(π/2) n √d/‖α̃‖₂ + n`. -/
def Cost : Prop :=
  (∀ (k n m : ℕ) (o : Fin (2 * m + 1) → Fin n → Fin 2),
    Circuit.count isAmp (bbRun k n m o) = 2 * m + 2 ∧
    Circuit.count isToff (bbRun k n m o) = n * (2 * m + 1) ∧
    Circuit.count isMeas (bbRun k n m o) = n * (2 * m + 1)) ∧
  ∀ (k n : ℕ) (val : Qubits k → Qubits n), (∃ e, val e ≠ 0) →
    ∀ θ : ℝ, Real.sin θ ^ 2 = norm2 (tilde val) ^ 2 / 2 ^ k → 0 ≤ θ → θ ≤ Real.pi / 2 →
      ((2 * ⌊Real.pi / (4 * θ)⌋₊ + 2 : ℕ) : ℝ) ≤
          Real.pi / 2 * (Real.sqrt (2 ^ k) / norm2 (tilde val)) + 2 ∧
      ((n * (2 * ⌊Real.pi / (4 * θ)⌋₊ + 1) : ℕ) : ℝ) ≤
          Real.pi / 2 * n * (Real.sqrt (2 ^ k) / norm2 (tilde val)) + n

/-- The statement of item `BBSTATEPREP`. -/
def Statement : Prop :=
  Oracle ∧ Prepare ∧ ReduceToAA ∧ Amplify ∧ Success ∧ Distance ∧ Cost

end

end QCertBench.BBSTATEPREP
