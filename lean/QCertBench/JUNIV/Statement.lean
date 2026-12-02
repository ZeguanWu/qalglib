import QCertBench.JUNIV.Model

/-!
# JUNIV: universality of `{J(α), ∧Z}` (statement)

Item `JUNIV` (`items/JUNIV/ITEM.md`), library block `juniv`. The definitions are in
`QCertBench.JUNIV.Model`. This file states; it proves nothing. `QCertBench.JUNIV.Main` proves
`statement : Statement`.

## What is claimed (reading choice R1)

The gate-level universality of `{J(α), ∧Z}`, DKP05 Lemmas 1–2 and Theorem 1 with their proofs:

* `Lemma1` (DKP05 Lemma 1, p. 3, Eq. (2)): every one-qubit unitary is
  `U = e^{iα} J(0)J(β)J(γ)J(δ)` for some real `α, β, γ, δ`.
* `Lemma2` (DKP05 Lemma 2, p. 4): for a one-qubit unitary `U = e^{iα} J(0)J(β)J(γ)J(δ)`, `∧U_12` is
  the printed product of `J`'s and `∧Z`'s, with `α' = α + (β + γ + δ)/2`.
* `Theorem1` (DKP05 Theorem 1, p. 4: "The set `{J(α), ∧Z}` generates all unitaries"): for `n ≥ 1`
  and every unitary `U` on `n` qubits there is a circuit of `J(α)` and `∧Z` gates on `n + (n − 2)`
  wires with `C(|ψ⟩ ⊗ |0…0⟩) = (U|ψ⟩) ⊗ |0…0⟩` for every data state `ψ`: exactly the form of item
  EXACTUNIV's `Universality` (work qubits returned jointly). No global phase is needed (R7): the
  factor `e^{iα}` of Lemma 1 is itself a product of `J`'s, `e^{iα} I = (J(π)J(α))²`.

The generator patterns (`𝔍(α)` realizes `J(α)`, `∧𝒵` realizes `∧Z`) are items JGADGET's `JRealizes`
and CZCNOTPAT's `CZ`, reused by name, not restated (R9).

**Not claimed** (R8): DKP07 Proposition 8's pattern-level clause (composed and tensored patterns
realize every unitary; it needs the tensor case of compositionality, issue MC-3); DKP05's
approximate universality (cited to Nielsen–Chuang p. 197); Eq. (4); "The Z–Y decomposition yields
the same lemma"; the qubit counts of the patterns.
-/

namespace QCertBench.JUNIV

open Matrix QCertBench.CIRCUIT QCertBench.JGADGET

/-- **DKP05 Lemma 1 (J-decomposition)**, p. 3: "Any unitary operator `U` on `ℂ²` can be written:
`U = e^{iα} J(0)J(β)J(γ)J(δ)` (2) for some `α, β, γ` and `δ` in `ℝ`." -/
def Lemma1 : Prop :=
  ∀ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ unitaryGroup (Fin 2) ℂ →
    ∃ α β γ δ : ℝ,
      U = Complex.exp ((α : ℂ) * Complex.I) • (jMat 0 * jMat β * jMat γ * jMat δ)

/-- **DKP05 Lemma 2**, p. 4: "For any unitary operator `U` on `ℂ²` with `J`-decomposition
`e^{iα} J(0)J(β)J(γ)J(δ)` one has:
`∧U_12 = J_1^0 J_1^{α'} J_2^0 J_2^{β+π} J_2^{−γ/2} J_2^{−π/2} J_2^0 ∧Z_12 J_2^{π/2} J_2^{γ/2}
J_2^{(−π−δ−β)/2} J_2^0 ∧Z_12 J_2^{(−β+δ−π)/2}` with `α' = α + (β+γ+δ)/2`." -/
def Lemma2 : Prop :=
  ∀ (U : Matrix (Fin 2) (Fin 2) ℂ) (α β γ δ : ℝ), U ∈ unitaryGroup (Fin 2) ℂ →
    U = Complex.exp ((α : ℂ) * Complex.I) • (jMat 0 * jMat β * jMat γ * jMat δ) →
    controlled (op1 U) =
      J1 0 * J1 (α + (β + γ + δ) / 2) * J2 0 * J2 (β + Real.pi) * J2 (-(γ / 2)) *
        J2 (-(Real.pi / 2)) * J2 0 * czOp * J2 (Real.pi / 2) * J2 (γ / 2) *
        J2 ((-Real.pi - δ - β) / 2) * J2 0 * czOp * J2 ((-β + δ - Real.pi) / 2)

/-- **DKP05 Theorem 1 (Universality)**, p. 4: "The set `{J(α), ∧Z}` generates all unitaries", read
exactly as item EXACTUNIV's `Universality`: for `n ≥ 1` and every unitary `U` on `n` qubits there is
a circuit of `J(α)` and `∧Z` gates on `n + (n − 2)` wires (the `n` data wires first, then the
`n − 2` work wires) such that, for every data state `ψ`, `C (|ψ⟩ ⊗ |0…0⟩) = (U|ψ⟩) ⊗ |0…0⟩`: the
work qubits are returned jointly with the data, and the equality is exact (no global phase). -/
def Theorem1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ U : Op n, U ∈ unitaryGroup (Qubits n) ℂ →
    ∃ C : Circuit JGate (n + (n - 2)), ∀ ψ : State n,
      act (Circuit.eval jgMat C) (tensor ψ (ket fun _ => 0)) = tensor (act U ψ) (ket fun _ => 0)

/-- The statement of item `JUNIV`. -/
def Statement : Prop :=
  Lemma1 ∧ Lemma2 ∧ Theorem1

end QCertBench.JUNIV
