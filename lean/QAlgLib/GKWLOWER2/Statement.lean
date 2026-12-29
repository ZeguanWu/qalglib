import QAlgLib.CTADAPTIVE.Model
import QAlgLib.FLAGGED.UnitaryCovering

/-!
# GKWLOWER2: the T-count lower bound for unitary synthesis, Theorem 4.3, for every small `ε`
(statement)

Item `GKWLOWER2` (`items/GKWLOWER2/ITEM.md`), library block `gkwlower` (wave 12), family `USYN`. This
file states; it proves nothing.

## Source

D. Gosset, R. Kothari, K. Wu, *Quantum state preparation with optimal T-count*, arXiv:2411.04790v3
(`GKW24`): Theorem 4.3 (p. 22); "By Claim 4.11, it suffices to prove the following Proposition 4.12
and Proposition 4.13 to obtain Theorem 4.2 and Theorem 4.3 respectively" (p. 26); Proposition 4.13
(p. 27) and its proof (p. 28), which applies "the same counting argument used in the proof of
Proposition 4.12", itself "the same calculation as in the proof of Proposition 4.6" (p. 28; that
proof is on p. 25).
Conventions (p. 2, footnote 3): "asymptotic notations `O(·)`, `Ω(·)` only hide absolute constants
that do not depend on any parameter, and `log(x)` is the base 2 logarithm of `x`". Formulas checked
against rendered pages on 2026-12-15.

## Why a second statement

Item `GKWLOWER` stated Theorem 4.3 only for `4^n ε ≤ ε₁` and Proposition 4.13 only for `2^n ε ≤ ε₁`
(`QAlgLib.GKWLOWER.Theorem_4_3_restricted`, `QAlgLib.GKWLOWER.Proposition_4_13_restricted`), because
the packing they need, Fact 4.16, was proved only for `ε ≤ min(ε₀, 2^{-n})` (issue USYN-19). On
2026-12-14 the owner (Dongwei) chose to take a lower bound on the covering numbers of the unitary
group as true, with the flag "proof not found yet" (`AGENTS.md` §2 rule 4):
`QAlgLib.FLAGGED.UnitaryCoveringLowerBound` (`lean/QAlgLib/FLAGGED/UnitaryCovering.lean`). Under that
flag item `GKWPACK2` proved Fact 4.16 for every `ε` below a constant. Item `GKWLOWER`'s claims also
took the number of Clifford unitaries (`QAlgLib.GKWLOWER.CliffordCount`) as a condition; item `AGCLIFF`
has proved it (`QAlgLib.AGCLIFF.cliffordCount`), so it is not a hypothesis here. This file states both
claims for every `ε` below a constant, with the flagged result as the only unproved result assumed.
The frozen statement of item `GKWLOWER` stays as it is.

## Model

Every object is an earlier item's, as in item `GKWLOWER`: adaptive Clifford+T circuits
(`AdaptiveCircuit n a`, `n` input qubits and `a` ancillas, with any number of measurements), `Halts`
(the circuit ends with probability one on every input), the worst-case expected T-count `𝒯(𝒜)` of
(53) (`Tworst`, in `[0, ∞]`), "implements `U` up to error `ε` in diamond distance" (58)
(`Implements`), Clifford circuits with Pauli postselection (`PostCircuit`), Eq. (59) (`Maps`, wires in
the order input, `t` magic states, `a` ancillas) and the Choi state `|ι_U⟩` of (71) (`choiState`) are
item `CTADAPTIVE`'s; the trace distance `½‖ρ − σ‖₁` is item `TRACEDIST`'s `traceDist`, `|φ⟩⟨φ|` item
`DENSITY`'s `ketbra`; registers, states and operators are item `CIRCUIT`'s.

## Claims

* `Theorem_4_3`: **the target**, Theorem 4.3 without its `log(1/ε)` term, for `n ≥ 1` and every
  `0 < ε ≤ ε₀`, with constants `c, ε₀ > 0` chosen first.
* `Proposition_4_13`: Proposition 4.13 without its `log(1/ε)` term, in the same form; the source
  proves Theorem 4.3 from it (p. 26).
* `Statement`: `UnitaryCoveringLowerBound → Proposition_4_13 ∧ Theorem_4_3`. The flagged result is the
  only unproved result assumed, and it is visible in the statement. The other conditions that are not
  printed (`n ≥ 1`, `ε ≤ ε₀`, `Halts`, a unit `|φ⟩`) are readings, listed below.

## Where the statement differs from the printed claims

* **The hypothesis.** The two claims are printed with no hypothesis. The proof takes its unitaries
  from Fact 4.16, whose printed proof has a false step (issue USYN-19); Fact 4.16 for every small `ε`
  is proved only from the flagged covering bound.
* **The `log(1/ε)` term is left out** (issue USYN-18). The source takes this part of both claims from
  another paper ("As above, the `Ω(log(1/ε))` lower bound follows from [BCHK20]", p. 28; above,
  "[BCHK20, Lemma 5.9]"; Beverland, Campbell, Howard and Kliuchnikov, arXiv:1904.01124), which omits
  the proof of that lemma. The term left out is the larger one when `log₂(1/ε) > 4^n`.
* **The range of `ε`** (issue USYN-20 (ii)). Both claims are printed with no range, and the proof of
  Proposition 4.13 names none. The proofs whose counting it reuses say "Assume `ε < 1/8`" and "since
  `ε < 1/8`" (p. 25, Proposition 4.6), "Assume `ε` is a small constant" and "since `ε < 1/8`" (p. 28,
  Proposition 4.12); for Theorem 4.3 that error is the `√(6ε)` of Claim 4.11. Read as: every `ε` with
  `0 < ε ≤ ε₀`, where `ε₀ > 0` is an absolute constant chosen before `n` and `ε`. No condition links
  `ε` and `n`, and the number `1/8` is not claimed as the range.
* **`Ω(·)`** is read with explicit constants chosen before `n` and `ε` (`AGENTS.md` §4), and `log`
  is `Real.logb 2`.
* **The unitary `U` is chosen after `n` and `ε`.** "There is an `n`-qubit unitary `U` such that …
  error `ε` …" can also be read with one `U` for every `ε`; the proof takes `U` from Fact 4.16 at a
  scale given by `ε`, so it gives only a `U` that depends on `ε`.
* **`n ≥ 1`.** No range of `n` is printed. For `n = 0` every unitary is a phase, which the empty
  circuit implements exactly with no T gate.
* **A circuit ends with probability one** (`Halts`), which the source assumes when it calls `𝒜` a
  channel; and **a state is a unit vector**: `|φ⟩` of Proposition 4.13 has `‖φ‖ = 1`.
* **A failed postselection.** The source defines the postselected state "arbitrarily if `(I + P)|φ⟩`
  becomes zero" (p. 23). In item `CTADAPTIVE`'s model it is then the zero vector, so with `‖φ‖ = 1` a
  run with a failed postselection never meets the hypotheses of Proposition 4.13, and the claim says
  nothing about it. With an arbitrary state there the claim would be false: a circuit with `t = 0`
  could output `|ι_U⟩|0^a⟩`.

## Not stated

* The `Ω(log(1/ε))` term (above).
* Theorems 4.1 and 4.2, Propositions 4.6 and 4.12 (state preparation and diagonal unitaries; not part
  of block `gkwlower`).
* A value of `c` or `ε₀`, and any claim for `ε > ε₀`.
-/

namespace QAlgLib.GKWLOWER2

open Matrix QAlgLib.CIRCUIT QAlgLib.DENSITY QAlgLib.TRACEDIST QAlgLib.CTADAPTIVE
open scoped ENNReal

noncomputable section

/-- **Proposition 4.13** (GKW24 p. 27) for every `ε` below a constant. Printed: "There is an
`n`-qubit unitary `U` such that the following holds. Assume `𝒞` is a Clifford circuit with `m` Pauli
postselections and `a` ancillas. Assume `𝒞(|0^{2n}⟩|T⟩^{⊗t}|0^a⟩) = |φ⟩|0^{t+a}⟩` and
`½‖|φ⟩⟨φ| − |ι_U⟩⟨ι_U|‖₁ ≤ ε`. Then `t = Ω(2^n √(log(1/ε)) + log(1/ε))`."

Here, without the `log(1/ε)` term (issue USYN-18): there are constants `c, ε₀ > 0` such that for every
`n ≥ 1` and every `ε` with `0 < ε ≤ ε₀` there is an `n`-qubit unitary `U` such that every Clifford
circuit `𝒞` with Pauli postselection, `2n` input qubits, `t` magic states and `a` ancillas, any number
of postselections, that maps `|0^{2n}⟩|T⟩^{⊗t}|0^a⟩` to `|φ⟩|0^{t+a}⟩` with a unit vector `|φ⟩` at
trace distance at most `ε` from `|ι_U⟩` has `t ≥ c · 2^n · √(log₂(1/ε))`. -/
def Proposition_4_13 : Prop :=
  ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧
    ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ U : Op n, U ∈ unitaryGroup (Qubits n) ℂ ∧
        ∀ (t a : ℕ) (𝒞 : PostCircuit (n + n + t + a)) (φ : State (n + n)),
          ‖φ‖ = 1 → 𝒞.Maps (ket 0) φ → traceDist (ketbra φ) (ketbra (choiState U)) ≤ ε →
            c * 2 ^ n * √(Real.logb 2 (1 / ε)) ≤ (t : ℝ)

/-- **Theorem 4.3** (GKW24 p. 22), the target, for every `ε` below a constant. Printed: "There is an
`n`-qubit unitary `U` such that any adaptive Clifford+T circuit `𝒜` that implements `U` up to error
`ε` in diamond distance satisfies `𝒯(𝒜) = Ω(2^n √(log(1/ε)) + log(1/ε))`."

Here, without the `log(1/ε)` term (issue USYN-18): there are constants `c, ε₀ > 0` such that for every
`n ≥ 1` and every `ε` with `0 < ε ≤ ε₀` there is an `n`-qubit unitary `U` such that every adaptive
Clifford+T circuit `𝒜`, with any number `a` of ancillas, that ends with probability one and implements
`U` up to error `ε` in diamond distance has `𝒯(𝒜) ≥ c · 2^n · √(log₂(1/ε))`. -/
def Theorem_4_3 : Prop :=
  ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧
    ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ U : Op n, U ∈ unitaryGroup (Qubits n) ℂ ∧
        ∀ (a : ℕ) (𝒜 : AdaptiveCircuit n a), 𝒜.Halts → 𝒜.Implements U ε →
          ENNReal.ofReal (c * 2 ^ n * √(Real.logb 2 (1 / ε))) ≤ 𝒜.Tworst

/-- **The statement of item `GKWLOWER2`**: Proposition 4.13 and Theorem 4.3 (the target) for every `ε`
below a constant, without their `log(1/ε)` terms, under the flagged lower bound on the covering
numbers of the unitary group (Zhao et al., arXiv:2310.19882v2, Lemma 9; flag: proof not found
yet). -/
def Statement : Prop :=
  FLAGGED.UnitaryCoveringLowerBound → Proposition_4_13 ∧ Theorem_4_3

end

end QAlgLib.GKWLOWER2
