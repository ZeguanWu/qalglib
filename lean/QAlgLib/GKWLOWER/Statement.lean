import QAlgLib.CTADAPTIVE.Model

/-!
# GKWLOWER: the T-count lower bound for unitary synthesis, Theorem 4.3 (statement)

Item `GKWLOWER` (`items/GKWLOWER/ITEM.md`), library block `gkwlower` (wave 12), family `USYN`. This file
states; it proves nothing.

## Source

D. Gosset, R. Kothari, K. Wu, *Quantum state preparation with optimal T-count*, arXiv:2411.04790v3
(`GKW24`): Theorem 4.3 (p. 22); "By Claim 4.11, it suffices to prove the following Proposition 4.12
and Proposition 4.13 to obtain Theorem 4.2 and Theorem 4.3 respectively" (p. 26); Proposition 4.13
(p. 27) and its proof (p. 28), which applies "the same counting argument used in the proof of
Proposition 4.12", itself "the same calculation as in the proof of Proposition 4.6" (pp. 25, 28).
Conventions (p. 2): "`O(·)`, `Ω(·)` only hide absolute constants that do not depend on any
parameter, and `log(x)` is the base 2 logarithm of `x`". Formulas checked against rendered pages on
2026-12-10.

## Model

Every object is an earlier item's: adaptive Clifford+T circuits (`AdaptiveCircuit n a`, `n` input
qubits and `a` ancillas, with any number of measurements), `Halts` (the circuit ends with probability
one on every input), the worst-case expected T-count `𝒯(𝒜)` of (53) (`Tworst`, in `[0, ∞]`),
"implements `U` up to error `ε` in diamond distance" (58) (`Implements`), Clifford circuits with
Pauli postselection (`PostCircuit`), Eq. (59) (`Maps`, wires in the order input, `t` magic states,
`a` ancillas) and the Choi state `|ι_U⟩` of (71) (`choiState`) are item `CTADAPTIVE`'s; the trace
distance `½‖ρ − σ‖₁` is item `TRACEDIST`'s `traceDist`, `|φ⟩⟨φ|` item `DENSITY`'s `ketbra`; the
Clifford group (`cliffordGroup`, which contains every global phase) is item `PAULI`'s; registers,
states and operators are item `CIRCUIT`'s.

## Claims

* `Theorem_4_3_restricted`: **the target**, Theorem 4.3 without its `log(1/ε)` term, for
  `4^n ε ≤ ε₁` only. It is not among the claims proved here (see below).
* `Proposition_4_13_restricted`: Proposition 4.13 without its `log(1/ε)` term, for `2^n ε ≤ ε₁`.
* `CliffordCount`: the number of Clifford unitaries that the proof of Proposition 4.6 uses (p. 25,
  again on p. 28), read up to global phase. **The source asserts it without proof; it is not proved
  here, it is not an axiom, and it is a hypothesis of no target.** It only names the condition of
  the two conditional claims below.
* `Reduction_4_11`: Proposition 4.13 gives Theorem 4.3, through Claim 4.11 (p. 26).
* `Counting_4_13`: the counting argument, `CliffordCount → Proposition_4_13_restricted`.
* `Theorem_4_3_of_CliffordCount`: `CliffordCount → Theorem_4_3_restricted`; it follows from the two
  claims before it.
* `Statement`: the three claims that this item proves. The last two are local results under an
  extra condition, `CliffordCount`, and are not Theorem 4.3 (`AGENTS.md` §3 step 5).

## Where the statement differs from the printed claims

* **The `log(1/ε)` term is left out** (issue USYN-18). The source takes the `Ω(log(1/ε))` part of
  Theorem 4.3 and Proposition 4.13 from "[BCHK20, Lemma 5.9]" (p. 28), whose proof BCHK20 omits.
* **The range of `ε`** (issues USYN-19, USYN-20 (ii)). Theorem 4.3 prints no range, and its proof
  uses "`ε < 1/8`" and "Assume `ε` is a small constant" (p. 28). The packing that the proof needs,
  Fact 4.16, is proved by item `GKWPACK` only for `ε ≤ min(ε₀, 2^{−n})` (its R2: the printed proof
  uses a false step, and the rest of the range has no proof in the source). The proof here uses it at
  three times the error of Proposition 4.13, and Proposition 4.13 at the error `√(6ε)` of Claim 4.11,
  so both claims are stated in the range that this gives: `2^n ε ≤ ε₁` for Proposition 4.13 and
  `4^n ε ≤ ε₁` for Theorem 4.3, with `ε₁` an absolute constant chosen first.
* **`Ω(·)`** is read with explicit constants chosen before `n` and `ε` (`AGENTS.md` §4), and `log`
  is `Real.logb 2`.
* **The unitary `U` is chosen after `n` and `ε`.** "There is an `n`-qubit unitary `U` such that …
  error `ε` …" can also be read with one `U` for every `ε`; the proof takes `U` from Fact 4.16 at a
  scale given by `ε`, so it gives only a `U` that depends on `ε`.
* **`n ≥ 1`.** No range of `n` is printed. For `n = 0` every unitary is a phase, which the empty
  circuit implements exactly with no T gate.
* **A state is a unit vector**: `|φ⟩` of Proposition 4.13 has `‖φ‖ = 1`.
* **`CliffordCount` up to global phase.** The proof of Proposition 4.6 counts "`2^{O((n+t)²)}`
  Clifford unitaries `C` on `n + t` qubits". With every global phase the Clifford group is infinite;
  the count is read as: some finite set of at most `2^{c K²}` unitaries on `K` qubits contains every
  Clifford unitary up to a scalar factor, for every `K`, with one constant `c` chosen first.
* **The counting argument** is stated for each circuit's own number `t` of magic states. The printed
  argument assumes one `t` for every unitary ("Suppose that for every diagonal unitary `D` there is a
  Clifford circuit … `𝒞(|0^{2n}⟩|T⟩^{⊗t}|0^a⟩) = |φ⟩|0^{t+a}⟩`", p. 28).

## Not stated

* Theorems 4.1 and 4.2, Propositions 4.6 and 4.12, Facts 4.7 and 4.15 (state preparation and diagonal
  unitaries; not part of block `gkwlower`).
* The `Ω(log(1/ε))` term (above).
-/

namespace QAlgLib.GKWLOWER

open Matrix QAlgLib.CIRCUIT QAlgLib.DENSITY QAlgLib.TRACEDIST QAlgLib.CTADAPTIVE
open QAlgLib.PAULI (UOp cliffordGroup)
open scoped ENNReal

noncomputable section

/-- **Theorem 4.3** (GKW24 p. 22), the target, in a restricted range. Printed: "There is an
`n`-qubit unitary `U` such that any adaptive Clifford+T circuit `𝒜` that implements `U` up to error
`ε` in diamond distance satisfies `𝒯(𝒜) = Ω(2^n √(log(1/ε)) + log(1/ε))`."

Here, without the `log(1/ε)` term (issue USYN-18) and only for `4^n ε ≤ ε₁` (issue USYN-19): there
are constants `c, ε₁ > 0` such that for every `n ≥ 1` and every `ε > 0` with `4^n ε ≤ ε₁` there is an
`n`-qubit unitary `U` such that every adaptive Clifford+T circuit `𝒜`, with any number `a` of
ancillas, that ends with probability one and implements `U` up to error `ε` in diamond distance has
`𝒯(𝒜) ≥ c · 2^n · √(log₂(1/ε))`. -/
def Theorem_4_3_restricted : Prop :=
  ∃ c ε₁ : ℝ, 0 < c ∧ 0 < ε₁ ∧
    ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → (4 : ℝ) ^ n * ε ≤ ε₁ →
      ∃ U : Op n, U ∈ unitaryGroup (Qubits n) ℂ ∧
        ∀ (a : ℕ) (𝒜 : AdaptiveCircuit n a), 𝒜.Halts → 𝒜.Implements U ε →
          ENNReal.ofReal (c * 2 ^ n * √(Real.logb 2 (1 / ε))) ≤ 𝒜.Tworst

/-- **Proposition 4.13** (GKW24 p. 27) in a restricted range. Printed: "There is an `n`-qubit
unitary `U` such that the following holds. Assume `𝒞` is a Clifford circuit with `m` Pauli
postselections and `a` ancillas. Assume `𝒞(|0^{2n}⟩|T⟩^{⊗t}|0^a⟩) = |φ⟩|0^{t+a}⟩` and
`½‖|φ⟩⟨φ| − |ι_U⟩⟨ι_U|‖₁ ≤ ε`. Then `t = Ω(2^n √(log(1/ε)) + log(1/ε))`."

Here, without the `log(1/ε)` term and only for `2^n ε ≤ ε₁`: there are constants `c, ε₁ > 0` such
that for every `n ≥ 1` and every `ε > 0` with `2^n ε ≤ ε₁` there is an `n`-qubit unitary `U` such that
every Clifford circuit `𝒞` with Pauli postselection, `2n` input qubits, `t` magic states and `a`
ancillas, any number of postselections, that maps `|0^{2n}⟩|T⟩^{⊗t}|0^a⟩` to `|φ⟩|0^{t+a}⟩` with a
unit vector `|φ⟩` at trace distance at most `ε` from `|ι_U⟩` has `t ≥ c · 2^n · √(log₂(1/ε))`. -/
def Proposition_4_13_restricted : Prop :=
  ∃ c ε₁ : ℝ, 0 < c ∧ 0 < ε₁ ∧
    ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → (2 : ℝ) ^ n * ε ≤ ε₁ →
      ∃ U : Op n, U ∈ unitaryGroup (Qubits n) ℂ ∧
        ∀ (t a : ℕ) (𝒞 : PostCircuit (n + n + t + a)) (φ : State (n + n)),
          ‖φ‖ = 1 → 𝒞.Maps (ket 0) φ → traceDist (ketbra φ) (ketbra (choiState U)) ≤ ε →
            c * 2 ^ n * √(Real.logb 2 (1 / ε)) ≤ (t : ℝ)

/-- **The number of Clifford unitaries**, as the proof of Proposition 4.6 uses it (GKW24 p. 25:
"note that there are `2^{O((n+t)²)}` Clifford unitaries `C` on `n + t` qubits"; it is used again
inside the count of canonical forms in the proof of Proposition 4.12, p. 28: "there are at most
`2^{O(n²+t²)}` different canonical forms on `2n + t` qubits"), read up to global phase: there is
a constant `c > 0` such that for every `K` some finite set of at most `2^{c K²}` unitaries on `K`
qubits contains every `K`-qubit Clifford unitary up to a scalar factor.

**Not proved in this item and not an axiom.** The source asserts the number without proof.
Item `GKWCOUNT` (R13) points to a published proof (Aaronson–Gottesman, arXiv:quant-ph/0406196,
Lemma 5 with the size of a tableau), which this item did not re-read; whether to use it is the
owner's decision. This proposition is a hypothesis of no target; it is only the condition of
`Counting_4_13` and `Theorem_4_3_of_CliffordCount`. -/
def CliffordCount : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, ∃ S : Finset (UOp K), (S.card : ℝ) ≤ (2 : ℝ) ^ (c * (K : ℝ) ^ 2) ∧
    ∀ C ∈ cliffordGroup K, ∃ D ∈ S, ∃ z : ℂ, (C : Op K) = z • (D : Op K)

/-- **The reduction through Claim 4.11** (GKW24 p. 26): "By Claim 4.11, it suffices to prove the
following Proposition 4.12 and Proposition 4.13 to obtain Theorem 4.2 and Theorem 4.3 respectively";
p. 28: "prove Proposition 4.12 and Proposition 4.13, which, combined with Claim 4.11, complete the
proof of Theorem 4.2 and Theorem 4.3".
Here: Proposition 4.13 in its range gives Theorem 4.3 in its range. -/
def Reduction_4_11 : Prop :=
  Proposition_4_13_restricted → Theorem_4_3_restricted

/-- **The counting argument** (GKW24 p. 28, proof of Proposition 4.13: "the same counting argument
used in the proof of Proposition 4.12, but now with the unitaries `U = U_j` for each `j ∈ [N]` from
Fact 4.16 and `N = (1/ε)^{Θ(4^n)}`"), with the number of Clifford unitaries as its condition: if
`CliffordCount` holds, then Proposition 4.13 holds in its range.

A local result under an extra condition: `CliffordCount` is not proved. -/
def Counting_4_13 : Prop :=
  CliffordCount → Proposition_4_13_restricted

/-- **Theorem 4.3 under the condition `CliffordCount`**: it follows from `Reduction_4_11` and
`Counting_4_13`. A local result under an extra condition, not Theorem 4.3: `CliffordCount` is not
proved. -/
def Theorem_4_3_of_CliffordCount : Prop :=
  CliffordCount → Theorem_4_3_restricted

/-- **The claims that item `GKWLOWER` proves.** The target, `Theorem_4_3_restricted`, is not among
them: the last two claims take `CliffordCount` as a condition, and `CliffordCount` is not proved. -/
def Statement : Prop :=
  Reduction_4_11 ∧ Counting_4_13 ∧ Theorem_4_3_of_CliffordCount

end

end QAlgLib.GKWLOWER
