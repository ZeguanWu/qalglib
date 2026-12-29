import QAlgLib.BLOCKDIL.Statement
import QAlgLib.EXACTAMP.Statement

/-!
# YZZUSYN: unitary synthesis with `O(d^{5/4} L^{5/8} log d)` T gates, Yuan–Zhang–Zi Theorem I.1 (statement)

Item `YZZUSYN` (`items/YZZUSYN/ITEM.md`), library block `yzzusyn` (wave 12), the main target of family `USYN`.
This file defines and states; it proves nothing. Every definition below is part of the frozen statement. The
Clifford+T model is item `CTMODEL`'s; the block dilation `W` is item `BLOCKDIL`'s; Lemma V.1's `Q` is item
`EXACTAMP`'s.

## Source (formulas checked on rendered pages on 2026-12-08, restated here in our words)

P. Yuan, S. Zhang and W. Zi, arXiv:2608.17846v2 (registry key `arxiv:2608.17846`, library label `YZZ26`).

* **Standing assumptions**, p. 1: `n`-qubit synthesis with error `0 < ε < 1/2`; all logarithms are base two.
* **Definition II.1**, p. 2: a circuit `Ũ` on the `n` data qubits and `m` ancillas implements `U` with error
  `ε` if `‖Ũ J₀ − J₀ U‖ ≤ ε` (7), with `J₀|ψ⟩ = |ψ⟩|0^m⟩` (6).
* **Theorem I.1**, p. 1, with **Eq. (2)**: for every effectively specified `U ∈ U(2^n)` there is a Clifford+T
  circuit that implements `U` with error at most `ε`. If `n + log(1/ε) ≤ 2^n`, the circuit has T-count
  `O(n 2^{5n/4} (n + log(1/ε))^{5/8})` (2) and uses `O(2^n √(n + log(1/ε)))` clean ancillas. `U` is
  *effectively specified* if its entries can be approximated to any precision with certified error bounds;
  the classical preprocessing time is not counted (p. 1).
* **Theorem V.4** (restatement of Theorem I.1), p. 8: let `d = 2^n`, `0 < ε < 1/2` and
  `L := n + log(1/ε)`. For any `U ∈ U(d)` there is a Clifford+T circuit that implements `U` with error at most
  `ε` in the sense of Definition II.1. If `L ≤ d`, the circuit has T-count `O(d^{5/4} L^{5/8} log d)` (97) and
  uses `O(d √L)` clean ancillas. Proof (98)–(110), pp. 8–9.
* **§V, p. 6, (67)–(69)**: `c := ρ⁻¹` (67); in Eq. (50), since `W` is unitary,
  `‖J₀†WJ₀‖ = ‖V/ρ‖ = 1/ρ = c ≤ 1` (68); moreover `g ≤ 1` implies `ρ = Dg ≤ D ≤ d`, therefore
  `0 < c ≤ 1` and `Q := Θ(ρ) = O(d)` (69), `Q` being the degree of Lemma V.1 at `c`.
* After the proof, p. 9: for `L > d` the paper uses the construction of Tan's Theorem 1.1 (its reference [24])
  and states its counts (111). That case is not proved in the paper.

## How the statement reads it (each point is a reading choice in `ITEM.md`)

* **Scope** (R1): `TheoremV4` is Theorem V.4 = Theorem I.1 for `L ≤ d`, with both counts. `Eq67to69` is
  (67)–(69), which item `EXACTAMP` left to this item. Not claimed: the case `L > d` (Eq. (111) and the
  existence of some circuit there), which the paper takes from Tan without proof; §VI–§VII.
* **Implements with error `ε`** (R2) is item `CTMODEL`'s `EpsApprox U ε ℓ m`: one program over `H`, `S`, `T`
  and `CNOT` on `n + m` wires, with exactly `ℓ` letters `T`, whose operator `Ũ` has `‖Ũ J₀ − J₀ U‖ ≤ ε`
  (Definition II.1, operator norm, global phase included). All `m` extra qubits are counted and must return to
  `|0⟩` jointly with the output (issue USYN-10).
* **`O(…)`** (R3): one constant `C`, chosen before `n`, `ε` and `U`, bounds both the T gates and the ancillas.
* **Form of the bound** (R4): Eq. (2), `n · 2^{5n/4} · L^{5/8}`. It is (97)'s `d^{5/4} L^{5/8} log d`, since
  `log₂ d = n` (`Sanity.lean`). The ancilla bound is `2^n √L = d √L`.
* **Range** (R5): every `n`, `0 < ε < 1/2` (Theorem V.4 and p. 1) and `L ≤ d`. These force `n ≥ 2`
  (`Sanity.lean`). The proof's line (100) says "for any `ε ∈ (0, 1)`"; the theorem's range is the one taken.
* **`log` is `log₂`** (R6), as on p. 1, in `L`.
* **Every unitary `U`** (R7): Theorem V.4 is stated "for any `U ∈ U(d)`", Theorem I.1 for every effectively
  specified `U` (entries computable to any precision with certified error bounds, p. 1). The proof gives a
  circuit for every `U`, and the statement asserts that it exists; the circuit may depend on `U`. How it is
  found (the classical preprocessing of p. 1, and the randomized search for the signs of Lemma III.1 on p. 2,
  whose time the paper does not count) is not part of the claim.
* **(67)–(69)** (R8): for every `r ≥ 0` and `k ≥ 1` (the range of Lemma IV.1, where (50) holds) and every
  block-flattened unitary `V` (item `BLOCKDIL`'s `IsBlockFlat`), with `c = 1/ρ`: `‖J₀†WJ₀‖ = ‖V/ρ‖ = 1/ρ`,
  `0 < c ≤ 1`, `ρ ≤ D ≤ d`; and every `Q` of Lemma V.1 at `c` (item `EXACTAMP`'s `IsResponse`) has
  `ρ ≤ Q ≤ πρ/2 + 2 ≤ πd/2 + 2`. `Θ(ρ)` and `O(d)` are read with the constants of (A3), the printed proof's.
* **Flagged input** (R9): the proof uses Lemma II.2 (through Lemma IV.2) and Lemma II.5 (through Lemma V.3),
  which rest on single-qubit synthesis. By the owner's decision of 2026-12-07 that is the explicit hypothesis
  `FLAGGED.SingleQubitCliffordTApprox` (`items/FLAGGED_RESULTS.md`), taken once by `TheoremV4`. `Eq67to69`
  does not use it.

Auto-approved 2026-12-08 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QAlgLib.YZZUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **YZZ26 Theorem V.4's `L = n + log(1/ε)`**, with the logarithm to base `2` (p. 1). -/
def bigL (n : ℕ) (ε : ℝ) : ℝ :=
  n + Real.logb 2 (1 / ε)

/-- **YZZ26 (67)–(69)**, for `n = r + k` with `k ≥ 1` and any `r ≥ 0`, and every block-flattened unitary `V`
(`D = 2^r`, `d = 2^{r+k}`, `ρ = Dg`, `c = 1/ρ`):
* (68): `‖J₀†WJ₀‖ = ‖V/ρ‖ = 1/ρ`, and `c ≤ 1`;
* `ρ ≤ D ≤ d`, and `0 < c` (69);
* (69): every degree `Q` of Lemma V.1 at `c` has `ρ ≤ Q ≤ πρ/2 + 2 ≤ πd/2 + 2`. -/
def Eq67to69 : Prop :=
  ∀ r k : ℕ, 1 ≤ k → ∀ V : Op (r + k), BLOCKDIL.IsBlockFlat V →
    ‖(BLOCKDIL.cleanEmb r k)ᴴ * BLOCKDIL.dilW V * BLOCKDIL.cleanEmb r k‖ =
        ‖((BLOCKDIL.rho r k : ℝ) : ℂ)⁻¹ • V‖ ∧
      ‖((BLOCKDIL.rho r k : ℝ) : ℂ)⁻¹ • V‖ = (BLOCKDIL.rho r k)⁻¹ ∧
      0 < (BLOCKDIL.rho r k)⁻¹ ∧ (BLOCKDIL.rho r k)⁻¹ ≤ 1 ∧
      BLOCKDIL.rho r k ≤ 2 ^ r ∧ (2 : ℝ) ^ r ≤ 2 ^ (r + k) ∧
      ∀ (Q : ℕ) (P : Polynomial ℂ), EXACTAMP.IsResponse (BLOCKDIL.rho r k)⁻¹ Q P →
        BLOCKDIL.rho r k ≤ Q ∧ (Q : ℝ) ≤ Real.pi * BLOCKDIL.rho r k / 2 + 2 ∧
          (Q : ℝ) ≤ Real.pi * 2 ^ (r + k) / 2 + 2

/-- **YZZ26 Theorem V.4 = Theorem I.1**, the case `L ≤ d`: there is an absolute constant `C` such that for
every `n`, every `0 < ε < 1/2` with `L = n + log₂(1/ε) ≤ 2^n`, and every `U ∈ U(2^n)`, some Clifford+T circuit
implements `U` with error at most `ε` (Definition II.1) with at most `C · n 2^{5n/4} L^{5/8}` T gates and at
most `C · 2^n √L` clean ancillas. -/
def TheoremV4 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → bigL n ε ≤ 2 ^ n →
    ∀ U ∈ unitaryGroup (Qubits n) ℂ,
      ∃ ℓ m : ℕ, EpsApprox U ε ℓ m ∧
        (ℓ : ℝ) ≤ C * ((n : ℝ) * (2 : ℝ) ^ (5 * (n : ℝ) / 4) * bigL n ε ^ ((5 : ℝ) / 8)) ∧
        (m : ℝ) ≤ C * ((2 : ℝ) ^ n * √(bigL n ε))

/-- **The statement of item `YZZUSYN`** (block `yzzusyn`): (67)–(69), and YZZ26 Theorem V.4 = Theorem I.1 for
`L ≤ d` under the flagged hypothesis for single-qubit synthesis. -/
def Statement : Prop :=
  Eq67to69 ∧ (FLAGGED.SingleQubitCliffordTApprox → TheoremV4)

end

end QAlgLib.YZZUSYN
