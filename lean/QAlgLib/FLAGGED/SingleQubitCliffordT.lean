import QAlgLib.CIRCUIT.Model
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Worst-case single-qubit Clifford+T approximation — flagged: proof not found yet

**Flag: proof not found yet** (owner decision of 2026-12-07 on issue USYN-1, option (b);
`items/FLAGGED_RESULTS.md`, `items/CTSINGLE/README.md`).

Library block `ctsingle` (family `USYN`, wave 12), statement (T): there is an absolute constant
`c` such that for every `0 < ε < 1` and every `R ∈ SU(2)` there is `R̃ ∈ SU(2)` with
`‖R − R̃‖ ≤ ε` that is a product of at most `c log₂(2/ε)` Hadamard and `T` gates, read up to the
factors `ω^j` that make an `H`/`T` word unimodular, with no ancilla.

* As published: M. Tan, *Unitary synthesis with fewer T gates*, arXiv:2509.25702v1, Lemma 2.4
  (p. 4, checked on a rendered page): "For any `ε > 0` and any `U ∈ SU(2)`, there exists
  `Ũ ∈ SU(2)` such that `‖U − Ũ‖ ≤ ε` and `Ũ` is a product of `O(log(1/ε))` Hadamard and `T`
  gates", cited there to Ross–Selinger. The same result is used, with a citation, by
  Yuan–Zhang–Zi (arXiv:2608.17846v2, Lemma II.5, p. 3) and Liu et al. (arXiv:2610.18589v1, §II C,
  Eq. (3), p. 3).
* Sources of the bound: N. J. Ross and P. Selinger, *Optimal ancilla-free Clifford+T
  approximation of z-rotations*, arXiv:1403.2975 (registry `RS14`), §8.3, the worst-case remark
  (`K + 4 log₂(1/ε)`), Proposition 8.8 and Hypothesis 8.3; P. Selinger, *Efficient Clifford+T
  approximation of single-qubit operators*, arXiv:1212.6253 (`Sel15`), §7 (Theorem 22,
  Algorithm 23, Fact 27, §7.2: `K + 12 log₂(1/ε)` for `SU(2)` by Euler angles) and §8
  (Hypothesis 29).
* Why the flag: both worst-case counts rest on a hypothesis about the distribution of primes
  (RS14 Hypothesis 8.3, Sel15 Hypothesis 29). No source read for wave 12 proves the statement
  unconditionally (Kliuchnikov–Maslov–Mosca arXiv:1212.0822 is a sketch with two ancillas
  returned up to the error). By the owner's decision it is taken as true with the flag above,
  **never as an axiom**: this module only defines the proposition `SingleQubitCliffordTApprox`
  and proves nothing. Every theorem that uses it takes it as an explicit hypothesis
  `(hCT : SingleQubitCliffordTApprox)`.

## Reading (block `ctsingle`; the choices are listed in `items/CTSINGLE/README.md`)

* **Gates.** `H = (1/√2) [[1, 1], [1, -1]]` and `T = diag(1, e^{iπ/4})` are item `CIRCUIT`'s
  `hadamardMat` and `phaseMat (π/4)`; the latter is the matrix of item `MBU`'s `T`, which is the
  `T` letter of item `CTMODEL`. A word is a list of letters, `false` for `H` and `true` for `T`;
  its matrix is the product of its letters' matrices in the order written, and its number of
  gates is its length (the number of `T` gates is at most that).
* **`O(log(1/ε))`** is `∃ c` with at most `c log₂(2/ε)` gates for `0 < ε < 1`, `c` chosen
  before `ε` and `R` (Tan says "any `ε > 0`"; for `ε ≥ 1` the expression `log(1/ε) ≤ 0` gives no
  count).
* **`Ũ ∈ SU(2)` is a product of `H` and `T` gates** is read up to a factor `ω^j`,
  `ω = e^{iπ/4}` (issue USYN-1): a word has determinant `(−1)^a ω^b` (`a` letters `H`, `b`
  letters `T`), so `Ũ = ω^j W` with `W` a word and `Ũ ∈ SU(2)`. The scalar `ω I = (SH)³` is a
  Clifford with no `T` gate.
* **Norm.** The operator norm (spectral norm) of `2 × 2` complex matrices, Mathlib's
  `Matrix.Norms.L2Operator`, the norm of Tan's Definition 1.2 and of item `CTMODEL`.
* **No ancilla**, and the error is measured with the global phase counted.
-/

namespace QAlgLib.FLAGGED

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The letters of an `H`/`T` word: `false` is the Hadamard gate `H = (1/√2) [[1, 1], [1, -1]]`
and `true` is `T = diag(1, e^{iπ/4})` (item `CIRCUIT`'s `hadamardMat` and `phaseMat (π/4)`). -/
def htLetter : Bool → Matrix (Fin 2) (Fin 2) ℂ
  | false => CIRCUIT.hadamardMat
  | true => CIRCUIT.phaseMat (Real.pi / 4)

/-- The matrix of a word of `H` and `T` gates: the product of its letters' matrices in the order
written (`htWord [a, b] = htLetter a * htLetter b`). The word's number of gates is its length. -/
def htWord (w : List Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (w.map htLetter).prod

/-- `ω = e^{iπ/4}`. -/
def omega : ℂ :=
  Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)

/-- **Worst-case single-qubit Clifford+T approximation** (Tan25 Lemma 2.4, cited to Ross–Selinger;
YZZ26 Lemma II.5; Liu26 Eq. (3)), as library block `ctsingle` (T) reads it: there is an absolute
constant `c` such that for every `0 < ε < 1` and every `R ∈ SU(2)` there are a word `w` of at most
`c log₂(2/ε)` Hadamard and `T` gates and a power `ω^j` with `ω^j · w ∈ SU(2)` and
`‖R − ω^j · w‖ ≤ ε` in operator norm, with no ancilla.

**Flag: proof not found yet** (owner decision 2026-12-07, `items/FLAGGED_RESULTS.md`): the
published worst-case bounds rest on a hypothesis about the distribution of primes (RS14
Hypothesis 8.3, Sel15 Hypothesis 29). This is a proposition, not an axiom: theorems that use it
take it as an explicit hypothesis. -/
def SingleQubitCliffordTApprox : Prop :=
  ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ R ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ (w : List Bool) (j : ℕ),
        (w.length : ℝ) ≤ c * Real.logb 2 (2 / ε) ∧
          omega ^ j • htWord w ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
          ‖R - omega ^ j • htWord w‖ ≤ ε

end

end QAlgLib.FLAGGED
