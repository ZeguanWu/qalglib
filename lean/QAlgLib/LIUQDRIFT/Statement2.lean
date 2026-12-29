import QAlgLib.LIUQDRIFT.Statement
import QAlgLib.COUNT.Defs
import QAlgLib.BOOLORCL.Statement
import QAlgLib.CTMODEL.Statement
import QAlgLib.MATCONC.Statement

/-!
# LIUQDRIFT, part 2: Liu et al. Lemma 5, similarity flattening (statement)

Item `LIUQDRIFT` (`items/LIUQDRIFT/ITEM.md`), part 2. This file defines and states; it proves
nothing. The block notation (`label`, `blk`) comes from part 1 (`Statement.lean`, frozen).

## Source (formulas checked on rendered pages, 2026-12-09)

`Liu26`: Liu et al., arXiv:2610.18589v1, Lemma 5 with Eqs. (11)–(12) (p. 7); proof App. B1 (p. 15).
PDF page = printed page. Logarithms are natural and `‖·‖` is the operator norm (p. 3).

* **Setting** (pp. 2–3, 7). `N = 2^n`; `b` is a power of two with `b ≤ N` and `D = N/b`; the
  `b × b` blocks `A_IJ` are consecutive (as in part 1). `F = H^{⊗n}`, and `S_σ = diag(σ)` for a sign
  vector `σ ∈ {±1}^N`.
* **Lemma 5** (p. 7). Let `H ∈ ℂ^{N×N}` be Hermitian with `tr H = 0`. For independent, uniformly
  random sign vectors `σ, τ ∈ {±1}^N`, set `P = F S_τ F S_σ F` (11). Then `P` is a real orthogonal
  matrix and `e^{iPHPᵀ} = P e^{iH} Pᵀ`. For every `δ ∈ (0, 1/2)`, with probability at least `1 − δ`
  over `σ, τ`, `max_{I,J∈[D]} ‖(PHPᵀ)_IJ‖ ≤ (C_A‖H‖/√D) log(N/δ)` (12), where `C_A > 0` is an
  absolute constant. Moreover, `P` and `Pᵀ` each have an exact Clifford+T implementation with
  `O(√N)` `T` gates.
* **Proof** (App. B1, p. 15). The algebra from `Pᵀ = P⁻¹`; the circuits from `F` (Clifford gates
  only) and Lemma 1 (p. 3) for the two sign layers; Eq. (12) from Fact 1 (Hanson–Wright) for the
  diagonal part and Fact 3 (decoupling) with Fact 2 (matrix Rademacher series) for the off-diagonal
  part.

## Modeling choices (reading choices R10–R14 in `ITEM.md`)

* **Sizes** (R10). As in part 1 (R3), Eq. (12) is stated for operators on `r + m` qubits:
  `N = 2^{r+m}`, `D = 2^r`, `b = 2^m`, and the `(I, J)` block is `blk`. The algebra and the circuits
  do not involve blocks and are stated for every number `n` of qubits.
* **`F`, `S_σ` and `P`** (R11). `F` is item COUNT's `walsh n`, the operator of a Hadamard gate on every
  wire, with entries `N^{−1/2}(−1)^{x·y}` (item BLOCKFLAT's `walsh_apply`). A sign vector is a map
  `σ : Qubits n → ℝ` whose values are all `1` or `−1` (`IsSignVector`); `S_σ` is item BOOLORCL's
  diagonal sign oracle of `σ` (`signLayer`). `P = F S_τ F S_σ F` is `flatP σ τ`.
* **The algebra** (R12). "`P` is real orthogonal": `P` is the complex form of a real matrix `Q` with
  `Qᵀ Q = 1`. `e^{iX}` is item QDRIFT's `expI X 1`. Both claims are stated for every pair of sign
  vectors, which is what the proof shows; random sign vectors take only such values.
* **The randomness** (R13). `σ` and `τ` live on any probability space whose sample space is a
  `Type` (as in part 1, Lemma 6). The `2N` signs `σ_x` and `τ_x` together are one family of
  independent Rademacher variables (item MATCONC's `IsRademacherFamily` of `Sum.elim σ τ`): this is
  "independent, uniformly random sign vectors". The event of (12) is
  `∀ I J, ‖blk (P H Pᵀ) I J‖ ≤ (C_A‖H‖/√D) log(N/δ)`, with `P` built from the signs at the sample
  point. `C_A > 0` is chosen before everything else.
* **The circuits** (R14). "An exact Clifford+T implementation with `O(√N)` `T` gates": one constant
  `C`, chosen before everything else, such that for every `n` and every pair of sign vectors, `P` and
  `Pᵀ` each have an exact implementation (item CTMODEL's `HasExactImpl`: a Clifford+T program with
  clean ancillas, returned jointly) whose T-count is at most `C√N`. The number of ancillas is not
  bounded, since Lemma 5 does not state it.
-/

namespace QAlgLib.LIUQDRIFT

open MeasureTheory ProbabilityTheory Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- A **sign vector** `σ ∈ {±1}^N` (`Liu26` p. 7): every value is `1` or `−1`. -/
def IsSignVector {n : ℕ} (σ : Qubits n → ℝ) : Prop :=
  ∀ x, σ x = 1 ∨ σ x = -1

/-- **`S_σ = diag(σ)`** (`Liu26` p. 7): item BOOLORCL's diagonal sign oracle of `σ`. -/
def signLayer {n : ℕ} (σ : Qubits n → ℝ) : Op n :=
  BOOLORCL.signOracle fun x => (σ x : ℂ)

/-- **Eq. (11)**: `P = F S_τ F S_σ F`, with `F = H^{⊗n}` item COUNT's `walsh n`. -/
def flatP {n : ℕ} (σ τ : Qubits n → ℝ) : Op n :=
  COUNT.walsh n * signLayer τ * COUNT.walsh n * signLayer σ * COUNT.walsh n

/-- **Lemma 5, first sentence** (`Liu26` p. 7): for a Hermitian `H` with `tr H = 0` and sign vectors
`σ, τ`, `P = F S_τ F S_σ F` is a real orthogonal matrix and `e^{iPHPᵀ} = P e^{iH} Pᵀ`. -/
def Lemma5Algebra : Prop :=
  ∀ (n : ℕ) (H : Op n), H.IsHermitian → H.trace = 0 →
    ∀ σ τ : Qubits n → ℝ, IsSignVector σ → IsSignVector τ →
      (∃ Q : Matrix (Qubits n) (Qubits n) ℝ, Qᵀ * Q = 1 ∧ flatP σ τ = Q.map (↑)) ∧
        QDRIFT.expI (flatP σ τ * H * (flatP σ τ)ᵀ) 1 = flatP σ τ * QDRIFT.expI H 1 * (flatP σ τ)ᵀ

/-- **Lemma 5, Eq. (12)** (`Liu26` p. 7): there is an absolute constant `C_A > 0` such that for every
Hermitian `H` on `r + m` qubits with `tr H = 0` and every `δ ∈ (0, 1/2)`, if the `2N` signs of `σ` and
`τ` are independent Rademacher variables, then with probability at least `1 − δ`, every block of
`PHPᵀ` has norm at most `(C_A‖H‖/√D) log(N/δ)`, where `N = 2^{r+m}` and `D = 2^r`. -/
def Lemma5BlockBound : Prop :=
  ∃ CA : ℝ, 0 < CA ∧
    ∀ (r m : ℕ) (H : Op (r + m)), H.IsHermitian → H.trace = 0 →
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (σ τ : Qubits (r + m) → Ω → ℝ), MATCONC.IsRademacherFamily μ (Sum.elim σ τ) →
          1 - δ ≤ μ.real {ω | ∀ I J : Qubits r,
            ‖blk (flatP (fun x => σ x ω) (fun x => τ x ω) * H *
                (flatP (fun x => σ x ω) (fun x => τ x ω))ᵀ) I J‖ ≤
              CA * ‖H‖ / Real.sqrt (2 ^ r) * Real.log (2 ^ (r + m) / δ)}

/-- **Lemma 5, last sentence** (`Liu26` p. 7): there is a constant `C` such that for every `n` and all
sign vectors `σ, τ`, `P` and `Pᵀ` each have an exact Clifford+T implementation with at most `C√N`
`T` gates (`N = 2^n`). -/
def Lemma5Circuits : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (σ τ : Qubits n → ℝ), IsSignVector σ → IsSignVector τ →
    (∃ ℓ a : ℕ, (ℓ : ℝ) ≤ C * Real.sqrt (2 ^ n) ∧ CTMODEL.HasExactImpl (flatP σ τ) ℓ a) ∧
      (∃ ℓ a : ℕ, (ℓ : ℝ) ≤ C * Real.sqrt (2 ^ n) ∧ CTMODEL.HasExactImpl (flatP σ τ)ᵀ ℓ a)

/-- **The target, part 2**: Lemma 5 of `Liu26`. -/
structure StatementPart2 : Prop where
  algebra : Lemma5Algebra
  blockBound : Lemma5BlockBound
  circuits : Lemma5Circuits

end

end QAlgLib.LIUQDRIFT
