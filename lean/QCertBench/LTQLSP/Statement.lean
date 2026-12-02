import QCertBench.ADIABATIC.Statement
import QCertBench.QLSP.Model
import QCertBench.BLOCKENC.Model
import QCertBench.DENSITY.Model
import QCertBench.AA.Query

/-!
# LTQLSP: QLSP by time-optimal AQC and eigenstate filtering, Lin–Tong Theorem 8 (statement, `part`)

Item `LTQLSP` (`items/LTQLSP/ITEM.md`), library block `ltqlsp`, a target of the family AQLSA, which
uses `eigfilter`, `adiabatic`, `dysonsim` and `qlsp`. This file defines and states; it proves nothing.
`QCertBench.LTQLSP.Main` proves `statement : Statement`.

## Source

L. Lin, Y. Tong, *Optimal polynomial based quantum eigenstate filtering with application to solving
quantum linear systems*, Quantum 4, 361 (2020), arXiv:1910.14596**v4** (library source `LT20`, registry
key `arxiv:1910.14596`), §4 (pp. 10–14) with Appendices A, C, D (pp. 26, 28–30). Formulas checked against
rendered PDF pages on 2026-11-07.

* **(2)–(3)** (p. 10): "`O_{A,1}|j, l⟩ = |j, ν(j, l)⟩`, `O_{A,2}|j, k, z⟩ = |j, k, A_{jk} ⊕ z⟩`", "`O_B|0⟩ = |b⟩`".
  "We assume the singular values of `A` are contained in `[1/κ, 1]` for some `κ > 1`. … when `A` is Hermitian
  its eigenvalues are contained in `𝒟_{1/κ} = [−1, −1/κ] ∪ [1/κ, 1]`."
* **(4)** (p. 10): "`H₁ = (0, AQ_b; Q_bA, 0) = |0⟩⟨1| ⊗ AQ_b + |1⟩⟨0| ⊗ Q_bA`, where `Q_b = I − |b⟩⟨b|`. … we can
  construct a `(d, n + 4, 0)`-block-encoding of `H₁`".
* p. 11: "the 0-eigenspace, i.e. the null space, of `H₁` is spanned by `|0⟩|x⟩ = (x, 0)ᵀ`, where `|x⟩` is the
  solution, i.e. `A|x⟩ ∝ |b⟩`, and `|1⟩|b⟩ = (0, b)ᵀ` … The rest of the spectrum is separated from 0 by a gap
  of `1/κ` [5, 56]."
* **(5)–(7)** (p. 11), for `A` "Hermitian positive-definite": "`H₀ = (0, Q_b; Q_b, 0) = σ_x ⊗ Q_b`",
  "`H(f) = (1 − f)H₀ + fH₁`", "The null space of `H(f)` is two-dimensional", "the gap between 0 and other
  eigenvalues for all `f` is lower bounded by `Δ_*(f) = 1 − f + f/κ`. (6) A proof can be found in [5]."
  "`((1 − f)I + fA)|x(f)⟩ ∝ |b⟩`. (7) We can then see that the null space of `H(f)` is spanned by
  `|x̃(f)⟩ = |0⟩|x(f)⟩` and `|1⟩|b⟩`."
* **§4.2** (p. 12): "`(1/T) i∂_s|ψ_T(s)⟩ = H(f(s))|ψ_T(s)⟩`, `|ψ_T(0)⟩ = |0⟩|b⟩`", "`(⟨1|⟨b|)|ψ_T(s)⟩ = 0`, for
  all `s ∈ [0, 1]`". **(12)** (p. 13): "For `1 < p < 2`, AQC(p) adopts the schedule
  `f(s) = κ/(κ − 1)[1 − (1 + s(κ^{p−1} − 1))^{1/(1−p)}]`." App. C (p. 30): "We choose `p = 1.5` and by
  [5, Theorem 1] we have `T = O(κ)`."
* **§4.3** (p. 13): "`|x̃₀⟩ = γ₀|0⟩|x⟩ + γ₁|1⟩|b⟩ + |⊥⟩` (13) with `|γ₀| = Ω(1)` … To make `|γ₀| = Ω(1)` we only
  need to run AQC(p) to constant precision … Therefore the time complexity of AQC(p) is `O(κ)`." "run the
  eigenstate filtering algorithm … to precision `ε` to obtain `R_ℓ(H₁/d; 1/(dκ))|x̃₀⟩` … we measure the first
  qubit. Upon getting an outcome 0, the outcome state will just be `|0⟩|x⟩ + O(ε)` … Thus the total success
  probability is `Ω(1)`. Each single application of eigenstate filtering applies `U_{H₁}` … for
  `O(dκ log(1/ε))` times."
* **Theorem 8** (p. 14): "`A` is a `d`-sparse matrix whose singular values are in `[1/κ, 1]` and can be queried
  through oracles `O_{A,1}` and `O_{A,2}` in (2), and `|b⟩` is given by an oracle `O_B` in (3). Then
  `|x⟩ ∝ A⁻¹|b⟩` can be obtained with fidelity `1 − ε`, succeeding with probability `Ω(1)` with ancilla qubits
  measurement outcome indicating success, using 1. `O(dκ(log(dκ)/log log(dκ) + log(1/ε)))` queries to
  `O_{A,1}, O_{A,2}`, and `O_B`, 2. `O(dκ(n log(1/ε) + (n + log(dκ)) log(dκ)/log log(dκ)))` other primitive gates,
  3. `O(n + log(dκ))` qubits." p. 3: fidelity is `|⟨φ|ψ⟩|`, not squared.
* **Remark 9** (p. 14): "although in the theorem we assumed `A` is a sparse matrix, we have only used this fact
  to build its block-encoding. Given the block-encoding of a matrix `A` that is not necessarily sparse, the
  above procedure can still be carried out directly."
* **Appendix A** (p. 26): Figure A1; "`S_b = O_B S₀ O_B†` … `Q_b = (S_b + I)/2`. Therefore we can use the
  technique illustrated in Fig. A1 to construct a `(1, 1, 0)`-block-encoding of `Q_b`. Here `|q⟩ = |+⟩`";
  "`H₁ = (I, 0; 0, Q_b)(0, A; A, 0)(I, 0; 0, Q_b)`" and the product of encodings [GSLW Lemma 30].

## What is stated (each point is a reading choice in `ITEM.md`; the scope is `part`)

`Statement := H1Spectral ∧ PathSpectral ∧ AQC ∧ QbEnc ∧ H1Enc ∧ FilterStage ∧ Compose`.
* `H1Spectral`: (4) and p. 11 for every Hermitian `A` with eigenvalues in `𝒟_{1/κ}` (`QLSP.IsQLSPMatrix`).
* `PathSpectral`: (5)–(7) and the gap (6) for `A` positive definite with eigenvalues in `[1/κ, 1]`, `f ∈ [0, 1]`.
  (6) is cited to [5]; its short proof is supplied here (rule 4).
* `AQC`: the exact AQC(p) evolution at `p = 3/2` (App. C's choice): `ψ_T(s) ⊥ |1⟩|b⟩` for all `s`, and
  `1 − |⟨0, x|ψ_T(1)⟩|² ≤ (Cκ/T)²`, so constant overlap in time `T = O(κ)` ([5, Theorem 1], cited; proved here
  through item `ADIABATIC`'s JRS07 Theorem 3).
* `QbEnc`, `H1Enc`: Appendix A, the `(1, 1, 0)`-encoding of `Q_b` and the `(α, m + 2, 0)`-encoding of `H₁` from
  an `(α, m, 0)`-encoding `U_A` of `A` and `O_B`, with exact call counts.
* `FilterStage`: §4.3, filtering with `U_{H₁}` and measuring the ancillas and the first qubit, for every input
  state with `|γ₀| ≥ γ`.
* `Compose`: the AQC state at time `T ≥ Cκ` followed by `FilterStage`: fidelity `1 − ε` with probability at
  least a constant, using `O(ακ log(1/ε))` queries.

**Not stated** (issues in `ITEM.md`): the gate-based implementation of the AQC (App. C; LW18 Corollary 4,
which item `DYSONSIM` does not cover), hence Theorem 8's `dκ log(dκ)/log log(dκ)` query term and its qubit
count; every gate count (item 2); LT20's sparse-oracle model (2) (block-encoding access by Remark 9 instead);
the AQC for indefinite and non-Hermitian `A` (App. D, the gap of (A6) cited to [56]); (8)–(11) and App. F (not
used by Theorem 8); the eigenvalue pairing on p. 11 (not used).

## Model (each point is a reading choice in `ITEM.md`)

* **Registers.** `CIRCUIT`'s. The system of `H₁` is `1 + n` qubits: first the qubit of the block structure,
  then the `n` qubits of `A`. Encodings put their ancillas first (`BLOCKENC`). `kron` and `ketbra` are item
  `DENSITY`'s; `σ₊ = |0⟩⟨1|`, `σ₋ = |1⟩⟨0|`.
* **`A` and `b`.** `IsQLSPMatrix κ A` (item `QLSP`): `κ ≥ 1`, `A` Hermitian, eigenvalues in `𝒟_{1/κ}`.
  "Positive-definite" adds eigenvalues in `[1/κ, 1]` (`IsPDQLSPMatrix`). `‖b‖ = 1`. The solution is
  `QLSP.solState A b = A⁻¹b/‖A⁻¹b‖`. `κ > 1` where the schedule (12) needs it (its factor `κ/(κ − 1)`).
* **Access (Remark 9).** Two black boxes in the query model of item `AA`: `U_A`, any `(α, m, 0)`-block-encoding
  of `A` (`BLOCKENC`), with inverse and controlled calls (Theorem 3's "(controlled-) `U_H` and `U_H†`" and
  Figure A1's controlled `U_A`); and `O_B` with `IsStatePrep b O_B` of item `QLSP` without garbage register
  (`g = 0`: `O_B|0⟩ = |b⟩` up to a phase), with inverse calls (`S_b = O_B S₀ O_B†`) and no controlled calls.
  Queries count every call of either box (`Program.queries`).
* **The AQC.** The propagator is item `ADIABATIC`'s `IsPropagator T 1 (H ∘ f)`: `U(0) = 1`,
  `U'(s) = −iT H(f(s)) U(s)` on `[0, 1]`, any solution. `T` is the AQC time.
* **Success.** One run of the program from `|0^k⟩|x̃₀⟩`, then the `k` ancillas and the first system qubit are
  measured. Outcome `0` has probability at least `p`, and leaves `|0^k⟩|0⟩|x̃⟩` with `‖x̃‖ = 1` and
  `|⟨x|x̃⟩| ≥ 1 − ε` (`Outputs`). `Ω(1)` is an explicit constant (`γ²/4`; in `Compose`, `c` chosen first).
* **Big-O** is `∃ C K c`, chosen before everything else; programs are chosen from the public data
  `m, n, α, κ, γ, ε` before `A`, `b`, the boxes, the input state and the propagator.

Auto-approved 2026-11-07 (AGENTS.md §3 step 2), owner check pending. Scope `part` agreed with the coordinating
session on 2026-11-07 (Option A).
-/

namespace QCertBench.LTQLSP

open Matrix Set QCertBench.CIRCUIT QCertBench.Query QCertBench.BLOCKENC QCertBench.StatePrep
open QCertBench.QLSP (IsQLSPMatrix solState)
open QCertBench.ADIABATIC (realSpectrum IsPropagator)
open QCertBench.DENSITY (kron ketbra)

noncomputable section

variable {n : ℕ}

/-! ## The Hamiltonians, (4)–(7) -/

/-- `Q_b = I − |b⟩⟨b|`. -/
def Qb (b : State n) : Op n :=
  1 - ketbra b

/-- `σ₊ = |0⟩⟨1|` on one qubit. -/
def sigmaPlus : Op 1 :=
  op1 !![0, 1; 0, 0]

/-- `σ₋ = |1⟩⟨0|` on one qubit. -/
def sigmaMinus : Op 1 :=
  op1 !![0, 0; 1, 0]

/-- **(5)** `H₀ = σ_x ⊗ Q_b`. -/
def H0 (b : State n) : Op (1 + n) :=
  kron (op1 pauliXMat) (Qb b)

/-- **(4)** `H₁ = |0⟩⟨1| ⊗ AQ_b + |1⟩⟨0| ⊗ Q_bA`. -/
def H1 (A : Op n) (b : State n) : Op (1 + n) :=
  kron sigmaPlus (A * Qb b) + kron sigmaMinus (Qb b * A)

/-- `H(f) = (1 − f)H₀ + fH₁` (p. 11). -/
def Hf (A : Op n) (b : State n) (f : ℝ) : Op (1 + n) :=
  ((1 - f : ℝ) : ℂ) • H0 b + (f : ℂ) • H1 A b

/-- `(1 − f)I + fA`, the matrix of (7). -/
def Af (A : Op n) (f : ℝ) : Op n :=
  ((1 - f : ℝ) : ℂ) • 1 + (f : ℂ) • A

/-- **(6)** `Δ_*(f) = 1 − f + f/κ`. -/
def gapLB (κ f : ℝ) : ℝ :=
  1 - f + f / κ

/-- **(12)** the AQC(p) schedule `f(s) = κ/(κ − 1)[1 − (1 + s(κ^{p−1} − 1))^{1/(1−p)}]` (real powers). -/
def schedule (p κ s : ℝ) : ℝ :=
  κ / (κ - 1) * (1 - (1 + s * (κ ^ (p - 1) - 1)) ^ (1 / (1 - p)))

/-- §4: `A` Hermitian positive definite with eigenvalues in `[1/κ, 1]`: the QLSP promise and the spectrum in
`[1/κ, 1]`. -/
def IsPDQLSPMatrix (κ : ℝ) (A : Op n) : Prop :=
  IsQLSPMatrix κ A ∧ spectrum ℝ A ⊆ Icc κ⁻¹ 1

/-! ## Access: the two black boxes (Remark 9) -/

/-- The black boxes: `U_A`, a block-encoding of `A`, and `O_B`, the preparation of `|b⟩`. -/
inductive Box
  /-- `U_A`. -/
  | UA
  /-- `O_B`. -/
  | OB
  deriving DecidableEq

/-- `U_A` acts on `m + n` qubits (its `m` ancillas first), `O_B` on `n`. -/
def size (m n : ℕ) : Box → ℕ
  | .UA => m + n
  | .OB => n

/-- `U_A`: inverse and controlled calls; `O_B`: inverse calls only. -/
def access : Box → Access
  | .UA => ⟨true, true⟩
  | .OB => ⟨true, false⟩

/-- The boxes' unitaries. -/
def boxes {m n : ℕ} (UA : Op (m + n)) (OB : Op n) : ∀ i, Op (size m n i)
  | .UA => UA
  | .OB => OB

/-- The calls of the encoding of `Q_b`: `O_B` once and `O_B†` once. -/
def qbCalls : Box → Call → ℕ
  | .OB, .fwd => 1
  | .OB, .inv => 1
  | _, _ => 0

/-- The calls of the encoding of `H₁`: `U_A` once, `O_B` twice, `O_B†` twice. -/
def h1Calls : Box → Call → ℕ
  | .UA, .fwd => 1
  | .OB, .fwd => 2
  | .OB, .inv => 2
  | _, _ => 0

/-! ## Success -/

/-- The wires measured at the end: the `k` ancillas and the first system qubit. -/
def flagWires (k n : ℕ) : Fin (k + 1) ↪ Fin (k + (1 + n)) :=
  ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩

/-- **Theorem 8's success**: measuring the `k` ancillas and the first system qubit of `φ` gives the outcome
`0` with probability at least `p`, and leaves `|0^k⟩|0⟩|x̃⟩` with `‖x̃‖ = 1` and fidelity `|⟨x|x̃⟩| ≥ 1 − ε`. -/
def Outputs {k : ℕ} (φ : State (k + (1 + n))) (x : State n) (p ε : ℝ) : Prop :=
  p ≤ prob (measProj (flagWires k n)) φ 0 ∧
    ∃ xt : State n, ‖xt‖ = 1 ∧
      post (measProj (flagWires k n)) φ 0 = tensor (ket 0) (tensor (ket 0) xt) ∧
      1 - ε ≤ ‖inner ℂ x xt‖

/-! ## The claims -/

/-- **(4) and p. 11**, for every Hermitian `A` with eigenvalues in `𝒟_{1/κ}` and unit `b`: `H₁` is Hermitian,
its null space is spanned by `|0⟩|x⟩` and `|1⟩|b⟩` and is two-dimensional, and every other eigenvalue `μ` has
`|μ| ≥ 1/κ`. -/
def H1Spectral : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (A : Op n) (b : State n), IsQLSPMatrix κ A → ‖b‖ = 1 →
    (H1 A b).IsHermitian ∧
    LinearMap.ker (act (H1 A b) : State (1 + n) →ₗ[ℂ] State (1 + n)) =
      Submodule.span ℂ {tensor (ket 0) (solState A b), tensor (ket 1) b} ∧
    Module.finrank ℂ (LinearMap.ker (act (H1 A b) : State (1 + n) →ₗ[ℂ] State (1 + n))) = 2 ∧
    ∀ μ ∈ realSpectrum (H1 A b), μ ≠ 0 → κ⁻¹ ≤ |μ|

/-- **(5)–(7) and (6)**, for `A` positive definite with eigenvalues in `[1/κ, 1]`, unit `b` and `f ∈ [0, 1]`:
`H(f)` is Hermitian, its null space is spanned by `|0⟩((1 − f)I + fA)⁻¹|b⟩` and `|1⟩|b⟩` and is
two-dimensional, and every other eigenvalue `μ` has `|μ| ≥ Δ_*(f) = 1 − f + f/κ`. -/
def PathSpectral : Prop :=
  ∀ (n : ℕ) (κ f : ℝ) (A : Op n) (b : State n), IsPDQLSPMatrix κ A → ‖b‖ = 1 → f ∈ Icc (0 : ℝ) 1 →
    (Hf A b f).IsHermitian ∧
    LinearMap.ker (act (Hf A b f) : State (1 + n) →ₗ[ℂ] State (1 + n)) =
      Submodule.span ℂ {tensor (ket 0) (act (Af A f)⁻¹ b), tensor (ket 1) b} ∧
    Module.finrank ℂ (LinearMap.ker (act (Hf A b f) : State (1 + n) →ₗ[ℂ] State (1 + n))) = 2 ∧
    ∀ μ ∈ realSpectrum (Hf A b f), μ ≠ 0 → gapLB κ f ≤ |μ|

/-- **§4.2 and [5, Theorem 1] at `p = 3/2`**: there is a constant `C`, chosen first, such that for `κ > 1`,
positive definite `A` with eigenvalues in `[1/κ, 1]`, unit `b`, every AQC time `T > 0` and every propagator
`U` of `(1/T) i∂_s U = H(f(s)) U` on `[0, 1]` with the schedule (12): `ψ_T(s) = U(s)|0⟩|b⟩` is a unit vector
orthogonal to `|1⟩|b⟩` for every `s ∈ [0, 1]`, and `1 − |⟨0, x|ψ_T(1)⟩|² ≤ (Cκ/T)²`. -/
def AQC : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (κ T : ℝ) (A : Op n) (b : State n), 1 < κ → 0 < T →
    IsPDQLSPMatrix κ A → ‖b‖ = 1 →
    ∀ U : ℝ → Op (1 + n), IsPropagator T 1 (fun s => Hf A b (schedule (3 / 2) κ s)) U →
      (∀ s ∈ Icc (0 : ℝ) 1, ‖act (U s) (tensor (ket 0) b)‖ = 1 ∧
        inner ℂ (tensor (ket 1) b) (act (U s) (tensor (ket 0) b)) = 0) ∧
      1 - ‖inner ℂ (tensor (ket 0) (solState A b)) (act (U 1) (tensor (ket 0) b))‖ ^ 2 ≤
        (C * κ / T) ^ 2

/-- **Appendix A, `Q_b`**: a program on `1 + n` qubits that calls `O_B` once and `O_B†` once and nothing else
is a `(1, 1, 0)`-block-encoding of `Q_b` whenever `O_B` prepares the unit vector `b`. -/
def QbEnc : Prop :=
  ∀ m n : ℕ, ∃ P : Program Box (size m n) access (1 + n),
    (∀ i c, P.calls i c = qbCalls i c) ∧
    ∀ (UA : Op (m + n)) (b : State n) (OB : Op n), ‖b‖ = 1 → IsStatePrep (g := 0) b OB →
      IsBlockEncoding 1 1 0 (Qb b) (P.eval (boxes UA OB))

/-- **Appendix A, `H₁`**: a program on `(m + 2) + (1 + n)` qubits that calls `U_A` once, `O_B` twice and `O_B†`
twice and nothing else is an `(α, m + 2, 0)`-block-encoding of `H₁` whenever `U_A` is an `(α, m, 0)`-block-encoding
of `A` and `O_B` prepares the unit vector `b`. -/
def H1Enc : Prop :=
  ∀ m n : ℕ, ∃ P : Program Box (size m n) access ((m + 2) + (1 + n)),
    (∀ i c, P.calls i c = h1Calls i c) ∧
    ∀ (α : ℝ) (A : Op n) (UA : Op (m + n)) (b : State n) (OB : Op n),
      IsBlockEncoding α m 0 A UA → ‖b‖ = 1 → IsStatePrep (g := 0) b OB →
      IsBlockEncoding α (m + 2) 0 (H1 A b) (P.eval (boxes UA OB))

/-- **§4.3, the filtering stage**: there is a `K`, chosen first, such that for all `m, n`, `α > 0`, `κ ≥ 1`,
`γ ∈ (0, 1]` and `ε ∈ (0, 1]` there is a program on `k + (1 + n)` qubits, `k ≤ m + 4`, with at most
`Kακ log(2/(γε))` queries, such that for every Hermitian `A` with eigenvalues in `𝒟_{1/κ}`, unit `b`, every
`(α, m, 0)`-block-encoding `U_A` of `A`, every `O_B` preparing `b`, and every unit input `|x̃₀⟩` with
`|⟨0, x|x̃₀⟩| ≥ γ`, one run from `|0^k⟩|x̃₀⟩` gives the outcome `0` with probability at least `γ²/4` and leaves
`|0^k⟩|0⟩|x̃⟩` with `|⟨x|x̃⟩| ≥ 1 − ε`. -/
def FilterStage : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (m n : ℕ) (α κ γ ε : ℝ), 0 < α → 1 ≤ κ → 0 < γ → γ ≤ 1 → 0 < ε → ε ≤ 1 →
    ∃ k : ℕ, k ≤ m + 4 ∧ ∃ P : Program Box (size m n) access (k + (1 + n)),
      (P.queries : ℝ) ≤ K * (α * κ) * Real.log (2 / (γ * ε)) ∧
      ∀ (A : Op n) (UA : Op (m + n)) (b : State n) (OB : Op n),
        IsQLSPMatrix κ A → ‖b‖ = 1 → IsBlockEncoding α m 0 A UA → IsStatePrep (g := 0) b OB →
        ∀ x0 : State (1 + n), ‖x0‖ = 1 → γ ≤ ‖inner ℂ (tensor (ket 0) (solState A b)) x0‖ →
          Outputs (P.run (boxes UA OB) (tensor (ket 0) x0)) (solState A b) (γ ^ 2 / 4) ε

/-- **§4.3, Theorem 8 without the gate-based AQC**: there are `C, K, c > 0`, chosen first, such that for all
`m, n`, `α > 0`, `κ > 1` and `ε ∈ (0, 1/2]` there is a program on `k + (1 + n)` qubits, `k ≤ m + 4`, with at
most `Kακ log(1/ε)` queries, such that for every positive definite `A` with eigenvalues in `[1/κ, 1]`, unit
`b`, `(α, m, 0)`-block-encoding `U_A` of `A`, `O_B` preparing `b`, AQC time `T ≥ Cκ` and propagator `U` of the
AQC(3/2) evolution, the program run on `|0^k⟩ψ_T(1)` gives the outcome `0` with probability at least `c` and
leaves `|0^k⟩|0⟩|x̃⟩` with `|⟨x|x̃⟩| ≥ 1 − ε`. -/
def Compose : Prop :=
  ∃ C K c : ℝ, 0 < C ∧ 0 < K ∧ 0 < c ∧
    ∀ (m n : ℕ) (α κ ε : ℝ), 0 < α → 1 < κ → 0 < ε → ε ≤ 1 / 2 →
    ∃ k : ℕ, k ≤ m + 4 ∧ ∃ P : Program Box (size m n) access (k + (1 + n)),
      (P.queries : ℝ) ≤ K * (α * κ) * Real.log (1 / ε) ∧
      ∀ (A : Op n) (UA : Op (m + n)) (b : State n) (OB : Op n),
        IsPDQLSPMatrix κ A → ‖b‖ = 1 → IsBlockEncoding α m 0 A UA → IsStatePrep (g := 0) b OB →
        ∀ (T : ℝ) (U : ℝ → Op (1 + n)), C * κ ≤ T →
          IsPropagator T 1 (fun s => Hf A b (schedule (3 / 2) κ s)) U →
          Outputs (P.run (boxes UA OB) (tensor (ket 0) (act (U 1) (tensor (ket 0) b))))
            (solState A b) c ε

/-- The statement of item `LTQLSP` (`part` of Lin–Tong Theorem 8). -/
def Statement : Prop :=
  H1Spectral ∧ PathSpectral ∧ AQC ∧ QbEnc ∧ H1Enc ∧ FilterStage ∧ Compose

end

end QCertBench.LTQLSP
