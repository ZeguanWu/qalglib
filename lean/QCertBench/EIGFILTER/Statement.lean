import QCertBench.BLOCKENC.Model
import QCertBench.QSVT.Statement
import QCertBench.ADIABATIC.Statement

/-!
# EIGFILTER: eigenstate filtering by a minimax polynomial (statement)

Item `EIGFILTER` (`items/EIGFILTER/ITEM.md`), library block `eigfilter`, used by the families AQLSA and
QSVT. This file states; it proves nothing. `QCertBench.EIGFILTER.Main` states
`statement : Statement`, which step 3 proves.

## Source

L. Lin, Y. Tong, *Optimal polynomial based quantum eigenstate filtering with application to solving
quantum linear systems*, Quantum 4, 361 (2020), arXiv:1910.14596**v4** (library source `LT20`, registry
key `arxiv:1910.14596`): §3 (pp. 7–8), Appendix A (p. 26), Appendix E (pp. 30–32). Formulas checked
against rendered PDF pages on 2026-11-07.

* **The polynomial** (§3, p. 7): "We use the following `2ℓ`-degree polynomial
  `R_ℓ(x; Δ) = T_ℓ(−1 + 2(x² − Δ²)/(1 − Δ²)) / T_ℓ(−1 + 2(−Δ²)/(1 − Δ²))`, where `T_ℓ(x)` is the `ℓ`-th
  Chebyshev polynomial of the first kind." `𝒟_δ = [−1, −δ] ∪ [δ, 1]` (§2, p. 6).
* **Lemma 2** (p. 8). "(i) `R_ℓ(x; Δ)` solves the minimax problem
  `minimize_{p(x) ∈ ℙ_{2ℓ}[x], p(0) = 1} max_{x ∈ 𝒟_Δ} |p(x)|`.
  (ii) `|R_ℓ(x; Δ)| ≤ 2e^{−√2 ℓΔ}` for all `x ∈ 𝒟_Δ` and `0 < Δ ≤ 1/√12`. Also `R_ℓ(0; Δ) = 1`.
  (iii) `|R_ℓ(x; Δ)| ≤ 1` for all `|x| ≤ 1`."
* **Appendix E** (p. 30): "`Q_ℓ(x; Δ) = T_ℓ(−1 + 2(x² − Δ²)/(1 − Δ²))`, then `R_ℓ(x; Δ) = Q_ℓ(x; Δ)/Q_ℓ(0; Δ)`.
  Here `T_ℓ(x)` is the `ℓ`-th Chebyshev polynomial of the first kind and `0 < Δ < 1`."
  **Lemma 12** (p. 31): "For any `p(x) ∈ ℙ_{2ℓ}[x]` satisfying `|p(x)| ≤ 1` for all `x ∈ 𝒟_Δ`, where
  `𝒟_Δ = [−1, −Δ] ∪ [Δ, 1]`, `|Q_ℓ(x; Δ)| ≥ |p(x)|` for all `x ∉ 𝒟_Δ`." With its proof, and the
  derivation of Lemma 2 (i) after it.
  **Lemma 13** (p. 32): "Let `T_ℓ(x)` be the `ℓ`-th Chebyshev polynomial, then
  `T_ℓ(1 + δ) ≥ ½e^{ℓ√δ}` for `0 ≤ δ ≤ 3 − 2√2`." With its proof, and the proofs of (ii) and (iii).
* **The filter bound** (§3, p. 8): `H̃ = (H − λI)/(α + |λ|)`, "The gap separating 0 from other
  eigenvalues of `H̃` is lower bounded by `Δ̃ = Δ/2α` … Together with the fact that `‖H̃‖ ≤ 1`, we find
  that the spectrum of `H̃` is contained in `𝒟_Δ̃ ∪ {0}`. … we can always set `Δ̃ = 1/√12` … Because of
  (ii) of Lemma 2, we have `‖R_ℓ(H̃, Δ̃) − P_λ‖ ≤ 2e^{−√2ℓΔ̃}`."
* **Theorem 3** (Eigenstate filtering, p. 8): "Let `H` be a Hermitian matrix and `U_H` is an
  `(α, m, 0)`-block-encoding of `H`. If `λ` is an eigenvalue of `H` that is separated from the rest of
  the spectrum by a gap `Δ`, then we can construct a `(1, m + 2, ε)`-block-encoding of `P_λ`, by
  `O((α/Δ) log(1/ε))` applications of (controlled-) `U_H` and `U_H†`, and `O((mα/Δ) log(1/ε))` other
  primitive quantum gates." `P_λ` is "the projection operator into the `λ`-eigenspace of `H`" (p. 7).
* **Theorem 1′** (p. 6), used by the proof: definite-parity polynomial eigenvalue transformation with
  one more ancilla, "proved directly from [34, Theorem 2 and Corollary 11]" (GSLW, STOC version). Here it
  is item `QSVT`'s Corollary 18 and Lemma 19 with item `QSPREAL`'s Corollary 10.
* **Appendix A** (p. 26), used by the proof: the circuit of Figure A1 (`Q`, `R_{−θ}`, controlled `U_A`,
  `Q†`) "gives an `(α + |c|, m + 1, 0)`-block-encoding of `e^{−iθ}(A + cI)`", `θ = arg(c)`.

## Where the statement differs from the print (each point is a reading choice in `ITEM.md`)

* **`ε ∈ (0, 1/2]`** in Theorem 3, the regime of `O(log(1/ε))`.
* **The gate count is excluded** (rule 5): "`O((mα/Δ) log(1/ε))` other primitive quantum gates" rests
  on Theorem 1′'s gate count, which LT20 takes from [34] (GSLW's `O((a + 1)d)`, itself cited to
  [HLZ+17], issue QEVT-3); at `m = 0` it would also claim `O(0)`. In its place the statement bounds the
  number of instructions of the circuit, in which each `C_ΠNOT` box is one instruction.
* **`Δ > 2α`.** Then no eigenvalue other than `λ` exists (all lie in `[−α, α]`), and the source's
  `Δ̃ = Δ/(2α) > 1` is outside Lemma 2. The statement covers every `Δ > 0`.

## Model (each point is a reading choice in `ITEM.md`)

* **Polynomials** are Mathlib's `ℝ[X]`; `T_ℓ` is `Polynomial.Chebyshev.T ℝ ℓ`. `ℙ_{2ℓ}[x]` is the real
  polynomials with `natDegree ≤ 2ℓ`. "Solves the minimax problem" is: `R_ℓ` is in `ℙ_{2ℓ}[x]` with
  `R_ℓ(0) = 1`, and `max_{𝒟_Δ} |R_ℓ| ≤ max_{𝒟_Δ} |p|` for every such `p`, written with a bound `M`.
* **Matrices.** `H` is a complex matrix, Hermitian (`Matrix.IsHermitian`); `‖·‖` is the L2 operator norm.
  "`λ` is an eigenvalue" is `λ ∈ ADIABATIC.realSpectrum H`; "separated from the rest of the spectrum by
  a gap `Δ`" is `Δ ≤ |μ − λ|` for every other eigenvalue `μ`. `P_λ` is `eigProj H λ`, item `ADIABATIC`'s
  spectral projection of the band `[λ, λ]`. `R_ℓ(H̃)` is `Polynomial.aeval H̃ R_ℓ`.
* **Encodings** are item `BLOCKENC`'s `IsBlockEncoding` on item `CIRCUIT`'s registers: `H : Op s`,
  `U_H : Op (m + s)` with its `m` ancillas first. The output acts on `1 + (1 + m) + s` qubits: the
  ancilla of Theorem 1′, then the ancilla of Figure A1, then `U_H`'s `m` ancillas, then the system, so
  it is a `(1, 1 + (1 + m), ε)`-block-encoding: the printed `m + 2`, with the order in the type.
* **The circuit** is a `CIRCUIT` circuit over the alphabet `Sym m s`: `U_H`, `U_H†` and their controlled
  versions (what Theorem 3 grants, "(controlled-) `U_H` and `U_H†`"), the gate `C_ΠNOT` of GSLW
  Definition 2 for `Π = |0⟩⟨0|^{⊗(1+m)} ⊗ I` (`QSVT.cNot`), CIRCUIT's one-qubit elementary gates, and
  `e^{−iφσ_z}` (`QSPCHAR.phase (−φ)`, as in item `QSVT`). It is chosen from `m, s, α, λ, Δ, ε` before
  `H` and `U_H`. Queries are the instructions with a symbol `U_H`, `U_H†`, controlled `U_H` or
  controlled `U_H†`; the counts are `Circuit.count` and `Circuit.size` of the same list.
* **Big-O** is `∃ K`, chosen before everything else.

Auto-approved 2026-11-07 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.EIGFILTER

open Matrix Polynomial QCertBench.CIRCUIT QCertBench.BLOCKENC
open QCertBench.ADIABATIC (realSpectrum bandProjection)
open QCertBench.QSPCHAR (IsEvenPoly)
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ### The polynomial -/

/-- `𝒟_δ = [−1, −δ] ∪ [δ, 1]` (LT20 §2, p. 6). -/
def setD (δ : ℝ) : Set ℝ :=
  Set.Icc (-1) (-δ) ∪ Set.Icc δ 1

/-- The inner polynomial `−1 + 2(x² − Δ²)/(1 − Δ²)`. -/
def argPoly (Δ : ℝ) : ℝ[X] :=
  -1 + C (2 / (1 - Δ ^ 2)) * (X ^ 2 - C (Δ ^ 2))

/-- `Q_ℓ(x; Δ) = T_ℓ(−1 + 2(x² − Δ²)/(1 − Δ²))` (LT20 App. E, p. 30). -/
def Qpoly (ℓ : ℕ) (Δ : ℝ) : ℝ[X] :=
  (Chebyshev.T ℝ ℓ).comp (argPoly Δ)

/-- `R_ℓ(x; Δ) = T_ℓ(−1 + 2(x² − Δ²)/(1 − Δ²)) / T_ℓ(−1 + 2(−Δ²)/(1 − Δ²))` (LT20 §3, p. 7). -/
def Rpoly (ℓ : ℕ) (Δ : ℝ) : ℝ[X] :=
  C ((Chebyshev.T ℝ ℓ).eval (-1 + 2 * (-Δ ^ 2) / (1 - Δ ^ 2)))⁻¹ * Qpoly ℓ Δ

/-! ### Lemmas 2, 12, 13 -/

/-- **LT20 §3, p. 7**: `R_ℓ(·; Δ)` is a polynomial of degree `2ℓ` ("the following `2ℓ`-degree
polynomial") and even ("the fact that `R_ℓ(x; Δ̃)` is even", p. 8), for `0 < Δ < 1`. -/
def Shape : Prop :=
  ∀ (ℓ : ℕ) (Δ : ℝ), 0 < Δ → Δ < 1 → (Rpoly ℓ Δ).natDegree = 2 * ℓ ∧ IsEvenPoly (Rpoly ℓ Δ)

/-- **LT20 Lemma 2 (i)**: for `0 < Δ < 1`, `R_ℓ(x; Δ)` solves
`minimize_{p ∈ ℙ_{2ℓ}[x], p(0) = 1} max_{x ∈ 𝒟_Δ} |p(x)|`: it is in `ℙ_{2ℓ}[x]`, `R_ℓ(0) = 1`, and for every
`p ∈ ℙ_{2ℓ}[x]` with `p(0) = 1`, every bound `M` of `|p|` on `𝒟_Δ` bounds `|R_ℓ|` on `𝒟_Δ`. -/
def Lemma2i : Prop :=
  ∀ (ℓ : ℕ) (Δ : ℝ), 0 < Δ → Δ < 1 →
    (Rpoly ℓ Δ).natDegree ≤ 2 * ℓ ∧ (Rpoly ℓ Δ).eval 0 = 1 ∧
    ∀ p : ℝ[X], p.natDegree ≤ 2 * ℓ → p.eval 0 = 1 →
      ∀ M : ℝ, (∀ x ∈ setD Δ, |p.eval x| ≤ M) → ∀ x ∈ setD Δ, |(Rpoly ℓ Δ).eval x| ≤ M

/-- **LT20 Lemma 2 (ii)**: `|R_ℓ(x; Δ)| ≤ 2e^{−√2ℓΔ}` for all `x ∈ 𝒟_Δ` and `0 < Δ ≤ 1/√12`. Also
`R_ℓ(0; Δ) = 1`. -/
def Lemma2ii : Prop :=
  ∀ (ℓ : ℕ) (Δ : ℝ), 0 < Δ → Δ ≤ 1 / √12 →
    (∀ x ∈ setD Δ, |(Rpoly ℓ Δ).eval x| ≤ 2 * Real.exp (-(√2 * ℓ * Δ))) ∧ (Rpoly ℓ Δ).eval 0 = 1

/-- **LT20 Lemma 2 (iii)**: `|R_ℓ(x; Δ)| ≤ 1` for all `|x| ≤ 1`, for `0 < Δ < 1`. -/
def Lemma2iii : Prop :=
  ∀ (ℓ : ℕ) (Δ : ℝ), 0 < Δ → Δ < 1 → ∀ x : ℝ, |x| ≤ 1 → |(Rpoly ℓ Δ).eval x| ≤ 1

/-- **LT20 Lemma 12**: for `0 < Δ < 1` and every `p ∈ ℙ_{2ℓ}[x]` with `|p(x)| ≤ 1` on `𝒟_Δ`,
`|Q_ℓ(x; Δ)| ≥ |p(x)|` for all `x ∉ 𝒟_Δ`. -/
def Lemma12 : Prop :=
  ∀ (ℓ : ℕ) (Δ : ℝ), 0 < Δ → Δ < 1 → ∀ p : ℝ[X], p.natDegree ≤ 2 * ℓ →
    (∀ x ∈ setD Δ, |p.eval x| ≤ 1) → ∀ x : ℝ, x ∉ setD Δ → |p.eval x| ≤ |(Qpoly ℓ Δ).eval x|

/-- **LT20 Lemma 13**: `T_ℓ(1 + δ) ≥ ½e^{ℓ√δ}` for `0 ≤ δ ≤ 3 − 2√2`. -/
def Lemma13 : Prop :=
  ∀ (ℓ : ℕ) (δ : ℝ), 0 ≤ δ → δ ≤ 3 - 2 * √2 →
    1 / 2 * Real.exp (ℓ * √δ) ≤ (Chebyshev.T ℝ ℓ).eval (1 + δ)

/-! ### The eigenprojection and the filter bound -/

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `P_λ`, "the projection operator into the `λ`-eigenspace of `H`" (LT20 §3, p. 7): item `ADIABATIC`'s
orthogonal projection onto the spectral subspace of the band `[λ, λ] = {λ}`, which is the
`λ`-eigenspace. -/
def eigProj (H : Matrix ι ι ℂ) (lam : ℝ) : Matrix ι ι ℂ :=
  bandProjection H lam lam

/-- `H̃ = (H − λI)/(α + |λ|)` (LT20 §3, p. 8). -/
def shifted (H : Matrix ι ι ℂ) (α lam : ℝ) : Matrix ι ι ℂ :=
  (((α + |lam|)⁻¹ : ℝ) : ℂ) • (H - (lam : ℂ) • 1)

end Matrices

/-- **LT20 §3, p. 8, the filter bound** `‖R_ℓ(H̃, Δ̃) − P_λ‖ ≤ 2e^{−√2ℓΔ̃}`: for a Hermitian `H` with
`‖H‖ ≤ α`, an eigenvalue `λ` separated from the rest of the spectrum by a gap `Δ`, and every
`Δ̃ ∈ (0, 1/√12]` with `Δ̃ ≤ Δ/(2α)` (both the source's `Δ̃ = Δ/2α` and its "we can always set
`Δ̃ = 1/√12`"). -/
def FilterBound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (α lam Δ Δt : ℝ) (ℓ : ℕ),
    H.IsHermitian → 0 < α → ‖H‖ ≤ α → lam ∈ realSpectrum H →
    (∀ μ ∈ realSpectrum H, μ ≠ lam → Δ ≤ |μ - lam|) →
    0 < Δt → Δt ≤ Δ / (2 * α) → Δt ≤ 1 / √12 →
    ‖aeval (shifted H α lam) (Rpoly ℓ Δt) - eigProj H lam‖ ≤ 2 * Real.exp (-(√2 * ℓ * Δt))

/-! ### The circuit model of Theorem 3 -/

/-- The gate symbols of Theorem 3's circuits, by the number of qubits they act on: `U_H` on `m + s`
qubits, `U_H†`, controlled `U_H` and controlled `U_H†` (control first), the gate `C_ΠNOT` of GSLW
Definition 2 for `Π = |0⟩⟨0|^{⊗(1+m)} ⊗ I` on `1 + ((1 + m) + s)` qubits (target first), CIRCUIT's
one-qubit elementary gates, and `e^{−iφσ_z}`. -/
inductive Sym (m s : ℕ) : ℕ → Type
  /-- The oracle `U_H`. -/
  | U : Sym m s (m + s)
  /-- `U_H†`. -/
  | Udag : Sym m s (m + s)
  /-- Controlled `U_H`, `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U_H`. -/
  | cU : Sym m s (1 + (m + s))
  /-- Controlled `U_H†`. -/
  | cUdag : Sym m s (1 + (m + s))
  /-- `C_ΠNOT` for `Π = |0⟩⟨0|^{⊗(1+m)} ⊗ I`. -/
  | cPi : Sym m s (1 + ((1 + m) + s))
  /-- A one-qubit elementary gate of item `CIRCUIT`. -/
  | gate (g : Gate 1) : Sym m s 1
  /-- `e^{−iφσ_z}`. -/
  | rz (φ : ℝ) : Sym m s 1

/-- The matrices of the symbols when the oracle is `U`: `U`, `U†`, `CIRCUIT.controlled U`,
`CIRCUIT.controlled U†`, `QSVT.cNot (BLOCKENC.zeroProj (1 + m) s)`, `Gate.mat g`, and
`QSPCHAR.phase (−φ)`. -/
def Sym.mat {m s : ℕ} (U : Op (m + s)) : ∀ k, Sym m s k → Op k
  | _, .U => U
  | _, .Udag => Uᴴ
  | _, .cU => controlled U
  | _, .cUdag => controlled Uᴴ
  | _, .cPi => QSVT.cNot (zeroProj (1 + m) s)
  | _, .gate g => g.mat
  | _, .rz φ => op1 (QSPCHAR.phase (-φ))

/-- The number of queries: instructions with the symbol `U_H`, `U_H†`, controlled `U_H` or controlled
`U_H†`. -/
def queries {m s n : ℕ} (C : Circuit (Sym m s) n) : ℕ :=
  Circuit.count (fun _ g => match g with
    | .U => true | .Udag => true | .cU => true | .cUdag => true | _ => false) C

/-! ### Theorem 3 -/

/-- **LT20 Theorem 3 (eigenstate filtering)**, for `ε ∈ (0, 1/2]` and without the gate count (rule 5).
There is a constant `K` such that for all `m, s`, `α > 0`, `λ`, `Δ > 0`, `ε ∈ (0, 1/2]` there is a circuit
on `1 + (1 + m) + s` qubits with at most `K(α/Δ) log(1/ε)` queries and at most `K(α/Δ) log(1/ε)`
instructions in all, such that for every Hermitian `H` on `s` qubits, every `(α, m, 0)`-block-encoding
`U_H` of `H`, and `λ` an eigenvalue of `H` separated from the rest of the spectrum by a gap `Δ`, its
operator is a `(1, 1 + (1 + m), ε)`-block-encoding of `P_λ`. -/
def Theorem3 : Prop :=
  ∃ K : ℝ, ∀ (m s : ℕ) (α lam Δ ε : ℝ), 0 < α → 0 < Δ → 0 < ε → ε ≤ 1 / 2 →
    ∃ C : Circuit (Sym m s) (1 + (1 + m) + s),
      (queries C : ℝ) ≤ K * (α / Δ) * Real.log (1 / ε) ∧
      (Circuit.size C : ℝ) ≤ K * (α / Δ) * Real.log (1 / ε) ∧
      ∀ (H : Op s) (U : Op (m + s)), H.IsHermitian → IsBlockEncoding α m 0 H U →
        lam ∈ realSpectrum H → (∀ μ ∈ realSpectrum H, μ ≠ lam → Δ ≤ |μ - lam|) →
          IsBlockEncoding 1 (1 + (1 + m)) ε (eigProj H lam) (Circuit.eval (Sym.mat U) C)

/-! ### The statement -/

/-- The statement of item `EIGFILTER`: the shape of `R_ℓ`, Lemma 2 (i)–(iii), Lemmas 12 and 13, the filter
bound of §3, and Theorem 3. -/
def Statement : Prop :=
  Shape ∧ Lemma2i ∧ Lemma2ii ∧ Lemma2iii ∧ Lemma12 ∧ Lemma13 ∧ FilterBound ∧ Theorem3

end

end QCertBench.EIGFILTER
