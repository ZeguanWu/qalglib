import QAlgLib.BLOCKENC.Model

/-!
# HALMOSDIL: the Julia–Halmos unitary dilation of a contraction (statement)

Item `HALMOSDIL` (`items/HALMOSDIL/ITEM.md`), library block `halmosdil` (library version
2026-12-06-2, wave 12), family `USYN`. This file defines the dilation and states what the sources
prove about it; it proves nothing. Every definition below is part of the frozen statement. Blocks
`blockdil` (Yuan–Zhang–Zi) and `liuselect` (Liu et al.) use the dilation on qubit registers, so it
is also stated there, in item `BLOCKENC`'s model of block encodings.

## Sources (formulas checked on rendered pages on 2026-12-07 and 2026-12-08)

* P. Yuan, S. Zhang, W. Zi, arXiv:2608.17846v2 (registry key `arxiv:2608.17846`, library label
  `YZZ26`):
  * p. 2, Notation: the operator norm `‖A‖ := max_{‖x‖₂=1} ‖Ax‖₂`; p. 2, "a power-of-two block
    size `b`", and p. 3, Eq. (12): `b = 2^k` with `1 ≤ k ≤ n`.
  * §IV, p. 5, for a contraction `C ∈ ℂ^{b×b}` (the paper's `C_{IJ}`):
    the Julia–Halmos dilation `Hal(C) = [[C, (I − CC†)^{1/2}], [(I − C†C)^{1/2}, −C†]]` (43);
    "In particular, `Hal(C)` is a block encoding of `C`, i.e.,
    `(⟨0| ⊗ I_b) Hal(C) (|0⟩ ⊗ I_b) = C`" (44);
    for a singular value decomposition `C = LΣR†`,
    `C(I − C†C)^{1/2} = LΣ(I − Σ²)^{1/2}R† = (I − CC†)^{1/2}C` (45)–(46);
    "direct block multiplication gives" `Hal(C) Hal(C)† = Hal(C)† Hal(C) = I_{2b}` (47).
  * p. 5, Eqs. (53)–(55) (proof of Lemma IV.1): `Hal(C)` maps `|0⟩_f|y⟩_Y` to
    `|0⟩_f C|y⟩_Y + |1⟩_f (I − C†C)^{1/2}|y⟩_Y`, the one-qubit flag `f` before the `k`-qubit
    register `Y` (`b = 2^k`, Eq. (12)).
* D. Liu, S. Zhu, W. A. de Jong, D. Fang, D. Williams-Young, C. Yang, arXiv:2610.18589v1
  (`arxiv:2610.18589`, `Liu26`):
  * p. 2: the block size `b` is "chosen as a power of two with `b ≤ N`".
  * p. 3: `‖·‖` is the operator norm; Definition 2: a unitary `U_A` on `a + n` qubits is an
    `(α, a, η)`-block encoding of `A ∈ ℂ^{N×N}` if `‖A − α(⟨0^a| ⊗ I)U_A(|0^a⟩ ⊗ I)‖ ≤ η`.
  * §IV C, p. 8: since `‖K_{IJ}‖ ≤ g`, "each block admits an exact `(g, 1, 0)`-block encoding";
    Lemma 7 (p. 8) has `g > 0`.
  * App. C1, proof of Lemma 7, p. 16: the register `T` holds the position within a `b × b` block
    and has `log₂ b` qubits; for `‖A‖ ≤ 1` the Halmos dilation
    `V = [[A, √(I − AA†)], [√(I − A†A), −A†]]` "is a unitary on `F, T`, with the block rows and
    columns indexed by the flag"; `V|0⟩_F|ψ⟩_T = |0⟩_F A|ψ⟩_T + |1⟩_F √(I − A†A)|ψ⟩_T`; there
    `A = K_{IJ}/g`, and for padding `A = 0` and `V = X_F ⊗ I_T`.
* The block's (T) also says: if `C` is Hermitian, `Hal(C)` is Hermitian and unitary. Neither
  source states it, and no proof in them uses that a dilation is Hermitian, so it is not claimed
  here (reading choice R7; recorded for the library write-back).

## Model (each point is a reading choice listed in `items/HALMOSDIL/ITEM.md`)

* **Matrices and norm.** `C ∈ ℂ^{b×b}` is a complex matrix over any finite index type `ι`
  (`b = |ι|`). The sources take `b` a power of two: `b = 2^k` with `1 ≤ k ≤ n` in YZZ26
  (Eq. (12)), a power of two `b ≤ N` in Liu26 (p. 2; the register `T` has `log₂ b` qubits,
  p. 16). YZZ26's proof, Eqs. (45)–(47), does not use it, and the block writes `C ∈ ℂ^{b×b}`.
  The qubit claims keep `b = 2^k`, for every `k` (`k = 0` included, as in Liu26). `‖C‖` is
  Mathlib's L2 operator norm (`open scoped Matrix.Norms.L2Operator`), the sources' operator norm,
  and `C` is a contraction when `‖C‖ ≤ 1`. Every claim on a general matrix assumes `‖C‖ ≤ 1`
  (`‖K‖ ≤ g` in `ScaledBlockEncoding`), also where its proof does not need it: the sources define
  the dilation only for contractions.
* **The square roots.** `(I − CC†)^{1/2}` is `cfc Real.sqrt (1 - C * Cᴴ)`, Mathlib's continuous
  functional calculus of the Hermitian matrix `I − CC†` (the square root of items `TRACEDIST` and
  `FIDELITY`); likewise `(I − C†C)^{1/2}` and `(I − Σ²)^{1/2}`. For a contraction, `I − CC†` is
  positive semidefinite, and this is its unique positive semidefinite square root, Mathlib's
  `CFC.sqrt` (`Sanity.lean`).
* **The dilation** `hal C` is Mathlib's block matrix `fromBlocks` indexed by `ι ⊕ ι`: the first
  summand is the half where the flag is `0`, the second the half where it is `1` (Liu26: "the
  block rows and columns indexed by the flag"). `|0⟩ ⊗ I_b` is the `(ι ⊕ ι) × ι` matrix `[I; 0]`
  (`zeroTensorId`), so `(⟨0| ⊗ I_b) M (|0⟩ ⊗ I_b)` is `(zeroTensorId ι)ᴴ * M * zeroTensorId ι`.
* **On qubits.** For `b = 2^k`, `halOp C` is the same matrix on item `CIRCUIT`'s register of
  `1 + k` qubits, the flag on the first wire (YZZ26's `Hal(C)_{fY}`, Liu26's `F, T`): its entry at
  the labels `x, y` is the entry of `hal C` in the blocks named by the flags of `x` and `y`, at the
  labels of the last `k` wires (`flagSplit`, a bijection, `Sanity.lean`). Block encodings are item
  `BLOCKENC`'s: `block U` is `(⟨0| ⊗ I) U (|0⟩ ⊗ I)` with the ancilla on the first wire, and
  `IsBlockEncoding α a ε A U` is GSLW Definition 43, the same as Liu26's Definition 2. States,
  `act`, `ket`, `tensor` (`|u⟩ ⊗ |v⟩`, first register first), `op1` and `pauliXMat` are item
  `CIRCUIT`'s.

## Claims

* Any finite index type: `Unitarity` (YZZ26 Eq. (47)), `Corner` (Eq. (44)), `Intertwining`
  (Eqs. (45)–(46), with the printed middle term).
* On `1 + k` qubits: `QubitBlockEncoding` (YZZ26: `Hal(C)` "is a block encoding of `C`"; Liu26:
  "a unitary on `F, T`"), `ScaledBlockEncoding` (Liu26 p. 8, exact `(g, 1, 0)`),
  `FlagZeroAction` (Liu26 p. 16; YZZ26 Eqs. (53)–(55)), `Padding` (Liu26 p. 16, `Hal(0) = X ⊗ I`).

Not claimed: the block's Hermitian case (above; R7); the uses of the dilation in YZZ26's SELECT
(Eq. (48), Lemma IV.1: block `blockdil`) and in Liu26's select oracles and rounded dilations
(Lemmas 7, 9, 11: block `liuselect`).
-/

namespace QAlgLib.HALMOSDIL

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section

/-! ## The dilation -/

/-- **The Julia–Halmos dilation** (YZZ26 Eq. (43); Liu26 p. 16, "the Halmos dilation") of a
square matrix `C`: `Hal(C) = [[C, (I − CC†)^{1/2}], [(I − C†C)^{1/2}, −C†]]`, with the block rows
and columns indexed by the flag (`Sum.inl`: flag `0`; `Sum.inr`: flag `1`) and the square roots
`cfc Real.sqrt`. -/
def hal {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks C (cfc Real.sqrt (1 - C * Cᴴ)) (cfc Real.sqrt (1 - Cᴴ * C)) (-Cᴴ)

/-- `|0⟩ ⊗ I_b` in the block layout of `hal`: the `(ι ⊕ ι) × ι` matrix `[I; 0]`, which puts a
vector `ψ` in the half where the flag is `0`. -/
def zeroTensorId (ι : Type*) [DecidableEq ι] : Matrix (ι ⊕ ι) ι ℂ :=
  fromRows 1 0

/-- A label of a `(1 + k)`-qubit register as a label of `ℂ^b ⊕ ℂ^b`, `b = 2^k`: the flag (the
first wire) names the block, `0` the first and `1` the second, and the last `k` wires are the
label inside the block. -/
def flagSplit {k : ℕ} (x : Qubits (1 + k)) : Qubits k ⊕ Qubits k :=
  if x (Fin.castAdd k 0) = 0 then Sum.inl (fun j => x (Fin.natAdd 1 j))
  else Sum.inr (fun j => x (Fin.natAdd 1 j))

/-- **The dilation on qubits**: `Hal(C)` for `C` on `k` qubits (`b = 2^k`) as an operator on
`1 + k` qubits, the flag on the first wire (YZZ26's `Hal(C)_{fY}`; Liu26's `V` on `F, T`). Its
entry at `x, y` is the entry of `hal C` at `flagSplit x, flagSplit y`. -/
def halOp {k : ℕ} (C : Op k) : Op (1 + k) :=
  (hal C).submatrix flagSplit flagSplit

/-! ## The claims for any finite index type -/

/-- **YZZ26 Eq. (47)**: for a contraction `C ∈ ℂ^{b×b}`,
`Hal(C) Hal(C)† = Hal(C)† Hal(C) = I_{2b}`. -/
def Unitarity : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℂ), ‖C‖ ≤ 1 →
    hal C * (hal C)ᴴ = 1 ∧ (hal C)ᴴ * hal C = 1

/-- **YZZ26 Eq. (44)**: for a contraction `C ∈ ℂ^{b×b}`, `(⟨0| ⊗ I_b) Hal(C) (|0⟩ ⊗ I_b) = C`. -/
def Corner : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℂ), ‖C‖ ≤ 1 →
    (zeroTensorId ι)ᴴ * hal C * zeroTensorId ι = C

/-- **YZZ26 Eqs. (45)–(46)**, the intertwining identity: for a contraction `C ∈ ℂ^{b×b}`,
`C(I − C†C)^{1/2} = (I − CC†)^{1/2}C`; and for every singular value decomposition `C = LΣR†`
(`L`, `R` unitary, `Σ = diag(σ)` with `σ ≥ 0`), both sides equal `LΣ(I − Σ²)^{1/2}R†`. -/
def Intertwining : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℂ), ‖C‖ ≤ 1 →
    C * cfc Real.sqrt (1 - Cᴴ * C) = cfc Real.sqrt (1 - C * Cᴴ) * C ∧
    ∀ (L R : Matrix ι ι ℂ) (σ : ι → ℝ),
      let D : Matrix ι ι ℂ := diagonal fun j => (σ j : ℂ)
      L ∈ unitaryGroup ι ℂ → R ∈ unitaryGroup ι ℂ → (∀ j, 0 ≤ σ j) → C = L * D * Rᴴ →
      C * cfc Real.sqrt (1 - Cᴴ * C) = L * D * cfc Real.sqrt (1 - D ^ 2) * Rᴴ ∧
        L * D * cfc Real.sqrt (1 - D ^ 2) * Rᴴ = cfc Real.sqrt (1 - C * Cᴴ) * C

/-! ## On qubits, for blocks `blockdil` and `liuselect` -/

/-- **The block encoding** (YZZ26 p. 5: `Hal(C)` "is a block encoding of `C`, i.e., (44)";
Liu26 p. 16: the dilation "is a unitary on `F, T`"): for a contraction `C` on `k` qubits,
`halOp C` is unitary on `1 + k` qubits, its block `(⟨0| ⊗ I) Hal(C) (|0⟩ ⊗ I)` is `C`, and it is
an exact `(1, 1, 0)`-block encoding of `C` (`BLOCKENC.IsBlockEncoding`). -/
def QubitBlockEncoding : Prop :=
  ∀ (k : ℕ) (C : Op k), ‖C‖ ≤ 1 →
    halOp C ∈ unitaryGroup (Qubits (1 + k)) ℂ ∧ BLOCKENC.block (halOp C) = C ∧
      BLOCKENC.IsBlockEncoding 1 1 0 C (halOp C)

/-- **Liu26 p. 8** ("each block admits an exact `(g, 1, 0)`-block encoding"), with the dilation
of `K/g` (Liu26 p. 16, `A = K_{IJ}/g`): for `g > 0` and `‖K‖ ≤ g` on `k` qubits,
`Hal(K/g)` is an exact `(g, 1, 0)`-block encoding of `K`. -/
def ScaledBlockEncoding : Prop :=
  ∀ (k : ℕ) (K : Op k) (g : ℝ), 0 < g → ‖K‖ ≤ g →
    BLOCKENC.IsBlockEncoding g 1 0 K (halOp ((g : ℂ)⁻¹ • K))

/-- **Liu26 p. 16** (`V|0⟩_F|ψ⟩_T = |0⟩_F A|ψ⟩_T + |1⟩_F √(I − A†A)|ψ⟩_T`; YZZ26 Eqs. (53)–(55)
for `ψ = |y⟩`): for a contraction `C` on `k` qubits and every state `ψ` of them,
`Hal(C)(|0⟩ ⊗ ψ) = |0⟩ ⊗ Cψ + |1⟩ ⊗ (I − C†C)^{1/2}ψ`. -/
def FlagZeroAction : Prop :=
  ∀ (k : ℕ) (C : Op k), ‖C‖ ≤ 1 → ∀ ψ : State k,
    act (halOp C) (tensor (ket ![0]) ψ) =
      tensor (ket ![0]) (act C ψ) + tensor (ket ![1]) (act (cfc Real.sqrt (1 - Cᴴ * C)) ψ)

/-- **Liu26 p. 16** (for padding, `A = 0` and `V = X_F ⊗ I_T`): `Hal(0) = X ⊗ I` on `1 + k`
qubits, the bit flip `X` on the flag (in item `CIRCUIT`'s form, as in its `controlled`). -/
def Padding : Prop :=
  ∀ k : ℕ, halOp (0 : Op k) =
    reindex (Fin.appendEquiv 1 k) (Fin.appendEquiv 1 k) (op1 pauliXMat ⊗ₖ (1 : Op k))

/-- The statement of item `HALMOSDIL`. -/
def Statement : Prop :=
  Unitarity ∧ Corner ∧ Intertwining ∧ QubitBlockEncoding ∧ ScaledBlockEncoding ∧
    FlagZeroAction ∧ Padding

end

end QAlgLib.HALMOSDIL
