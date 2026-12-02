import QCertBench.QSP.Statement
import QCertBench.AA.Query

/-!
# GQSP: generalized quantum signal processing (statement)

Item `GQSP` (`items/GQSP/ITEM.md`), library block `gqsp` (family QSP, its second target). This file
defines and states; it proves nothing. `QCertBench.GQSP.Main` proves `statement : Statement`.

## Source

D. Motlagh, N. Wiebe, *Generalized quantum signal processing*, arXiv:2308.01501v2 (library source
`MW23`, registry key `arxiv:2308.01501`), §III, pp. 3–7: Eqs. (5)–(7), Fig. 2, **Theorem 3** with
its proof, **Theorem 4**, **Corollary 5**. Checked on the rendered pages (2026-11-10).

* **Eq. (5)** (p. 3): "the signal operator is a 0-controlled application of `U`":
  `A = (|0⟩⟨0| ⊗ U) + (|1⟩⟨1| ⊗ I) = [[U, 0], [0, I]]`.
* **Eq. (6)** (p. 3): `R(θ, φ, λ) = [[e^{i(λ+φ)} cos(θ), e^{iφ} sin(θ)], [e^{iλ} sin(θ), −cos(θ)]] ⊗ I`;
  "we only need to specify a single `λ` since we can absorb the other instances into the instance
  of `φ` before them".
* **Fig. 2** (p. 4): `R(θ_0, φ_0, λ)`, then `U` controlled on `|0⟩` (open circle) and
  `R(θ_1, φ_1, 0)`, …, `U` and `R(θ_d, φ_d, 0)`, the ancilla on the top wire.
* **Theorem 3** (p. 4): "`∀d ∈ ℕ, ∃θ⃗, φ⃗ ∈ ℝ^{d+1}, λ ∈ ℝ` s.t.:
  `(∏_{j=1}^d R(θ_j, φ_j, 0)A) R(θ_0, φ_0, λ) = [[P(U), ·], [Q(U), ·]]` (7) `⟺`
  1. `P, Q ∈ ℂ[x]` and `deg(P), deg(Q) ≤ d`. 2. `∀x ∈ 𝕋, |P(x)|² + |Q(x)|² = 1`."
  The proof's forward direction: "for all `{θ_j}` and `{φ_j}` and `d` both of the claimed
  restrictions are met", with (9): the new factor `R(θ, φ, 0)A` multiplies on the left.
* **Theorem 4** (p. 6): `∀P ∈ ℂ[x]`: `∀x ∈ 𝕋, |P(x)|² ≤ 1` (29) `⟺`
  `∃Q ∈ ℂ[x] s.t. deg(P) = deg(Q) ∧ ∀x ∈ 𝕋, |P(x)|² + |Q(x)|² = 1` (30). Its "⟹" with
  `deg(P) = deg(Q)` is false as printed (`P = x` forces `Q = 0`): item `FEJERRIESZ`,
  `QCertBench.FEJERRIESZ.Theorem4FwdAsPrinted` and issue FR-1.
* **Corollary 5** (p. 6): "`∀P ∈ ℂ[x]`, with `deg(P) = d` if: `∀x ∈ 𝕋, |P(x)|² ≤ 1` (31) Then
  `∃θ⃗, φ⃗ ∈ ℝ^{d+1}, ∃λ ∈ ℝ` such that: `[[P(U), ·], [·, ·]] = (∏_{j=1}^d R(θ_j, φ_j, 0)A) R(θ_0, φ_0, λ)`
  (32)."

## Statement (each point is a reading choice in `ITEM.md`)

* **The operators** are the printed ones: `rotR` is (6) without the `⊗ I`, `signalA` is (5),
  `gqspOp` is the product of (7) with `j = d` on the left (Fig. 2, (9)), all on `1 + k` qubits with
  the ancilla on the first wire (`QSP.anc A B` is `A ⊗ B`). `gqspOpGen` has a `λ_j` in every
  rotation, for the remark after (6).
* **"First block column `(P(U), Q(U))`"** is `FirstColumn`: `M(|0⟩|ψ⟩) = |0⟩P(U)|ψ⟩ + |1⟩Q(U)|ψ⟩`
  for every `ψ`. Corollary 5's `[[P(U), ·], [·, ·]]` is the top-left block,
  `QUBITIZATION.sig |0⟩ M = (⟨0| ⊗ I) M (|0⟩ ⊗ I)`.
* **Theorem 3** is read as `∀d P Q, (∃θ⃗ φ⃗ λ, (7) for every unitary U) ⟺ (1 ∧ 2)`; the angles come
  before `U`, and `U` ranges over the unitaries on `k` qubits for every `k`. The printed
  quantifiers put `∃θ⃗, φ⃗, λ` outside the `⟺` and leave `P, Q` unbound (`ITEM.md` R3).
  `Theorem3Fwd` is the forward direction as the proof states it: every choice of angles gives such
  a pair `(P, Q)`. Degrees are Mathlib's `natDegree` (`deg 0` is `0`).
* **`U` is a black box** of item `AA`'s query model on `k` qubits, granted only controlled access
  (MW23 "eschews the need to use `U†`"). `gqspProgram` is Fig. 2 as a program: each rotation in
  elementary gates of item `CIRCUIT`, and each `A` as `X (controlled U) X` on the ancilla, since
  `CIRCUIT`'s `controlled` is controlled on `|1⟩`. `Implements` says the program is the operator of
  (7); `Cost` counts its calls of the box, computed from the same program: `d` calls of
  controlled-`U` and no other access. No gate count is claimed (MW23 give none).
* **Theorem 4** is stated as its proof supports it (item `FEJERRIESZ`): (29) `⟺` some `Q` with
  `deg(Q) ≤ deg(P)` satisfies (30)'s identity (`Theorem4`), and with `deg(Q) = deg(P)` whenever
  `|P|² < 1` somewhere on `𝕋` (`Theorem4Exact`).
* **Corollary 5** as printed, with `deg(P) = d` read as `natDegree P = d`.

The unit circle `𝕋` is `{z : ℂ | ‖z‖ = 1}`.
-/

namespace QCertBench.GQSP

open Matrix Polynomial QCertBench.CIRCUIT QCertBench.Query

noncomputable section

/-! ## The operators (Eqs. (5)–(7)) -/

/-- **Eq. (6)** without the `⊗ I`:
`R(θ, φ, λ) = [[e^{i(λ+φ)} cos θ, e^{iφ} sin θ], [e^{iλ} sin θ, −cos θ]]`. -/
def rotR (θ φ lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (((lam + φ : ℝ) : ℂ) * Complex.I) * (Real.cos θ : ℂ),
      Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin θ : ℂ);
    Complex.exp ((lam : ℂ) * Complex.I) * (Real.sin θ : ℂ), -(Real.cos θ : ℂ)]

/-- **Eq. (5)**: `A = |0⟩⟨0| ⊗ U + |1⟩⟨1| ⊗ I`, the ancilla on the first wire. -/
def signalA {k : ℕ} (U : Op k) : Op (1 + k) :=
  QSP.anc !![1, 0; 0, 0] U + QSP.anc !![0, 0; 0, 1] 1

/-- **Eq. (7)**: `(∏_{j=1}^d R(θ_j, φ_j, 0) A) R(θ_0, φ_0, λ)`, with `j = d` on the left:
`R(θ_d, φ_d, 0) A ⋯ R(θ_1, φ_1, 0) A R(θ_0, φ_0, λ)` (Fig. 2; Eq. (9)). In the list, entry `j`
is the factor of index `d − j`. -/
def gqspOp {k d : ℕ} (U : Op k) (θ φ : Fin (d + 1) → ℝ) (lam : ℝ) : Op (1 + k) :=
  (List.ofFn fun j : Fin d =>
      QSP.anc (rotR (θ (Fin.rev j).succ) (φ (Fin.rev j).succ) 0) 1 * signalA U).prod *
    QSP.anc (rotR (θ 0) (φ 0) lam) 1

/-- The product of Eq. (7) with its own `λ_j` in every rotation (the remark after Eq. (6)). -/
def gqspOpGen {k d : ℕ} (U : Op k) (θ φ lam : Fin (d + 1) → ℝ) : Op (1 + k) :=
  (List.ofFn fun j : Fin d =>
      QSP.anc (rotR (θ (Fin.rev j).succ) (φ (Fin.rev j).succ) (lam (Fin.rev j).succ)) 1 *
        signalA U).prod *
    QSP.anc (rotR (θ 0) (φ 0) (lam 0)) 1

/-- "Absorb the other instances [of `λ`] into the instance of `φ` before them": `φ_j + λ_{j+1}`
for `j < d`, and `φ_d`. -/
def absorb {d : ℕ} (φ lam : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  fun j => φ j + if h : (j : ℕ) < d then lam ⟨(j : ℕ) + 1, by omega⟩ else 0

/-- `M` has first block column `(A, B)` (Eq. (7)'s `[[P(U), ·], [Q(U), ·]]`):
`M(|0⟩|ψ⟩) = |0⟩A|ψ⟩ + |1⟩B|ψ⟩` for every `ψ`. -/
def FirstColumn {k : ℕ} (M : Op (1 + k)) (A B : Op k) : Prop :=
  ∀ ψ : State k,
    act M (tensor (ket ![0]) ψ) = tensor (ket ![0]) (act A ψ) + tensor (ket ![1]) (act B ψ)

/-- Theorem 3's condition 2: `∀x ∈ 𝕋, |P(x)|² + |Q(x)|² = 1`. -/
def OnCircle (P Q : ℂ[X]) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1

/-- (29) and (31): `∀x ∈ 𝕋, |P(x)|² ≤ 1`. -/
def BoundedOnCircle (P : ℂ[X]) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 ≤ 1

/-! ## The program (Fig. 2) -/

/-- The access to the black box `U`: controlled `U` only, no inverse. -/
abbrev acc : Access :=
  ⟨false, true⟩

/-- Programs on `1 + k` qubits that may call the black box `U` on `k` qubits. -/
abbrev Prog (k : ℕ) : Type :=
  Program Unit (fun _ => k) (fun _ => acc) (1 + k)

/-- An elementary gate on the ancilla, the first wire. -/
def onAnc {k : ℕ} (g : Gate 1) : Instr (QSym Unit (fun _ => k) (fun _ => acc)) (1 + k) :=
  ⟨Sum.inl g, Fin.castAddEmb k⟩

/-- A call of controlled-`U` on all `1 + k` wires, control first. -/
def ctrlCall {k : ℕ} : Instr (QSym Unit (fun _ => k) (fun _ => acc)) (1 + k) :=
  ⟨Sum.inr ⟨(), BoxSym.ctrl rfl⟩, Function.Embedding.refl _⟩

/-- `R(θ, φ, λ)` on the ancilla in elementary gates, in time order:
`R(θ, φ, λ) = diag(e^{iφ}, 1) R_y(2θ) Z diag(e^{iλ}, 1)` with `diag(e^{iα}, 1) = X R_α X` and
`Z = R_π`. -/
def rotProg (k : ℕ) (θ φ lam : ℝ) : Prog k :=
  [onAnc Gate.X, onAnc (Gate.phase lam), onAnc Gate.X, onAnc (Gate.phase Real.pi),
    onAnc (Gate.Ry (2 * θ)), onAnc Gate.X, onAnc (Gate.phase φ), onAnc Gate.X]

/-- `A`, `U` controlled on `|0⟩`: `X`, controlled-`U`, `X` on the ancilla. -/
def signalProg (k : ℕ) : Prog k :=
  [onAnc Gate.X, ctrlCall, onAnc Gate.X]

/-- **Fig. 2** in time order: `R(θ_0, φ_0, λ)`, then `A` and `R(θ_j, φ_j, 0)` for `j = 1, …, d`. -/
def gqspProgram (k : ℕ) {d : ℕ} (θ φ : Fin (d + 1) → ℝ) (lam : ℝ) : Prog k :=
  rotProg k (θ 0) (φ 0) lam ++
    (List.finRange d).flatMap fun j => signalProg k ++ rotProg k (θ j.succ) (φ j.succ) 0

/-- The operator of a program when the box is `U`. -/
abbrev evalAt {k : ℕ} (U : Op k) (P : Prog k) : Op (1 + k) :=
  Program.eval (fun _ => U) P

/-! ## The claims -/

/-- **MW23 Theorem 3**: for every `d` and `P, Q ∈ ℂ[x]`, there are angles `θ⃗, φ⃗ ∈ ℝ^{d+1}` and
`λ ∈ ℝ`, chosen before `U`, such that (7) has first block column `(P(U), Q(U))` for every unitary
`U` (on `k` qubits, every `k`), if and only if `deg(P), deg(Q) ≤ d` and
`|P|² + |Q|² = 1` on `𝕋`. -/
def Theorem3 : Prop :=
  ∀ (d : ℕ) (P Q : ℂ[X]),
    (∃ (θ φ : Fin (d + 1) → ℝ) (lam : ℝ), ∀ (k : ℕ) (U : Op k), U ∈ unitaryGroup (Qubits k) ℂ →
        FirstColumn (gqspOp U θ φ lam) (aeval U P) (aeval U Q)) ↔
      P.natDegree ≤ d ∧ Q.natDegree ≤ d ∧ OnCircle P Q

/-- **Theorem 3, the forward direction as its proof states it**: "for all `{θ_j}` and `{φ_j}` and
`d` both of the claimed restrictions are met": every choice of angles gives a pair `(P, Q)` with
conditions 1 and 2 whose `(P(U), Q(U))` is (7)'s first block column for every unitary `U`. -/
def Theorem3Fwd : Prop :=
  ∀ (d : ℕ) (θ φ : Fin (d + 1) → ℝ) (lam : ℝ), ∃ P Q : ℂ[X],
    P.natDegree ≤ d ∧ Q.natDegree ≤ d ∧ OnCircle P Q ∧
      ∀ (k : ℕ) (U : Op k), U ∈ unitaryGroup (Qubits k) ℂ →
        FirstColumn (gqspOp U θ φ lam) (aeval U P) (aeval U Q)

/-- **The single `λ`** (p. 3, after Eq. (6)): a `λ_j` in every rotation gives the operator of (7)
with `φ_j + λ_{j+1}` in place of `φ_j` (`j < d`) and `λ_0` in place of `λ`, for every `U`. -/
def SingleLambda : Prop :=
  ∀ (k d : ℕ) (U : Op k) (θ φ lam : Fin (d + 1) → ℝ),
    gqspOpGen U θ φ lam = gqspOp U θ (absorb φ lam) (lam 0)

/-- **Fig. 2 as a program**: for every box value `U`, the program's operator is (7). -/
def Implements : Prop :=
  ∀ (k d : ℕ) (U : Op k) (θ φ : Fin (d + 1) → ℝ) (lam : ℝ),
    evalAt U (gqspProgram k θ φ lam) = gqspOp U θ φ lam

/-- **The cost**: the program makes `d` queries, all to controlled-`U`, and calls `U`, `U†` and
controlled-`U†` never; computed from the program. -/
def Cost : Prop :=
  ∀ (k d : ℕ) (θ φ : Fin (d + 1) → ℝ) (lam : ℝ),
    (gqspProgram k θ φ lam).queries = d ∧
    (gqspProgram k θ φ lam).calls () Call.ctrl = d ∧
    (gqspProgram k θ φ lam).calls () Call.fwd = 0 ∧
    (gqspProgram k θ φ lam).calls () Call.inv = 0 ∧
    (gqspProgram k θ φ lam).calls () Call.ctrlInv = 0

/-- **MW23 Theorem 4, as its proof supports it**: `|P|² ≤ 1` on `𝕋` if and only if some `Q` with
`deg(Q) ≤ deg(P)` has `|P|² + |Q|² = 1` on `𝕋`. (As printed, with `deg(P) = deg(Q)`, "⟹" is
false: item `FEJERRIESZ`, FR-1.) -/
def Theorem4 : Prop :=
  ∀ P : ℂ[X], BoundedOnCircle P ↔ ∃ Q : ℂ[X], Q.natDegree ≤ P.natDegree ∧ OnCircle P Q

/-- **Theorem 4 with the printed `deg(P) = deg(Q)`**, where it holds: when `|P|² < 1` somewhere on
`𝕋`. -/
def Theorem4Exact : Prop :=
  ∀ P : ℂ[X], (∃ z : ℂ, ‖z‖ = 1 ∧ ‖P.eval z‖ ^ 2 < 1) →
    (BoundedOnCircle P ↔ ∃ Q : ℂ[X], Q.natDegree = P.natDegree ∧ OnCircle P Q)

/-- **MW23 Corollary 5**: every `P` of degree `d` with `|P|² ≤ 1` on `𝕋` is the top-left block
`(⟨0| ⊗ I) M (|0⟩ ⊗ I)` of (7) for some angles, chosen before `U`, for every unitary `U`. -/
def Corollary5 : Prop :=
  ∀ (d : ℕ) (P : ℂ[X]), P.natDegree = d → BoundedOnCircle P →
    ∃ (θ φ : Fin (d + 1) → ℝ) (lam : ℝ), ∀ (k : ℕ) (U : Op k), U ∈ unitaryGroup (Qubits k) ℂ →
      QUBITIZATION.sig (ket ![0]) (gqspOp U θ φ lam) = aeval U P

/-- The statement of item `GQSP`. -/
def Statement : Prop :=
  Theorem3 ∧ Theorem3Fwd ∧ SingleLambda ∧ Implements ∧ Cost ∧ Theorem4 ∧ Theorem4Exact ∧
    Corollary5

end

end QCertBench.GQSP
