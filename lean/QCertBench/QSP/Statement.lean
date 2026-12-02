import QCertBench.AA.Query
import QCertBench.QUBITIZATION.Model

/-!
# QSP: quantum signal processing, Low–Chuang Theorem 2 (statement)

Item `QSP` (`items/QSP/ITEM.md`), library block `qsp`, which uses `qspchar`, `kickback`, `spectral`,
`measure` and `query`. This file defines and states; it proves nothing. `QCertBench.QSP.Main`
states `statement : Statement`, which step 3 proves.

## Source

G. H. Low, I. L. Chuang, *Optimal Hamiltonian simulation by quantum signal processing*,
arXiv:1606.02685v2 (library source `LCqsp`, registry key `arxiv:1606.02685`), pp. 1–4. Formulas
checked against rendered PDF pages 1, 3 and 4 on 2026-10-31.

* **Rotations** (p. 1): `R̂_φ(θ) = e^{-iθ/2 (σ̂_x cos φ + σ̂_y sin φ)}`.
* **Eq. (1)**: `V̂(θ) = R̂_{φ_N}(θ) R̂_{φ_{N-1}}(θ) ⋯ R̂_{φ_1}(θ) = A(θ)1̂ + iB(θ)σ̂_z + iC(θ)σ̂_x + iD(θ)σ̂_y`.
* **Eq. (3)**: `Û_φ = ∑_λ R̂_φ(θ_λ) ⊗ |u_λ⟩⟨u_λ|`, for `Ŵ = ∑_λ e^{iθ_λ}|u_λ⟩⟨u_λ|`.
* **Eq. (4)**: `Û_φ = (e^{-iφσ̂_z/2} ⊗ 1̂) Û_0 (e^{iφσ̂_z/2} ⊗ 1̂)`,
  `Û_0 = |+⟩⟨+| ⊗ 1̂ + |−⟩⟨−| ⊗ Ŵ = ∑_λ e^{iθ_λ/2} R̂_0(θ_λ) ⊗ |u_λ⟩⟨u_λ|`.
* **Eq. (5)**: `V̂ = Û_{φ_N} Û_{φ_{N-1}} ⋯ Û_{φ_1}`, `N` even. "As this invokes `Ŵ` a number `N`
  times, its query cost is `O(N)`. Note that the unwanted phase `e^{iθ_λ/2}` can be uncomputed by
  alternating between `Û_φ` and `Û†_{φ+π}` since `R̂_φ(θ) = R̂†_{φ+π}(θ)` and `N` is even."
* **Eq. (6)**: `⟨+|V̂|+⟩|u_λ⟩ = (A(θ_λ) + iC(θ_λ))|u_λ⟩`,
  `p = min_θ |⟨+|V̂(θ)|+⟩|² = min_θ |A(θ) + iC(θ)|²`.
* **Theorem 2** (p. 3). For all real odd periodic functions `h : (-π, π] → (-π, π]` and even
  `N > 0`, let `(A(θ), C(θ))` be real Fourier series in `(cos(kθ), sin(kθ))`, `k = 0, …, N/2`,
  that approximate `max_θ |A(θ) + iC(θ) - e^{ih(θ)}| ≤ ε` (7). Given `A(θ), C(θ)`, one can
  efficiently compute the `φ` such that `⟨+|V̂|+⟩` in Eq. 5 applies `Û_φ` a number `N` times to
  approximate `V̂_ideal` in Eq. 2 with success probability `p ≥ 1 - 16ε` and trace distance
  `ε_Tr = max_{|ψ⟩} ‖(⟨+|V̂|+⟩ - V̂_ideal)|ψ⟩‖ ≤ 8ε` (8).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Single-qubit matrices** are `Matrix (Fin 2) (Fin 2) ℂ` in the basis `|0⟩, |1⟩`, as in
  `QCertBench.QSPCHAR`. `rot φ θ` is the explicit matrix of `R̂_φ(θ)`; `Sanity.lean` proves it is
  the matrix exponential.
* **Fourier series.** `A` and `C` have real coefficients `a, c : ℕ → ℝ`, of which only
  `k = 0, …, N/2` are used. The `k = 0` sine term vanishes.
* **`h`** is a function on `ℝ`, odd and `2π`-periodic, whose restriction maps `(-π, π]` to itself:
  Eq. (7) takes its maximum over all `θ ∈ ℝ`.
* **`Ŵ`** is a black box of `QCertBench.Query` on `k` qubits, any unitary. It comes with any
  orthonormal eigenbasis and any real eigenphases (`IsEigenDecomp`): `Spectral` shows that every
  unitary has one. The phases `φ` are chosen before `h` and `Ŵ`, from `N, A, C, ε` only.
* **Access.** The program calls `Ŵ` only as controlled-`Ŵ` (in `Û_φ`) and controlled-`Ŵ†` (in
  `Û†_{φ+π}`, the source's alternation), each `N/2` times, and never as plain `Ŵ` or `Ŵ†`. The
  counts are computed from the program. The rotations of Eq. (4) are `R_φ` gates: the two global
  phases of `e^{∓iφσ̂_z/2}` cancel.
* **One ancilla**, on the first wire of `1 + k`.
* **Postselection on `⟨+|`** is a Hadamard on the ancilla followed by the computational-basis
  measurement of `CIRCUIT`, outcome `0`, on the input `|+⟩|ψ⟩`. `⟨+|V̂|+⟩` is `QUBITIZATION.sig`.
* **Success probability** is CIRCUIT's Born rule for that outcome, for every unit input `ψ`.
  **Error** is Eq. (8) on the unnormalized block, for every unit `ψ`, as printed.
* **Out of the target** (rule 5, issues in `ITEM.md`): "can efficiently compute `φ`" (only the
  existence of `φ` is stated); Theorem 1's "only if" and its "moreover".

Auto-approved 2026-10-31 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.QSP

open Matrix Finset QCertBench.CIRCUIT QCertBench.Query
open scoped InnerProductSpace Kronecker

noncomputable section

/-! ## Single-qubit QSP (Eqs. (1), (6)) -/

/-- `R̂_φ(θ) = e^{-iθ/2 (σ̂_x cos φ + σ̂_y sin φ)}` (p. 1), written out:
`[[cos(θ/2), -i sin(θ/2) e^{-iφ}], [-i sin(θ/2) e^{iφ}, cos(θ/2)]]`. -/
def rot (φ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ),
      -Complex.I * (Real.sin (θ / 2) : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I));
    -Complex.I * (Real.sin (θ / 2) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I),
      (Real.cos (θ / 2) : ℂ)]

/-- **Eq. (1)**: `V̂(θ) = R̂_{φ_N}(θ) ⋯ R̂_{φ_1}(θ)`. In `φ : Fin N → ℝ`, the index `j` is the
source's `φ_{j+1}`, so `φ 0` acts first (rightmost). -/
def qspSeq {N : ℕ} (φ : Fin N → ℝ) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (List.ofFn fun j : Fin N => rot (φ (Fin.rev j)) θ).prod

/-- `⟨+|M|+⟩` for a single-qubit matrix `M` (Eq. (6)); `ketPlus` is `H|0⟩`. -/
def plusEntry (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ⟪QUBITIZATION.ketPlus, act (op1 M) QUBITIZATION.ketPlus⟫_ℂ

/-! ## The hypotheses of Theorem 2 -/

/-- `A(θ) = ∑_{k=0}^{N/2} a_k cos(kθ)` (Thm. 1 (3), Thm. 2). -/
def fourierA (N : ℕ) (a : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ k ∈ range (N / 2 + 1), a k * Real.cos (k * θ)

/-- `C(θ) = ∑_{k=0}^{N/2} c_k sin(kθ)` (Thm. 1 (4), Thm. 2); the term `k = 0` vanishes. -/
def fourierC (N : ℕ) (c : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ k ∈ range (N / 2 + 1), c k * Real.sin (k * θ)

/-- "real odd periodic functions `h : (-π, π] → (-π, π]`" (Thm. 2). -/
def IsTargetPhase (h : ℝ → ℝ) : Prop :=
  (∀ θ, h (-θ) = -h θ) ∧ Function.Periodic h (2 * Real.pi) ∧
    ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi, h θ ∈ Set.Ioc (-Real.pi) Real.pi

/-- **Eq. (7)**: `max_θ |A(θ) + iC(θ) - e^{ih(θ)}| ≤ ε`, read as a bound at every `θ ∈ ℝ`. -/
def Approximates (N : ℕ) (a c : ℕ → ℝ) (h : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ θ : ℝ, ‖(fourierA N a θ : ℂ) + Complex.I * (fourierC N c θ : ℂ) -
    Complex.exp (Complex.I * (h θ : ℂ))‖ ≤ ε

/-! ## The operators (Eqs. (2), (3), (5)) -/

/-- `Ŵ = ∑_λ e^{iθ_λ}|u_λ⟩⟨u_λ|` with an orthonormal eigenbasis `u` and real eigenphases `θ`
(p. 3). The labels `λ` are the `2^k` labels `Qubits k`. -/
def IsEigenDecomp {k : ℕ} (W : Op k) (u : OrthonormalBasis (Qubits k) ℂ (State k))
    (θ : Qubits k → ℝ) : Prop :=
  W = ∑ l, Complex.exp ((θ l : ℂ) * Complex.I) • SVD.outer (u l) (u l)

/-- `A ⊗ B` for a single-qubit matrix `A` on the first wire and `B` on the last `k`. -/
def anc {k : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Op k) : Op (1 + k) :=
  reindex (Fin.appendEquiv 1 k) (Fin.appendEquiv 1 k) (op1 A ⊗ₖ B)

/-- **Eq. (3)**: `Û_φ = ∑_λ R̂_φ(θ_λ) ⊗ |u_λ⟩⟨u_λ|`. -/
def signalOp {k : ℕ} (u : OrthonormalBasis (Qubits k) ℂ (State k)) (θ : Qubits k → ℝ) (φ : ℝ) :
    Op (1 + k) :=
  ∑ l, anc (rot φ (θ l)) (SVD.outer (u l) (u l))

/-- **Eq. (5)**: `V̂ = Û_{φ_N} ⋯ Û_{φ_1}`, with `φ 0` acting first. -/
def hatV {k N : ℕ} (u : OrthonormalBasis (Qubits k) ℂ (State k)) (θ : Qubits k → ℝ)
    (φ : Fin N → ℝ) : Op (1 + k) :=
  (List.ofFn fun j : Fin N => signalOp u θ (φ (Fin.rev j))).prod

/-- **Eq. (2)**: `V̂_ideal = ∑_λ e^{ih(θ_λ)}|u_λ⟩⟨u_λ|`. -/
def vIdeal {k : ℕ} (u : OrthonormalBasis (Qubits k) ℂ (State k)) (θ : Qubits k → ℝ)
    (h : ℝ → ℝ) : Op k :=
  ∑ l, Complex.exp (Complex.I * (h (θ l) : ℂ)) • SVD.outer (u l) (u l)

/-- `⟨+|M|+⟩ = (⟨+| ⊗ 1̂) M (|+⟩ ⊗ 1̂)` on the system: `QUBITIZATION`'s `sig` with signal state
`|+⟩`. -/
abbrev plusBlock {k : ℕ} (M : Op (1 + k)) : Op k :=
  QUBITIZATION.sig QUBITIZATION.ketPlus M

/-! ## The program (Eqs. (4), (5), Fig. 1) -/

/-- `Ŵ` as a black box of the query model on `k` qubits. The source grants controlled-`Ŵ` (Eq. (4))
and, through `Û†_{φ+π}`, controlled-`Ŵ†`; the program below calls nothing else. -/
abbrev Prog (k : ℕ) : Type :=
  Program Unit (fun _ => k) (fun _ => ⟨true, true⟩) (1 + k)

/-- The first wire of `1 + k`: the ancilla. -/
abbrev ancWire (k : ℕ) : Fin 1 ↪ Fin (1 + k) :=
  Fin.castAddEmb k

/-- An elementary gate on the ancilla. -/
def onAncilla {k : ℕ} (g : Gate 1) : Instr (QSym Unit (fun _ => k) (fun _ => ⟨true, true⟩)) (1 + k) :=
  ⟨Sum.inl g, ancWire k⟩

/-- A call of the box on all `1 + k` wires, control first. -/
def boxCall {k : ℕ} (s : BoxSym k ⟨true, true⟩ (1 + k)) :
    Instr (QSym Unit (fun _ => k) (fun _ => ⟨true, true⟩)) (1 + k) :=
  ⟨Sum.inr ⟨(), s⟩, Function.Embedding.refl _⟩

/-- **Eq. (4), Fig. 1b**: `(e^{-iφσ̂_z/2} ⊗ 1̂) Û_0 (e^{iφσ̂_z/2} ⊗ 1̂)`, `Û_0 = (H ⊗ 1̂)(controlled s)(H ⊗ 1̂)`,
in time order. In gates `R_{-φ}, H, s, H, R_φ`: the global phases of `e^{∓iφσ̂_z/2}` cancel. -/
def stepWith {k : ℕ} (s : BoxSym k ⟨true, true⟩ (1 + k)) (φ : ℝ) : Prog k :=
  [onAncilla (Gate.phase (-φ)), onAncilla Gate.H, boxCall s, onAncilla Gate.H,
    onAncilla (Gate.phase φ)]

/-- The program of `Û_φ` as Eq. (4) builds it: one call of controlled-`Ŵ`. -/
def stepFwd (k : ℕ) (φ : ℝ) : Prog k :=
  stepWith (BoxSym.ctrl rfl) φ

/-- The program of `Û†_{φ+π}`: `Û_{φ+π}` with controlled-`Ŵ†` in place of controlled-`Ŵ`, its
adjoint (the gate list `R_{-φ-π}, H, ctrl Ŵ†, H, R_{φ+π}` is the reversed adjoint list). -/
def stepInv (k : ℕ) (φ : ℝ) : Prog k :=
  stepWith (BoxSym.ctrlInv rfl rfl) (φ + Real.pi)

/-- **Eq. (5) with the source's alternation** ("alternating between `Û_φ` and `Û†_{φ+π}`"), in time
order: `φ_1` uses `Û_{φ_1}`, `φ_2` uses `Û†_{φ_2+π}`, and so on. -/
def qspProgram (k : ℕ) {N : ℕ} (φ : Fin N → ℝ) : Prog k :=
  (List.finRange N).flatMap fun j : Fin N =>
    if Even (j : ℕ) then stepFwd k (φ j) else stepInv k (φ j)

/-- The operator of a program when the box is `W`. -/
abbrev evalAt {k : ℕ} (W : Op k) (P : Prog k) : Op (1 + k) :=
  Program.eval (fun _ => W) P

/-- The state just before the ancilla is measured: start in `|+⟩|ψ⟩`, apply `M`, then a Hadamard on
the ancilla, so that outcome `0` of the ancilla is `⟨+|`. -/
def preMeasure {k : ℕ} (M : Op (1 + k)) (ψ : State k) : State (1 + k) :=
  act (embed (ancWire k) Gate.H.mat) (act M (tensor QUBITIZATION.ketPlus ψ))

/-! ## The claims -/

/-- **`Û_φ` from controlled-`Ŵ`** (Eq. (4); Fig. 1b, 1c; block `kickback`): on the eigenbasis, the
program of Eq. (4) is `∑_λ e^{iθ_λ/2} R̂_φ(θ_λ) ⊗ |u_λ⟩⟨u_λ|`, with the source's additional global
phase, and the program of `Û†_{φ+π}` is `∑_λ e^{-iθ_λ/2} R̂_φ(θ_λ) ⊗ |u_λ⟩⟨u_λ|`. -/
def Transduction : Prop :=
  ∀ (k : ℕ) (W : Op k) (u : OrthonormalBasis (Qubits k) ℂ (State k)) (θ : Qubits k → ℝ) (φ : ℝ),
    IsEigenDecomp W u θ →
    evalAt W (stepFwd k φ) =
      ∑ l, Complex.exp ((θ l / 2 : ℝ) * Complex.I) • anc (rot φ (θ l)) (SVD.outer (u l) (u l)) ∧
    evalAt W (stepInv k φ) =
      ∑ l, Complex.exp (-((θ l / 2 : ℝ) * Complex.I)) • anc (rot φ (θ l)) (SVD.outer (u l) (u l))

/-- **`Ŵ = ∑_λ e^{iθ_λ}|u_λ⟩⟨u_λ|` for "an arbitrary input unitary"** (p. 3; block `spectral`):
every unitary has such a decomposition, so `IsEigenDecomp` restricts no `Ŵ`. -/
def Spectral : Prop :=
  ∀ (k : ℕ) (W : Op k), W ∈ unitaryGroup (Qubits k) ℂ →
    ∃ (u : OrthonormalBasis (Qubits k) ℂ (State k)) (θ : Qubits k → ℝ), IsEigenDecomp W u θ

/-- **The cost of the program** (Eq. (5): "invokes `Ŵ` a number `N` times"; Eq. (4): `O(1)`
single-qubit rotations for each): `N` queries, `N/2` to controlled-`Ŵ` and `N/2` to
controlled-`Ŵ†`, none of any other kind, and `5N` instructions in all, that is, those queries and
`4N` elementary single-qubit gates; all computed from the program, for even `N`. -/
def Cost : Prop :=
  ∀ (k N : ℕ) (φ : Fin N → ℝ), Even N →
    (qspProgram k φ).queries = N ∧
    (qspProgram k φ).calls () Call.ctrl = N / 2 ∧
    (qspProgram k φ).calls () Call.ctrlInv = N / 2 ∧
    (qspProgram k φ).calls () Call.fwd = 0 ∧
    (qspProgram k φ).calls () Call.inv = 0 ∧
    Circuit.size (qspProgram k φ) = 5 * N

/-- **Low–Chuang Theorem 2**, with the phases existing rather than "efficiently computed" (issue
QSP-6, `ITEM.md`). For every even `N > 0` and all `A, C, ε`, there are phases `φ`, chosen before
`h` and `Ŵ`, such that if `h` is a target phase and (7) holds, then:

* on the ancilla alone (Eqs. (6), (11)), `|⟨+|V̂(θ)|+⟩ - e^{ih(θ)}| ≤ 8ε` and
  `|⟨+|V̂(θ)|+⟩|² ≥ 1 - 16ε` for every `θ`;
* for every unitary `Ŵ` on any number of qubits with eigendecomposition `u, θ`:
  the program is `V̂` (Eqs. (3), (5)); `⟨+|V̂|+⟩ = ∑_λ ⟨+|V̂(θ_λ)|+⟩ |u_λ⟩⟨u_λ|` (Eq. (6)); and for
  every unit `ψ`, outcome `0` of the ancilla leaves `|0⟩ ⊗ ⟨+|V̂|+⟩|ψ⟩`, it has probability at least
  `1 - 16ε`, and `‖(⟨+|V̂|+⟩ - V̂_ideal)|ψ⟩‖ ≤ 8ε` (Eq. (8)). -/
def Theorem2 : Prop :=
  ∀ N : ℕ, Even N → 0 < N → ∀ (a c : ℕ → ℝ) (ε : ℝ), ∃ φ : Fin N → ℝ,
    ∀ h : ℝ → ℝ, IsTargetPhase h → Approximates N a c h ε →
      (∀ θ : ℝ, ‖plusEntry (qspSeq φ θ) - Complex.exp (Complex.I * (h θ : ℂ))‖ ≤ 8 * ε) ∧
      (∀ θ : ℝ, 1 - 16 * ε ≤ ‖plusEntry (qspSeq φ θ)‖ ^ 2) ∧
      ∀ (k : ℕ) (W : Op k) (u : OrthonormalBasis (Qubits k) ℂ (State k)) (θ : Qubits k → ℝ),
        W ∈ unitaryGroup (Qubits k) ℂ → IsEigenDecomp W u θ →
        evalAt W (qspProgram k φ) = hatV u θ φ ∧
        plusBlock (hatV u θ φ) =
          ∑ l, plusEntry (qspSeq φ (θ l)) • SVD.outer (u l) (u l) ∧
        ∀ ψ : State k, ‖ψ‖ = 1 →
          measProj (ancWire k) ![0] (preMeasure (hatV u θ φ) ψ) =
            tensor (ket ![0]) (act (plusBlock (hatV u θ φ)) ψ) ∧
          1 - 16 * ε ≤ prob (measProj (ancWire k)) (preMeasure (hatV u θ φ) ψ) ![0] ∧
          ‖act (plusBlock (hatV u θ φ) - vIdeal u θ h) ψ‖ ≤ 8 * ε

/-- The statement of item `QSP`. -/
def Statement : Prop :=
  Transduction ∧ Spectral ∧ Cost ∧ Theorem2

end

end QCertBench.QSP
