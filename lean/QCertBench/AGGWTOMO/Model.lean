import QCertBench.JORDANGRAD.Statement
import QCertBench.QUBSIM.Statement
import QCertBench.BELINCOMB.Statement
import QCertBench.HAMSIM.Statement
import QCertBench.KPTOMO.Model

/-!
# AGGWTOMO: pure-state tomography with state-preparation unitaries, the model (definitions)

Item `AGGWTOMO` (`items/AGGWTOMO/ITEM.md`), library block `aggwtomo`, the second target of family
`TOMO`. This file only defines; it states and proves nothing. `QCertBench.AGGWTOMO.Statement`
states the item's claims about these definitions. Both files are frozen.

## Source

J. van Apeldoorn, A. Cornelissen, A. Gilyén, G. Nannicini, *Quantum tomography using
state-preparation unitaries*, arXiv:2207.08800**v1** (library source `AGGW22`, registry key
`arxiv:2207.08800`; v1 is the only version). Formulas were checked against rendered PDF pages
(pp. 4, 7–11, 13–14, 16–19, 21–23 at 110 dpi) on 2026-11-07.

* Definition 1 (p. 7): "A unitary `U` is an `a`-qubit block-encoding of `A` if the top-left block
  of the unitary `U` is `A`: `A = (⟨0|^{⊗a} ⊗ I)U(|0⟩^{⊗a} ⊗ I)`."
* Lemma 3 (p. 7), Lemma 5 (p. 7), Lemma 6 (p. 8), Definition 7 (p. 8), Lemma 8 (p. 8),
  Corollary 9 (p. 9) with its proof (pp. 9–11), §5.1–5.2 (pp. 21–23): the amplitude encoding
  `|amp(x)⟩`, Proposition 22 and Theorem 23.

## Model (each point is a reading choice listed in `items/AGGWTOMO/ITEM.md`)

* **Registers and states** are item `CIRCUIT`'s. `|ψ⟩ = U|0⟩` lives on `m` qubits; its amplitude
  of the label `i` is `amp U i`. The source's `[d]` is the set of labels `i` with `toNat i < d`
  (as item `KPTOMO`), with `d ≤ 2^m`; `|ψ⟩ = ∑_{j∈[d]} α_j|j⟩` means `amp U i = 0` for the other
  labels.
* **Black boxes.** Each algorithm calls one black box of item `AA`'s query model, with the access
  the source grants: controlled calls and inverses (`fullAccess`; Theorem 23: "conditional
  applications of `U` and its inverse"; Corollary 9: "(controlled) uses of `W` (and its inverse)";
  QUBSIM's oracles). A theorem holds for every unitary with the stated property (AGENTS.md rule 3).
* **Query algorithms** are item `HAMSIM`'s `QAlg`: circuits of item `CIRCUIT` over any fixed unitary
  and the box symbols. Theorem 23, Proposition 22, Lemma 5 and Corollary 9 count applications of
  the box only, so the other operations are free; gate counts are not stated (`ITEM.md`).
  `Prog.calls c P` counts the box calls of kind `c`, from the same list as `QAlg.eval`.
* **Runs and outcomes.** An algorithm (`RunAlg`) is a program `prog` on `N` qubits, run `t` times
  from `|0^N⟩`, each run ending with the measurement of all wires in the computational basis
  (CIRCUIT's `measProj`, Born rule `prob`). The `t` outcomes are independent samples of that Born
  distribution (`dist`), so an event of the outcomes has the probability `outProb`, item
  `KPTOMO`'s `sampleProb`. An estimate is a function of the `t` outcomes, chosen with the program.
  The cost is `t` times the program's count, for every run (a run has a fixed length).
* **Block-encodings** (Definition 1) are item `BLOCKENC`'s `IsBlockEncoding 1 a 0 A U`: `U` is
  unitary and its top-left block is exactly `A`; the ancilla register is the first `a` wires.
* **Lemma 6.** `ctrlLast F` is `∑_x F_x ⊗ |x⟩⟨x|` with the control register `x` last (the
  source's `U = ∑_x U_x ⊗ |x⟩⟨x|`). `lemma6Op FU FV` is `(I_1 ⊗ V†)(SWAP ⊗ I)(I_1 ⊗ U)` on
  `(1 + (1 + a)) + s` qubits: `I_1` is wire `0`, `SWAP` acts on wires `0, 1`, the `(a + 1)`-qubit
  state preparations on wires `1, …, a + 1`, the control register on the last `s` wires. `ψ_x` is
  the `|0⟩` branch of the first qubit of `U_x|0⟩` (`branch0`).
* **Lemma 3, in the form the proof uses** (`reOp ζ W`): the linear combination `(ζW + ζ̄W†)/2` by
  item `BELINCOMB`'s `encOp` with `select` of `W, W†` (item `LCUEXACT`) on one index qubit, the
  state-preparation pair `P_R = H`, `P_L = diag(ζ̄, ζ)H`. For `ζ = 1` it is the source's `W` and `W†`
  "averaging"; `ζ = i` is the source's "applying the algorithm to `i|ψ⟩`" (`PhaseRemark`).
* **Corollary 9.** `gradBits ε = ⌈log₂(24/ε)⌉` is the printed `b`, `B = 2^b`, `β = 1/48`. The grid
  `G_b^d` and its labels are item `JORDANGRAD`'s (`gridVec`, GAW17/AGGW22 Definition 7). "For at
  least a `(1 − β²)` fraction of the points" counts labels (`NearLinear`), as JORDANGRAD's
  `AllButFraction`. `‖·‖` on `ℝ^d` is the sup norm.
* **Errors.** The `ℓ_∞` error of an estimate is the largest entry of the difference over all labels;
  the `ℓ_q` error for real `q ≥ 2` is `lqNorm q`.
-/

namespace QCertBench.AGGWTOMO

open QCertBench.CIRCUIT QCertBench.Query QCertBench.HAMSIM QCertBench.BLOCKENC Matrix
open scoped Kronecker

noncomputable section

/-! ## Access, programs and runs -/

/-- The access the source grants to the box: inverse and controlled calls. -/
def fullAccess : Access :=
  ⟨true, true⟩

/-- Query algorithms on `N` qubits that may call one black box on `k` qubits with `fullAccess`
(item `HAMSIM`'s `QAlg`: any fixed unitary is free). -/
abbrev Prog (k N : ℕ) : Type :=
  QAlg Unit (fun _ => k) (fun _ => fullAccess) N

/-- The number of instructions of `P` that call the box in the way `c`. -/
def Prog.calls {k N : ℕ} (c : Call) (P : Prog k N) : ℕ :=
  Circuit.count (fun _ s => Sum.elim (fun _ => false) (fun b => decide (b.2.call = c)) s) P

/-- An algorithm made of `t` independent runs of one program on `N` qubits, each from `|0^N⟩` and
ended by measuring all wires in the computational basis. -/
structure RunAlg (k : ℕ) where
  /-- The number of qubits of a run. -/
  N : ℕ
  /-- The number of runs. -/
  t : ℕ
  /-- The program of each run. -/
  prog : Prog k N

namespace RunAlg

variable {k : ℕ}

/-- The Born distribution of the outcome of one run when the box is `B`. -/
def dist (A : RunAlg k) (B : Op k) : Qubits A.N → ℝ :=
  prob (measProj (Function.Embedding.refl (Fin A.N)))
    (act (QAlg.eval (fun _ => B) A.prog) (ket 0))

/-- The probability of an event `E` of the `t` outcomes, which are independent samples of `dist`
(item `KPTOMO`'s `sampleProb`). -/
def outProb (A : RunAlg k) (B : Op k) (E : Set (Fin A.t → Qubits A.N)) : ℝ :=
  KPTOMO.sampleProb (A.dist B) A.t E

/-- The number of box calls over all runs. -/
def queries (A : RunAlg k) : ℕ :=
  A.t * QAlg.queries A.prog

/-- The number of box calls of kind `c` over all runs. -/
def calls (A : RunAlg k) (c : Call) : ℕ :=
  A.t * Prog.calls c A.prog

end RunAlg

/-! ## Amplitudes and errors -/

/-- The amplitude `α_i = ⟨i|U|0⟩` of the label `i` in `|ψ⟩ = U|0⟩`. -/
def amp {m : ℕ} (U : Op m) (i : Qubits m) : ℂ :=
  act U (ket 0) i

/-- `|ψ⟩ = ∑_{j∈[d]} α_j|j⟩`: the amplitudes of the labels outside `[d]` vanish. -/
def InDim {m : ℕ} (d : ℕ) (U : Op m) : Prop :=
  ∀ i : Qubits m, d ≤ toNat i → amp U i = 0

/-- The `ℓ_q` norm `(∑_i |v_i|^q)^{1/q}` of a vector indexed by labels, for real `q > 0`. -/
def lqNorm {m : ℕ} (q : ℝ) (v : Qubits m → ℂ) : ℝ :=
  (∑ i, ‖v i‖ ^ q) ^ (1 / q)

/-! ## Lemma 6 -/

/-- `∑_x F_x ⊗ |x⟩⟨x|` on `k + s` qubits: `F_x` on the first `k` wires when the last `s` wires hold
the label `x` (the source's "controlled (by the second register)"). -/
def ctrlLast {k s : ℕ} (F : Qubits s → Op k) : Op (k + s) :=
  reindex (Fin.appendEquiv k s) (Fin.appendEquiv k s) (∑ x, F x ⊗ₖ proj x)

/-- The `|0⟩` branch of the first qubit: `v = |0⟩|branch0 v⟩ + |1⟩|…⟩`. -/
def branch0 {a : ℕ} (v : State (1 + a)) : State a :=
  WithLp.toLp 2 fun y => v (Fin.append ![0] y)

/-- Wires `1, …, a + 1 + s` of `(1 + (1 + a)) + s` qubits: all but wire `0`. -/
def tailWires (a s : ℕ) : Fin ((1 + a) + s) ↪ Fin ((1 + (1 + a)) + s) :=
  ⟨fun i => ⟨i + 1, by omega⟩, fun i j h => by
    simp only [Fin.mk.injEq] at h
    exact Fin.ext (by omega)⟩

/-- Wires `0, 1` of `(1 + (1 + a)) + s` qubits, the two qubits of the `SWAP`. -/
def swapWires (a s : ℕ) : Fin 2 ↪ Fin ((1 + (1 + a)) + s) :=
  QFT.wire2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)

/-- **Lemma 6's operator** `(I_1 ⊗ V†)(SWAP ⊗ I)(I_1 ⊗ U)` for `U = ∑_x U_x ⊗ |x⟩⟨x|` and
`V = ∑_x V_x ⊗ |x⟩⟨x|`, with `(a + 1)`-qubit `U_x = FU x` and `V_x = FV x`. -/
def lemma6Op {a s : ℕ} (FU FV : Qubits s → Op (1 + a)) : Op ((1 + (1 + a)) + s) :=
  embed (tailWires a s) (ctrlLast FV)ᴴ * embed (swapWires a s) swapMat *
    embed (tailWires a s) (ctrlLast FU)

/-! ## Lemma 3, in the form the proof uses -/

/-- `P_L = diag(ζ̄, ζ) H`, so `P_L|0⟩ = (ζ̄|0⟩ + ζ|1⟩)/√2`. -/
def pairL (ζ : ℂ) : Op 1 :=
  op1 (!![star ζ, 0; 0, ζ] * hadamardMat)

/-- `P_R = H`, so `P_R|0⟩ = (|0⟩ + |1⟩)/√2`. -/
def pairR : Op 1 :=
  op1 hadamardMat

/-- **Lemma 3 with `y = (1/2, 1/2)`**, the combination `(ζW + ζ̄W†)/2`: item `BELINCOMB`'s
`(P_L† ⊗ I) select(W, W†) (P_R ⊗ I)` with one index qubit first. -/
def reOp {a s : ℕ} (ζ : ℂ) (W : Op (a + s)) : Op (1 + a + s) :=
  BELINCOMB.encOp (pairL ζ) pairR (LCUEXACT.select 1 ![W, Wᴴ])

/-! ## Corollary 9 -/

/-- Corollary 9's `b = ⌈log₂(24/ε)⌉`, the number of qubits per coordinate. -/
def gradBits (ε : ℝ) : ℕ :=
  ⌈Real.logb 2 (24 / ε)⌉₊

/-- Corollary 9's `β = 1/48`. -/
def cor9Beta : ℝ :=
  1 / 48

open Classical in
/-- "`|f(x) − ⟨x, g⟩| ≤ εβ/(6π)` for at least a `(1 − β²)` fraction of the points in `G_b^d`": the
labels where it fails number at most `β² 2^{d b}`. -/
def NearLinear {d b : ℕ} (ε : ℝ) (f : Qubits (d * b) → ℝ) (g : Fin d → ℝ) : Prop :=
  ((Finset.univ.filter fun x =>
      ¬ |f x - g ⬝ᵥ JORDANGRAD.gridVec x| ≤ ε * cor9Beta / (6 * Real.pi)).card : ℝ) ≤
    cor9Beta ^ 2 * 2 ^ (d * b)

end

end QCertBench.AGGWTOMO
