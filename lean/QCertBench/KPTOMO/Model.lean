import QCertBench.GR.Statement

/-!
# KPTOMO: vector-state tomography, the model (definitions)

Item `KPTOMO` (`items/KPTOMO/ITEM.md`), library block `kptomo`, the first target of family `TOMO`.
This file only defines; it states and proves nothing. `QCertBench.KPTOMO.Statement` states the
item's claims about these definitions. Both files are frozen.

## Source

I. Kerenidis, A. Prakash, *A quantum interior point method for LPs and SDPs*, arXiv:1808.09266**v1**
(library source `KP18`, registry key `arxiv:1808.09266`), §4, pp. 9–12: Algorithm 4.1, Fact 4.1,
Lemma 4.2, Theorem 4.3 with its proof; §3, Theorem 3.4 (the QRAM data structures). Formulas were
checked against rendered PDF pages (pp. 9–12 at 130 dpi) on 2026-11-06.

Algorithm 4.1 (p. 10), as printed. "Require: Access to a unitary `U` such that
`U|0⟩ = |x⟩ = ∑_{i∈[d]} x_i|i⟩` and to its controlled version."
1. Amplitude estimation. (a) Measure `N = 36 d ln d / δ²` copies of `|x⟩` in the standard basis and
   obtain estimates `p_i = n_i/N` where `n_i` is the number of times outcome `i` is observed.
   (b) Store `√p_i, i ∈ [d]` in QRAM data structure so that `|p⟩ = ∑_{i∈[d]} √p_i |i⟩` can be
   prepared efficiently.
2. Sign estimation. (a) Create `N = 36 n ln n / δ²` copies of the state
   `(1/√2)|0⟩∑_i x_i|i⟩ + (1/√2)|1⟩∑_i √p_i|i⟩` using a control qubit. (b) Apply a Hadamard gate on
   the first qubit of each copy of the state to obtain `(1/2)∑_i [(x_i + √p_i)|0, i⟩ + (x_i − √p_i)|1, i⟩]`.
   (c) Measure each copy in the standard basis and maintain counts `n(b, i)` of the number of times
   outcome `|b, i⟩` is observed for `b ∈ 0, 1`. (d) Set `σ_i = 1` if `n(0, i) > 0.4 p_i N` and `−1`
   otherwise.
3. Output the unit vector `x̃` with `x̃_i = σ_i √p_i`.

## Model (each point is a reading choice listed in `items/KPTOMO/ITEM.md`)

* **Registers.** `|x⟩` lives on `n` qubits of item `CIRCUIT` (`State n`), with real amplitudes
  `x : Qubits n → ℝ` (`realState x = ∑_i x_i |i⟩`). The source's `[d]` is the set of labels `i` with
  `toNat i < d` (CIRCUIT's integer of a label), and `x ∈ ℝ^d` means `x_i = 0` for the other labels.
  `d` is any positive integer; it is not tied to `n`.
* **Oracle.** `U` is a black box of item `AA`'s query model on `n` qubits, with the access the source
  grants: `U` itself and its controlled version, no inverse (`ctrlAccess`). A theorem about the
  algorithm holds for every unitary `U` with `U|0⟩ = |x⟩` (AGENTS.md rule 3).
* **QRAM.** Step 1(b) stores the estimates in KP18's QRAM data structure (§3, Theorem 3.4 (1): with
  access to it there is a state preparation procedure). It is a second black box `Q v`, one for each
  vector `v` the data structure may hold, with the same access as `U`; step 2(a) uses its controlled
  version ("using a control qubit"). `IsQRAM Q` says each `Q v` with `v` a distribution (GR's
  `IsDist`) is unitary and prepares GR's `grState v = ∑_i √v_i |i⟩` exactly. It is universally
  quantified, never implemented, and its calls are counted apart from those of `U`.
* **Programs.** Each run of a stage is a program of `AA`'s query model, chosen before the boxes:
  `stage1 n` calls `U` on `|0^n⟩`; `stage2 n` is, on a control qubit (wire `0`) and the `n` qubits,
  `H` on the control, then controlled `U` on `|0⟩` of the control (`X`, controlled `U`, `X`), then
  controlled `Q` on `|1⟩` of the control, then `H` on the control. Every run ends by measuring all
  its wires in the computational basis (CIRCUIT's `measProj`); `dist₁`, `dist₂` are the Born
  distributions of the outcomes (CIRCUIT's `prob`).
* **Independent runs.** The `N` runs of a stage are independent samples of the stage's Born
  distribution: `sampleProb q N E` is the probability of an event `E` of the `N` outcomes under the
  product distribution `∏_j q(ω_j)`. Stage 2 runs after the estimates are stored, so its distribution
  depends on the stage-1 outcomes `ω₁` through `Q (store ω₁)`; `jointProb` is the probability of an
  event of both stages, and `outProb` that of an event of the output.
* **Algorithm 4.1** is `kpAlg n d δ`, a `TwoStageAlg`: the number `N` of runs of each stage, the two
  programs, the vector stored in QRAM (`empirical ω₁ = (n_i/N)_i`) and the output
  `x̃_i = σ_i √p_i` with `σ_i = 1` iff `n(0, i) > 0.4 p_i N` (`kpSign`, `kpEstimate`). It depends only
  on `n`, `d`, `δ`.
* **The number of runs** is `sampleCount d δ = max 1 ⌈36 d ln d / δ²⌉₊` for both stages: the ceiling
  of the printed real number, natural logarithm; step 2(a)'s `36 n ln n / δ²` is read as the same `N`
  (its `n`, `d` is a misprint: Lemma 4.2's proof uses the same `N` for both stages); and at least one
  run, which matters only for `d = 1`, where the printed `N` is `0` and `p_i = n_i/0` is undefined.
* **Cost** is read from the same data: `uCalls A c` is the number of calls of `U` in the way `c`
  (AA's `Program.calls`) over the `N` runs of each stage, and `qramCalls A c` those of the QRAM box.
-/

namespace QCertBench.KPTOMO

open QCertBench.CIRCUIT QCertBench.Query Matrix

noncomputable section

/-! ## Independent samples -/

/-- The probability of the event `E` when the outcomes `ω 0, …, ω (N-1)` are `N` independent samples
of the distribution `q`: `∑_ω [ω ∈ E] ∏_j q(ω j)`. -/
def sampleProb {A : Type*} [Fintype A] (q : A → ℝ) (N : ℕ) (E : Set (Fin N → A)) : ℝ :=
  ∑ ω : Fin N → A, E.indicator (fun ω => ∏ j, q (ω j)) ω

/-- How many of the samples `ω 0, …, ω (N-1)` lie in `T` (KP18's `n_i` for `T = {i}`, the `X` of
Fact 4.1 for indicator variables). -/
def countIn {A : Type*} [DecidableEq A] {N : ℕ} (T : Finset A) (ω : Fin N → A) : ℕ :=
  (Finset.univ.filter fun j => ω j ∈ T).card

/-! ## States, boxes and programs -/

/-- `|x⟩ = ∑_i x_i |i⟩` for a vector `x` with real entries. -/
def realState {n : ℕ} (x : Qubits n → ℝ) : State n :=
  ∑ i, ((x i : ℝ) : ℂ) • ket i

/-- The access the source grants to `U` (Algorithm 4.1: "Access to a unitary `U` … and to its
controlled version") and to the QRAM preparation (step 2(a), "using a control qubit"): the
controlled version, no inverse. -/
def ctrlAccess : Access :=
  ⟨false, true⟩

/-- The black boxes of stage 2: the input `U` and the QRAM state preparation. -/
inductive Box
  /-- The unitary `U` with `U|0⟩ = |x⟩`. -/
  | U
  /-- The QRAM state preparation of the stored vector. -/
  | qram
  deriving DecidableEq

/-- The boxes of stage 2 when the input is `U` and the QRAM preparation is `Q`. -/
def boxes {n : ℕ} (U Q : Op n) : Box → Op n
  | .U => U
  | .qram => Q

/-- Programs of stage 1: they may call the single box `U` on `n` qubits. -/
abbrev Prog₁ (n : ℕ) : Type :=
  Program Unit (fun _ => n) (fun _ => ctrlAccess) n

/-- Programs of stage 2, on a control qubit (wire `0`) and `n` qubits: they may call `U` and the
QRAM box. -/
abbrev Prog₂ (n : ℕ) : Type :=
  Program Box (fun _ => n) (fun _ => ctrlAccess) (1 + n)

/-- **One run of step 1(a)** before its measurement: `U` on `|0^n⟩`. -/
def stage1 (n : ℕ) : Prog₁ n :=
  [⟨Sum.inr ⟨(), BoxSym.fwd⟩, Function.Embedding.refl (Fin n)⟩]

/-- **One run of steps 2(a)–(b)** before its measurement: `H` on the control,
`X`, controlled `U`, `X` (so `U` acts on `|0⟩` of the control), controlled `Q` (on `|1⟩` of the
control), and `H` on the control. -/
def stage2 (n : ℕ) : Prog₂ n :=
  [⟨Sum.inl Gate.H, Fin.castAddEmb n⟩,
   ⟨Sum.inl Gate.X, Fin.castAddEmb n⟩,
   ⟨Sum.inr ⟨Box.U, BoxSym.ctrl rfl⟩, Function.Embedding.refl (Fin (1 + n))⟩,
   ⟨Sum.inl Gate.X, Fin.castAddEmb n⟩,
   ⟨Sum.inr ⟨Box.qram, BoxSym.ctrl rfl⟩, Function.Embedding.refl (Fin (1 + n))⟩,
   ⟨Sum.inl Gate.H, Fin.castAddEmb n⟩]

/-- **The QRAM data structure** (KP18 §3, Theorem 3.4 (1); Algorithm 4.1 step 1(b)): for every
distribution `v` it may hold, `Q v` is unitary and prepares `|v⟩ = ∑_i √v_i |i⟩` (GR's `grState`)
from `|0^n⟩`, exactly. -/
def IsQRAM {n : ℕ} (Q : (Qubits n → ℝ) → Op n) : Prop :=
  ∀ v : Qubits n → ℝ, GR.IsDist v →
    Q v ∈ unitaryGroup (Qubits n) ℂ ∧ act (Q v) (ket 0) = GR.grState v

/-! ## Two-stage sampling algorithms -/

/-- An algorithm of Algorithm 4.1's shape: `N` independent runs of the measured program `prog₁`,
classical post-processing that stores a vector in QRAM, `N` independent runs of the measured
program `prog₂` (which may call the QRAM box), and classical post-processing to the output. -/
structure TwoStageAlg (n : ℕ) where
  /-- The number of runs of each stage. -/
  N : ℕ
  /-- The program of each run of stage 1. -/
  prog₁ : Prog₁ n
  /-- The vector stored in QRAM, from the stage-1 outcomes. -/
  store : (Fin N → Qubits n) → Qubits n → ℝ
  /-- The program of each run of stage 2. -/
  prog₂ : Prog₂ n
  /-- The output vector, from the outcomes of both stages. -/
  output : (Fin N → Qubits n) → (Fin N → Qubits (1 + n)) → Qubits n → ℝ

variable {n : ℕ}

/-- The Born distribution of one run of stage 1: run `prog₁` on `|0^n⟩` with box `U` and measure all
wires in the computational basis. -/
def dist₁ (A : TwoStageAlg n) (U : Op n) : Qubits n → ℝ :=
  prob (measProj (Function.Embedding.refl (Fin n))) (Program.run (fun _ => U) A.prog₁ (ket 0))

/-- The Born distribution of one run of stage 2: run `prog₂` on `|0^{1+n}⟩` with boxes `U` and `Q`
and measure all wires in the computational basis. -/
def dist₂ (A : TwoStageAlg n) (U Q : Op n) : Qubits (1 + n) → ℝ :=
  prob (measProj (Function.Embedding.refl (Fin (1 + n))))
    (Program.run (boxes U Q) A.prog₂ (ket 0))

/-- The probability of an event `E` of the outcomes of both stages: stage 1 is `N` independent
samples of `dist₁`; given its outcomes `ω₁`, the QRAM box is `Q (store ω₁)` and stage 2 is `N`
independent samples of `dist₂`. -/
def jointProb (A : TwoStageAlg n) (U : Op n) (Q : (Qubits n → ℝ) → Op n)
    (E : Set ((Fin A.N → Qubits n) × (Fin A.N → Qubits (1 + n)))) : ℝ :=
  ∑ ω₁ : Fin A.N → Qubits n, (∏ j, dist₁ A U (ω₁ j)) *
    sampleProb (dist₂ A U (Q (A.store ω₁))) A.N {ω₂ | (ω₁, ω₂) ∈ E}

/-- The probability that the output lies in `E`. -/
def outProb (A : TwoStageAlg n) (U : Op n) (Q : (Qubits n → ℝ) → Op n)
    (E : Set (Qubits n → ℝ)) : ℝ :=
  jointProb A U Q {ω | A.output ω.1 ω.2 ∈ E}

/-- The calls of `U` in the way `c` over all runs: `N` runs of each stage. -/
def uCalls (A : TwoStageAlg n) (c : Call) : ℕ :=
  A.N * Program.calls () c A.prog₁ + A.N * Program.calls Box.U c A.prog₂

/-- The calls of the QRAM box in the way `c` over all runs. -/
def qramCalls (A : TwoStageAlg n) (c : Call) : ℕ :=
  A.N * Program.calls Box.qram c A.prog₂

/-! ## Algorithm 4.1 -/

/-- `N = 36 d ln d / δ²` (step 1(a)), rounded up, and at least one run. -/
def sampleCount (d : ℕ) (δ : ℝ) : ℕ :=
  max 1 ⌈36 * (d : ℝ) * Real.log d / δ ^ 2⌉₊

/-- `p_i = n_i / N` (step 1(a)). -/
def empirical {N : ℕ} (ω₁ : Fin N → Qubits n) (i : Qubits n) : ℝ :=
  (countIn {i} ω₁ : ℝ) / N

/-- `σ_i` (step 2(d)): `1` if `n(0, i) > 0.4 p_i N`, and `−1` otherwise; `n(0, i)` counts the
stage-2 outcomes `|0, i⟩`. -/
def kpSign {N : ℕ} (ω₁ : Fin N → Qubits n) (ω₂ : Fin N → Qubits (1 + n)) (i : Qubits n) : ℝ :=
  if (0.4 : ℝ) * empirical ω₁ i * N < (countIn {Fin.append ![0] i} ω₂ : ℝ) then 1 else -1

/-- `x̃_i = σ_i √p_i` (step 3). -/
def kpEstimate {N : ℕ} (ω₁ : Fin N → Qubits n) (ω₂ : Fin N → Qubits (1 + n)) (i : Qubits n) :
    ℝ :=
  kpSign ω₁ ω₂ i * Real.sqrt (empirical ω₁ i)

/-- **Algorithm 4.1** for `n` qubits, dimension `d` and precision `δ`. -/
def kpAlg (n d : ℕ) (δ : ℝ) : TwoStageAlg n where
  N := sampleCount d δ
  prog₁ := stage1 n
  store := fun ω₁ => empirical ω₁
  prog₂ := stage2 n
  output := fun ω₁ ω₂ => kpEstimate ω₁ ω₂

end

end QCertBench.KPTOMO
