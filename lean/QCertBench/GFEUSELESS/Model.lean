import QCertBench.QFT.Defs

/-!
# GFEUSELESS: the geometric measure and measurement-assisted classical computation (definitions)

Item `GFEUSELESS` (`items/GFEUSELESS/ITEM.md`), library block `gfeuseless` (family MBRES, optional
block). This file only defines; it states and proves nothing. `QCertBench.GFEUSELESS.Statement`
states the item's claims about these definitions.

## Source

D. Gross, S. T. Flammia, J. Eisert, *Most quantum states are too entangled to be useful as
computational resources*, arXiv:0810.4331v3 (library source `GFE09`): the geometric measure of
entanglement (p. 1); Theorem 1 and its proof (p. 2, with Eq. (1)). Formulas checked on rendered
pages (p. 1 at 300 dpi, p. 2 at 200 and 600 dpi) on 2026-11-14.

## Model (each point is a reading choice listed in `ITEM.md`)

* **States and product states.** An `n`-qubit state is a unit vector of CIRCUIT's `State n`. The
  product state vectors `𝒫` are QFT's `prodState v = v₀ ⊗ ⋯ ⊗ v_{n-1}` of one-qubit unit vectors
  `v_q` (`productStates`).
* **The geometric measure** (GFE09 p. 1): `E_g(|Ψ⟩) = -log₂ sup_{α ∈ 𝒫} |⟨α|Ψ⟩|²`
  (`maxOverlap`, `geomMeasure`; the supremum is `sSup` in `ℝ`, `log₂` is `Real.logb 2`).
* **Local measurements** (GFE09 p. 2: "up to `n` local single-qubit projective measurements with
  two outcomes each"): measuring qubit `q` in the orthonormal basis `|u_0⟩, |u_1⟩` given by the
  columns of a `2 × 2` unitary `u`. Outcome `b` has the projection `|u_b⟩⟨u_b|` on qubit `q` and
  `I` on the others (`measOp`, through CIRCUIT's `embed` and `op1` and QFT's `wire1`).
* **The classical computer with local measurements** (GFE09 Theorem 1, Fig. 1) is a finite tree
  `Ctrl n Y` of classical steps: `done c y` runs `c` steps and outputs `y`; `flip c k` runs `c`
  steps and flips a fair coin (classical randomness); `meas c q u k` runs `c` steps and measures
  qubit `q` in the basis `u`. The branch taken depends on the coin or the outcome, so the choice
  of every later qubit, basis and output is any function of all earlier outcomes (classical
  feed-forward). `Valid` says that no qubit is measured twice on any branch.
* **Probabilities.** `qprob S ψ E` is the probability, on the state `ψ`, that the run ends with an
  output `y` at a time `T` with `E y T`. Measurements follow CIRCUIT's Born rule `prob` and
  post-measurement state `post`, one after another; a coin gives each side probability `1/2`.
* **Time.** A node costs its `c` classical steps, plus one step for a coin flip or a measurement.
  `time S` is the largest total over all branches (every run).
* **Purely classical algorithms** are the trees `Ctrl 0 Y`: with no qubits there is no measurement
  node. `cprob A E` is the probability of the event `E` for such a tree, with fair coins.
* **The NP problem** (GFE09 Theorem 1: "finding and certifying a solution to an NP problem F") is
  given, for the instance at hand, by its certificate verifier (`Verifier`): an output `y` is a
  certified solution when `accept y`, and checking it takes `cost y` steps (the theorem's `C(n)`
  bounds these). The joint system succeeds when it outputs an accepted `y` within `t` steps
  (`solvedWithin`).
* **The coin-flip algorithm** (GFE09 p. 2: "choose the outcome of the measurements randomly using a
  fair coin … fed into the same classical postprocessing algorithm … If the result is valid, output
  it and abort. Otherwise repeat") is `coinSim V t S k`: `k` trials, each running `S` with every
  measurement replaced by a fair coin (`Ctrl.coins`), stopped after `t` steps, followed by the
  verifier on the output (`trial`); it outputs `some y` for the first accepted `y`, and `none` if
  no trial succeeds. The number of trials is `⌈2^{δ+1} ln(1/p_f)⌉` (`trials`).
-/

namespace QCertBench.GFEUSELESS

open Matrix QCertBench.CIRCUIT QCertBench.QFT
open scoped InnerProductSpace

noncomputable section

universe u

/-! ## The geometric measure of entanglement (GFE09 p. 1) -/

/-- A one-qubit state vector: `v ∈ ℂ²` with `|v₀|² + |v₁|² = 1`. -/
def IsQubitState (v : Fin 2 → ℂ) : Prop :=
  ∑ c, ‖v c‖ ^ 2 = 1

/-- **The product state vectors `𝒫`** on `n` qubits: `|α⟩ = |v₀⟩ ⊗ ⋯ ⊗ |v_{n-1}⟩` (QFT's
`prodState`) with every `|v_q⟩` a one-qubit state (GFE09 p. 1: "the set of all product states"). -/
def productStates (n : ℕ) : Set (State n) :=
  {α | ∃ v : Fin n → Fin 2 → ℂ, (∀ q, IsQubitState (v q)) ∧ α = prodState v}

/-- `sup_{α ∈ 𝒫} |⟨α|Ψ⟩|²`, the largest overlap of `|Ψ⟩` with a product state (`sSup` in `ℝ`). -/
def maxOverlap {n : ℕ} (Ψ : State n) : ℝ :=
  sSup ((fun α : State n => ‖⟪α, Ψ⟫_ℂ‖ ^ 2) '' productStates n)

/-- **The geometric measure of entanglement** (GFE09 p. 1):
`E_g(|Ψ⟩) = -log₂ sup_{α ∈ 𝒫} |⟨α|Ψ⟩|²`. -/
def geomMeasure {n : ℕ} (Ψ : State n) : ℝ :=
  -Real.logb 2 (maxOverlap Ψ)

/-! ## Local measurements (GFE09 p. 2) -/

/-- `|u_b⟩⟨u_b|` for the column `|u_b⟩` of a `2 × 2` unitary `u`. -/
def colProj (u : unitaryGroup (Fin 2) ℂ) (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => (u : Matrix (Fin 2) (Fin 2) ℂ) i b * star ((u : Matrix (Fin 2) (Fin 2) ℂ) j b)

/-- **Measuring qubit `q` in the basis `|u_0⟩, |u_1⟩`**: outcome `b` has the projection
`|u_b⟩⟨u_b|` on qubit `q` and the identity on the other qubits (CIRCUIT's `embed` on QFT's
`wire1 q`). A single-qubit projective measurement with two outcomes. -/
def measOp {n : ℕ} (q : Fin n) (u : unitaryGroup (Fin 2) ℂ) (b : Fin 2) :
    State n →L[ℂ] State n :=
  act (embed (wire1 q) (op1 (colProj u b)))

/-! ## The classical computer with local measurements (GFE09 Theorem 1, Fig. 1) -/

/-- **A classical computer that can measure qubits of an `n`-qubit state**, with outputs in `Y`:
a finite tree. Every node first runs `c` classical steps.
* `done c y`: output `y`.
* `flip c k`: flip a fair coin `b` and continue with `k b`.
* `meas c q u k`: measure qubit `q` in the basis `|u_0⟩, |u_1⟩`; on outcome `b` continue with
  `k b`. -/
inductive Ctrl (n : ℕ) (Y : Type u) : Type u
  | done (c : ℕ) (y : Y) : Ctrl n Y
  | flip (c : ℕ) (k : Fin 2 → Ctrl n Y) : Ctrl n Y
  | meas (c : ℕ) (q : Fin n) (u : unitaryGroup (Fin 2) ℂ) (k : Fin 2 → Ctrl n Y) : Ctrl n Y

namespace Ctrl

variable {n : ℕ} {Y : Type u}

/-- **No qubit is measured twice on a branch**, when the qubits in `M` have already been measured
(GFE09 p. 2: "up to `n` local single-qubit projective measurements"). -/
def Valid : Ctrl n Y → Finset (Fin n) → Prop
  | done _ _, _ => True
  | flip _ k, M => ∀ b, Valid (k b) M
  | meas _ q _ k, M => q ∉ M ∧ ∀ b, Valid (k b) (insert q M)

open Classical in
/-- **The probability of the event `E`** when the computer runs on the state `ψ`: the probability
that it ends with an output `y` after `T` steps such that `E y T`. A measurement has CIRCUIT's
Born probabilities `prob` and leaves CIRCUIT's state `post`; a coin has probability `1/2` on each
side. -/
def qprob : Ctrl n Y → State n → (Y → ℕ → Prop) → ℝ
  | done c y, _, E => if E y c then 1 else 0
  | flip c k, ψ, E => ∑ b, (1 / 2 : ℝ) * qprob (k b) ψ (fun y T => E y (c + 1 + T))
  | meas c q u k, ψ, E => ∑ b, CIRCUIT.prob (measOp q u) ψ b *
      qprob (k b) (post (measOp q u) ψ b) (fun y T => E y (c + 1 + T))

/-- **The running time on every run**: the largest number of steps over all branches. A node
costs its `c` classical steps, plus one for a coin flip or a measurement. -/
def time : Ctrl n Y → ℕ
  | done c _ => c
  | flip c k => c + 1 + max (time (k 0)) (time (k 1))
  | meas c _ _ k => c + 1 + max (time (k 0)) (time (k 1))

/-- **The same computer with every measurement replaced by a fair coin** (GFE09 p. 2: "choose the
outcome of the measurements randomly using a fair coin"). It has no qubits, so it is purely
classical. -/
def coins : Ctrl n Y → Ctrl 0 Y
  | done c y => done c y
  | flip c k => flip c fun b => coins (k b)
  | meas c _ _ k => flip c fun b => coins (k b)

open Classical in
/-- **The probability of the event `E` for a purely classical algorithm** (a tree with no qubits,
hence no measurement node), with fair coins. -/
def cprob : Ctrl 0 Y → (Y → ℕ → Prop) → ℝ
  | done c y, E => if E y c then 1 else 0
  | flip c k, E => ∑ b, (1 / 2 : ℝ) * cprob (k b) (fun y T => E y (c + 1 + T))
  | meas _ q _ _, _ => q.elim0

/-- `a` more classical steps before the first node. -/
def delay (a : ℕ) : Ctrl n Y → Ctrl n Y
  | done c y => done (a + c) y
  | flip c k => flip (a + c) k
  | meas c q u k => meas (a + c) q u k

end Ctrl

/-! ## The NP problem and the coin-flip algorithm (GFE09 Theorem 1 and its proof, p. 2) -/

/-- **The certificate verifier of the NP problem `F`** on the instance at hand: an output `y` is a
certified solution when `accept y`; checking it takes `cost y` classical steps. -/
structure Verifier (Y : Type u) where
  /-- Whether `y` is a certified solution. -/
  accept : Y → Bool
  /-- The number of steps the verifier takes on `y`. -/
  cost : Y → ℕ

/-- **The success of the joint system**: it outputs a certified solution within `t` steps. -/
def solvedWithin {Y : Type u} (V : Verifier Y) (t : ℕ) : Y → ℕ → Prop :=
  fun y T => V.accept y = true ∧ T ≤ t

/-- **The success of the classical algorithm**: it outputs a certified solution. -/
def outputsSolution {Y : Type u} (V : Verifier Y) : Option Y → ℕ → Prop :=
  fun o _ => ∃ y, o = some y ∧ V.accept y = true

/-- **One trial** of the coin-flip algorithm, then `next`: run the classical tree `A` with `r`
steps left. An output `y` reached in time is checked by the verifier: if accepted, output
`some y`; if not, go on with `next`. A run that would exceed the `r` steps is stopped after
them, and goes on with `next`. -/
def trial {Y : Type u} (V : Verifier Y) (next : Ctrl 0 (Option Y)) : Ctrl 0 Y → ℕ → Ctrl 0 (Option Y)
  | .done c y, r =>
      if c ≤ r then
        (if V.accept y then .done (c + V.cost y) (some y) else next.delay (c + V.cost y))
      else next.delay r
  | .flip c k, r =>
      if c + 1 ≤ r then .flip c (fun b => trial V next (k b) (r - (c + 1))) else next.delay r
  | .meas _ q _ _, _ => q.elim0

/-- **The coin-flip algorithm** with `k` trials (GFE09 p. 2): each trial runs the computer `S` with
fair coins in place of the measurement outcomes for at most `t` steps, and checks its output with
the verifier; the first accepted output is returned (`some y`), and `none` if every trial fails.
A purely classical algorithm. -/
def coinSim {n : ℕ} {Y : Type u} (V : Verifier Y) (t : ℕ) (S : Ctrl n Y) : ℕ → Ctrl 0 (Option Y)
  | 0 => .done 0 none
  | k + 1 => trial V (coinSim V t S k) S.coins t

/-- **The number of trials** `⌈2^{δ+1} ln(1/p_f)⌉` (GFE09 p. 2: "Set `k = 2^{δ+1} ln(1/p_f)`"). -/
def trials (δ p_f : ℝ) : ℕ :=
  ⌈(2 : ℝ) ^ (δ + 1) * Real.log (1 / p_f)⌉₊

end

end QCertBench.GFEUSELESS
