import Mathlib

/-!
# Variable-time amplitude amplification — frozen statement

This file is the trusted statement.  It formalizes

  A. M. Childs, R. Kothari, R. D. Somma, *Quantum algorithm for systems of
  linear equations with exponentially improved dependence on precision*,
  SIAM J. Comput. 46 (2017), arXiv:1511.02306,
  **Definition 20** (variable-time quantum algorithm) and
  **Theorem 21** (variable-time amplitude amplification, after
  Ambainis 2012, Theorem 1).

Nothing in this file is proved; `QCertBench.VTAAPORT.Main` proves
`QCertBench.VTAAPORT.Statement`.

## Port (item `VTAAPORT`, 2026-11-14)

This file is the Lean and Mathlib v4.35.0 port of item VTAA's frozen
`items/VTAA/lean/VTAA/Statement.lean` (Lean v4.31.0, Mathlib `fabf563a`,
SHA-256 `a3a01b8a10705f86a8bee12da68e508f8f1e543397674e5180c792874ef92828`),
made by the owner's decision of 2026-11-14.  Its definitions and its claim
are that file's, character for character.  Only the namespace (`VTAA`
becomes `QCertBench.VTAAPORT`), the module names in this docstring and this
paragraph differ; `items/VTAAPORT/ITEM.md` lists every difference.

## Model

* `H = H_C ⊗ H_F ⊗ H_W`, with `m` clock qubits `H_C = H_{C_1} ⊗ ⋯ ⊗ H_{C_m}`,
  one flag qubit `H_F`, and a finite work register `H_W` (any finite type
  `W` with a designated basis state `default`).  Stages are 0-indexed here:
  stage `j : Fin m` is the paper's `A_{j+1}`.
* **Oracles.**  For every stage, an *arbitrary* unitary `U j` on
  `H_{C_j} ⊗ H_F ⊗ H_W`.  The stage operator `A_j = stageOp (U j) j` is
  `U j` controlled on the clock qubits `0, …, j-1` all being `0` and acting
  as the identity on the remaining clock qubits (Definition 20, item 3).
  The `U j` are universally quantified and never implemented.
* **Query cost.**  `t j` is the query complexity of `A_j ⋯ A_0`; one use
  of `A_j` or `A_j⁻¹` costs `t j - t (j-1)`.  Oracle-independent
  unitaries and measurements are free (query model).
* **Algorithms.**  `Prog` is adaptive classical control over *fresh*
  runs: run a circuit (a word in `A_j`, `A_j⁻¹` and arbitrary
  oracle-independent unitaries) on `|0⟩`, measure a set of computational
  basis labels, and continue with an arbitrary classical function of the
  outcome.  `iterate` is an unbounded loop.  The output quantum state is
  the post-measurement state of the most recent measurement.
* **Semantics.**  `wp … n p post` is the expected value of `post` over the
  runs of `p` that finish within `n` steps (Born rule for every
  measurement).  The post-condition sees the classical result, the last
  post-measurement state, and the accumulated query cost.
* **Uniformity.**  In `Statement` the algorithm is chosen after the public
  data `(W, m, t, τ)` and *before* the oracles `U`, so it cannot depend on
  them; the constants `C, κ` are chosen before everything.

## Reading of Theorem 21

* `p_j = ‖C_j A_j ⋯ A_1|0⟩‖²`, `t_avg = √(∑ p_j t_j²)`,
  `p_succ = ‖F A|0⟩‖²`, `|succ⟩ = F A|0⟩ / ‖F A|0⟩‖` exactly as in (93)–(94).
* "Here we assume `t_avg` is known; alternatively, we can use any known
  upper bound on `t_avg`": the algorithm receives `τ` with `t_avg ≤ τ`.
* "query complexity `O((t_m + t_avg/√p_succ) poly(log t_m))` … produces
  the state `|succ⟩` with high probability, and outputs a bit indicating
  whether it was successful": with probability at least `2/3` the algorithm
  returns `true` with output state `|succ⟩` (up to a global phase) after at
  most `C (t_m + τ/√p_succ) log(t_m + 2)^κ` queries, and it never returns
  `true` with any other output state.
* Implicit hypotheses made explicit: `p_succ > 0` (otherwise `|succ⟩` is
  undefined), and every branch halts by the last stage, `∑ p_j = 1`
  (the setting of Ambainis's model, `H_m = H_c`; without it Theorem 21 is
  false: with `m = 1` and a stage that never sets its clock qubit,
  `t_avg = 0` and the bound would not depend on `p_succ`).
* Not formalized: the closing remark on gate efficiency.
-/

open Matrix
open scoped ComplexOrder

namespace QCertBench.VTAAPORT

noncomputable section

section Model

open Classical

variable (m : ℕ) (W : Type) [Fintype W] [DecidableEq W] [Inhabited W]

/-- Computational-basis labels of `H = H_C ⊗ H_F ⊗ H_W`. -/
abbrev Idx := (Fin m → Fin 2) × Fin 2 × W

/-- Labels of `H_{C_j} ⊗ H_F ⊗ H_W`, the registers one stage acts on. -/
abbrev LocalIdx := Fin 2 × Fin 2 × W

/-- (Unnormalized) state vectors on `H`. -/
abbrev State := Idx m W → ℂ

variable {m W}

/-- The all-zeros basis label. -/
def zeroIdx : Idx m W := (fun _ => 0, 0, default)

/-- The all-zeros state `|0⟩_H`. -/
def ket0 : State m W := fun i => if i = zeroIdx then 1 else 0

/-- Stage operator `A_j` (Definition 20, item 3): the local unitary `U`
on `H_{C_j} ⊗ H_F ⊗ H_W`, controlled on clock qubits `0, …, j-1` being
`0`; it never changes the other clock qubits. -/
def stageOp (U : Matrix (LocalIdx W) (LocalIdx W) ℂ) (j : Fin m) :
    Matrix (Idx m W) (Idx m W) ℂ :=
  fun r s =>
    if ∀ i : Fin m, i < j → s.1 i = 0 then
      if ∀ i : Fin m, i ≠ j → r.1 i = s.1 i then U (r.1 j, r.2) (s.1 j, s.2) else 0
    else if r = s then 1 else 0

/-- `prefixOp U j = A_{j-1} ⋯ A_0` (the first `j` stages). -/
def prefixOp (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) :
    ℕ → Matrix (Idx m W) (Idx m W) ℂ
  | 0 => 1
  | j + 1 => (if h : j < m then stageOp (U ⟨j, h⟩) ⟨j, h⟩ else 1) * prefixOp U j

/-- Squared norm of the components of `v` with labels in `S`
(the Born probability of outcome "in `S`" for a unit vector `v`). -/
def weight (S : Set (Idx m W)) (v : State m W) : ℝ :=
  ∑ i, if i ∈ S then Complex.normSq (v i) else 0

/-- `p_j = ‖C_j A_j ⋯ A_1 |0⟩‖²`: probability of halting at stage `j`. -/
def haltProb (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (j : Fin m) : ℝ :=
  weight {i | i.1 j = 1} (prefixOp U (j.val + 1) *ᵥ ket0)

/-- Root-mean-square stopping time `t_avg = √(∑_j p_j t_j²)`. -/
def tAvg (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (t : Fin m → ℕ) : ℝ :=
  √(∑ j, haltProb U j * (t j : ℝ) ^ 2)

/-- The final state `A|0⟩ = A_m ⋯ A_1 |0⟩`. -/
def finalState (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) : State m W :=
  prefixOp U m *ᵥ ket0

/-- The flag projector `F` (onto `|1⟩` in `H_F`). -/
def flagProj (v : State m W) : State m W := fun i => if i.2.1 = 1 then v i else 0

/-- `p_succ = ‖F A|0⟩‖²`. -/
def pSucc (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) : ℝ :=
  weight {i | i.2.1 = 1} (finalState U)

/-- `|succ⟩ = F A|0⟩ / ‖F A|0⟩‖`. -/
def succState (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) : State m W :=
  (((√(pSucc U))⁻¹ : ℝ) : ℂ) • flagProj (finalState U)

/-- `t_m`, the query complexity of the whole algorithm `A`. -/
def tMax (t : Fin m → ℕ) : ℕ := Finset.univ.sup t

/-- Cost of one use of `A_j` (or `A_j⁻¹`): `t_j - t_{j-1}`, with `t_{-1} = 0`. -/
def stageCost (t : Fin m → ℕ) (j : Fin m) : ℕ :=
  t j - (if h : j.val = 0 then 0 else t ⟨j.val - 1, by omega⟩)

variable (m W) in
/-- Elementary steps of a circuit. -/
inductive Gate
  /-- The stage `A_j` (an oracle call). -/
  | query (j : Fin m)
  /-- Its inverse `A_j⁻¹` (an oracle call). -/
  | queryInv (j : Fin m)
  /-- Any oracle-independent unitary on `H` (free in the query model). -/
  | free (V : Matrix.unitaryGroup (Idx m W) ℂ)

/-- Matrix of a gate. -/
def Gate.toMatrix (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) :
    Gate m W → Matrix (Idx m W) (Idx m W) ℂ
  | .query j => stageOp (U j) j
  | .queryInv j => (stageOp (U j) j)ᴴ
  | .free V => V

/-- Query cost of a gate. -/
def Gate.cost (t : Fin m → ℕ) : Gate m W → ℕ
  | .query j => stageCost t j
  | .queryInv j => stageCost t j
  | .free _ => 0

variable (m W) in
/-- A circuit, applied head first. -/
abbrev Circuit := List (Gate m W)

/-- Matrix of a circuit (the head gate acts first). -/
def Circuit.toMatrix (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) :
    Circuit m W → Matrix (Idx m W) (Idx m W) ℂ
  | [] => 1
  | g :: c => Circuit.toMatrix U c * g.toMatrix U

/-- Query cost of a circuit. -/
def Circuit.cost (t : Fin m → ℕ) (c : Circuit m W) : ℕ := (c.map (Gate.cost t)).sum

variable (m W) in
/-- Adaptive classical control over fresh runs of circuits.
* `ret a` stops with classical result `a`;
* `measure c S k` runs `c` on `|0⟩`, measures whether the label lies in
  `S`, and continues with `k outcome`;
* `iterate body k` runs `body 0, body 1, …` until one returns `some b`,
  then continues with `k b`. -/
inductive Prog : Type → Type 1
  | ret {α : Type} (a : α) : Prog α
  | measure {α : Type} (c : Circuit m W) (S : Set (Idx m W)) (k : Bool → Prog α) : Prog α
  | iterate {α β : Type} (body : ℕ → Prog (Option β)) (k : β → Prog α) : Prog α

/-- Post-measurement state for outcome `b` of measuring `S` on `v`. -/
def collapse (S : Set (Idx m W)) (b : Bool) (v : State m W) : State m W :=
  let w : State m W := fun i => if (i ∈ S ↔ b = true) then v i else 0
  (((√(∑ i, Complex.normSq (w i)))⁻¹ : ℝ) : ℂ) • w

/-- Fuel-bounded expectation semantics.  `wp U t n p post last cost` is the
expected value of `post (result) (last post-measurement state)
(accumulated query cost)` over the runs of `p` finishing within `n` steps,
started with last state `last` and accumulated cost `cost`. -/
def wp (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (t : Fin m → ℕ) :
    ℕ → {α : Type} → Prog m W α → (α → Option (State m W) → ℕ → ℝ) →
      Option (State m W) → ℕ → ℝ
  | 0, _, _, _, _, _ => 0
  | _ + 1, _, .ret a, post, last, cost => post a last cost
  | n + 1, _, .measure c S k, post, _, cost =>
      let v := c.toMatrix U *ᵥ ket0
      let p := weight S v
      p * wp U t n (k true) post (some (collapse S true v)) (cost + c.cost t) +
        (1 - p) * wp U t n (k false) post (some (collapse S false v)) (cost + c.cost t)
  | n + 1, _, .iterate body k, post, last, cost =>
      wp U t n (body 0)
        (fun r last' cost' => match r with
          | some b => wp U t n (k b) post last' cost'
          | none => wp U t n (.iterate (fun i => body (i + 1)) k) post last' cost')
        last cost

/-- The output state is `|succ⟩` up to a global phase. -/
def IsSucc (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (last : Option (State m W)) :
    Prop :=
  ∃ ω : ℂ, ‖ω‖ = 1 ∧ last = some (ω • succState U)

end Model

open Classical in
/-- **Variable-time amplitude amplification** (Childs–Kothari–Somma 2017,
Theorem 21).  There are universal constants `C, κ` such that for every
public instance description `(W, m, t, τ)` there is one algorithm which,
for every choice of oracles `U` satisfying the hypotheses, returns `true`
with output `|succ⟩` within `C (t_m + τ/√p_succ) log(t_m+2)^κ` queries with
probability at least `2/3`, and never returns `true` with another output. -/
def Statement : Prop :=
  ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
  ∀ (W : Type) [Fintype W] [DecidableEq W] [Inhabited W] (m : ℕ) (t : Fin m → ℕ) (τ : ℝ),
    Monotone t →
    ∃ alg : Prog m W Bool,
    ∀ U : Fin m → Matrix.unitaryGroup (LocalIdx W) ℂ,
      let U' : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ := fun j => U j
      (∑ j, haltProb U' j = 1) →
      tAvg U' t ≤ τ →
      0 < pSucc U' →
      let bound : ℝ :=
        C * ((tMax t : ℝ) + τ / √(pSucc U')) * Real.log ((tMax t : ℝ) + 2) ^ κ
      (∃ n, (2 / 3 : ℝ) ≤ wp U' t n alg
          (fun flag last cost =>
            if flag = true ∧ (cost : ℝ) ≤ bound ∧ IsSucc U' last then 1 else 0)
          none 0) ∧
      (∀ n, wp U' t n alg
          (fun flag last _ => if flag = true ∧ ¬ IsSucc U' last then 1 else 0)
          none 0 = 0)

end

end QCertBench.VTAAPORT
