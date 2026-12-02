import QCertBench.SSOQLSP.Statement
import QCertBench.SSOORACLE.Statement
import QCertBench.TAYLORGATES.Statement

/-!
# SSOSIM: the gate-based second algorithm of SSO19 — error, queries and gates (statement)

Item `SSOSIM` (`items/SSOSIM/ITEM.md`), item 250 of the SSO job, a combined item for the library blocks `ssosim`
(layer 2: the error and the query count) and `ssogates` (layer 2b: the gate count) of family `SSOQLSP` (library
version 2026-11-28, wave 11). This file defines the gate-based algorithm and states the claims; it proves nothing.
Every definition below is part of the frozen statement.

## Source

Y. Subaşı, R. D. Somma, D. Orsucci, arXiv:1805.10549v2 (library source `SSO19`), checked on the PDF: main text
p. 4 ("Gate-based implementations": "`τ = O(t^j d)`", "query complexity, is then `Õ(Td)`", "a multiplicative
factor of order `n`", "`Õ(κd/ε)`"); Supp. p. 9 (the segments "for time `t^j/r` each", "`K = O(log(dT/ε)/log log
(dT/ε))`", "`r = O(dT)`", "`O(dTK)`", "`O(dTK(n + C_M))`", "`Õ(dκ/ε)` and `Õ(dκ(n + C_M)/ε)`"); p. 3 (the times
uniform on `[0, 2π/√Δ*(s^j)]`, "at most `2T`" per run). The simulation method is BCCKS15 (arXiv:1412.4687v1)
through blocks `taylorgates` and TAYLORSIM. SSO19 asserts these counts; their proofs here are local derivations
(issues SSO-22, SSO-23, SSO-25; the owner's rule for the SSO job: a needed step a source asserts is proved).

## Model (each point is a reading choice in `ITEM.md`)

* **Algorithm 2 at `ε/2`** (block `ssosim` (C)): the schedule `s^1, …, s^q` of item SSOHAM with `ε/2`
  (`steps`, `sPt`), `τ_j = 2π/√Δ*(s^j)` (`tau`), as item SSOQLSP's `alg2 κ (ε/2)`.
* **The segments** (issue SSO-22 (a)): step `j` uses `r_j = ⌈2(d + 1)τ_j/ln 2⌉` segments (`segs`), each block
  `taylorgates`'s segment `S_t` (`TAYLORGATES.segT`) for the drawn time `t` of the step (each segment simulates
  `t/r_j`, every one compensated), for `H̃'(s^j) = ((d + 1)/16) ∑_l V_l(s^j)` (block `ssolcu` (49)): `m = 5` label
  qubits (32 unitaries), weight `α = (d + 1)/16` (`weight`); the order `K` is TAYLORSIM's `order (R ln 2) (ε/2)` with
  `R = ∑_j r_j` (`order`, `totalSegs`). The program shape and every count are the same for every run.
* **Calls replaced by programs over the oracles** (`repl`, `Impl.seg`): each controlled call of `select(H̃')`
  in a segment is replaced by a program `CS` and each controlled call of `select(H̃')†` by `CSi` (item MCGATE's
  `substW`, the substitution of item EIGFILTER with a shared register of clean work wires). `CS`, `CSi` and the
  start program are **any** programs with block `ssooracle`'s claims (4)–(5) at `s = s^j` (`IsSelect`,
  `IsStart`, bundled as `Impl`); such programs exist (`Implementable`, from item SSOORACLE). So the claims hold
  for every implementation of block `ssooracle`, not only for one.
* **The oracles and `M`** are block `ssooracle`'s (item SSOORACLE's `IsValXor`, HAMSIM's `IsPositionOracle`
  with `s = d`, `U_b|0⟩ = |b⟩`, `IsArith` for `M_x`, `M_y` at each `s^j` with `C_M`); universally quantified, never
  implemented; no controlled oracle call (issue SSO-20). A query is one call of a box.
* **Fresh ancillas per segment** (TAYLORSIM's model; issue SSO-24): before a segment the index register and the
  work wires are fresh in `|0⟩`; after it they are discarded (`segChan`). Preparing them is not a gate.
* **The output** (issue SSO-22 (b)–(c)): `ρ̃ = Tr_rest (S_q ∘ ⋯ ∘ S_1)(ρ₀)`, with `ρ₀` the start program's
  state and `S_j(σ) = τ_j⁻¹ ∫₀^{τ_j} Φ_{j,t}^{r_j}(σ) dt` the `r_j` segment channels averaged over the uniform time
  (a Bochner integral, `Impl.step`); everything but the `n` system qubits is discarded (`Impl.output`). Sampling
  the times is classical and not counted (issue SSO-22 (d)).
* **Counts of a run** (`Impl.calls`, `Impl.queries`, `Impl.gates`): the start program once, then `r_j` times the
  segment program of step `j` for the drawn time; gates are the elementary-gate instructions (one-qubit gates
  included), calls are counted per box and way (item SSOORACLE's `gateCount`, AA's `Program.calls`).
* **Order of choice**: the constant `C` first; then `n, d, p, w, C_M`, the code, `κ, ε`, the circuits `M`, the
  implementation; then `A`, the positions, the oracles and `b`.
* **The promise on `A`**: item QLSP's `IsQLSPMatrix κ A`, as item SSOQLSP's `Algorithm2` (issue SSO-11); at most
  `d` nonzero entries per row is part of `IsPositionOracle (s := d)`.
* **Constants** (issue SSO-23): exact counts `30KR` (value and position oracles) and `12KR + 1` (`U_b`, `U_b†`),
  `42KR + 1` queries, at most `R(3K(4000(n + 1) + 70 C_M) + 480K + 80) + 2` gates; the bounds
  `C(dκ/ε) log²(12dκ/ε)` and `C(dκ(n + 1 + C_M)/ε) log²(12dκ/ε)`, each with its own `C`.

Auto-approved 2026-11-28 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.SSOSIM

open Matrix QCertBench.CIRCUIT QCertBench.Query
open QCertBench.DENSITY (ketbra kron trA trB IsDensity)
open QCertBench.TRACEDIST (traceDist)
open QCertBench.SSOORACLE (Box size access sys callCount gateCount GatesTwoQubit IsValXor IsArith gY selV Ubar
  padF)
open QCertBench.SSOLCU (gX IsU IsPad IsUx IsUy zt)
open QCertBench.QLSP (IsQLSPMatrix solState)
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## The parameters (they depend only on `d`, `κ`, `ε`) -/

/-- The number of steps `q` of algorithm 2 run with error `ε/2` (item SSOHAM's `qSteps κ (ε/2)`). -/
def steps (κ ε : ℝ) : ℕ :=
  SSOHAM.qSteps κ (ε / 2)

/-- The schedule point `s^j` of algorithm 2 run with error `ε/2` (item SSOHAM's `sGrid κ (ε/2) j`). -/
def sPt (κ ε : ℝ) (j : ℕ) : ℝ :=
  SSOHAM.sGrid κ (ε / 2) j

/-- `τ_j = 2π/√Δ*(s^j)`: the time of step `j` is uniform on `[0, τ_j]` (item SSOQLSP's `alg2 κ (ε/2)`). -/
def tau (κ ε : ℝ) (j : ℕ) : ℝ :=
  2 * Real.pi / Real.sqrt (SSOHAM.gapStar κ (sPt κ ε j))

/-- `r_j = ⌈2(d + 1)τ_j/ln 2⌉`, the number of segments of step `j` (issue SSO-22 (a)). -/
def segs (d : ℕ) (κ ε : ℝ) (j : ℕ) : ℕ :=
  ⌈2 * ((d : ℝ) + 1) * tau κ ε j / Real.log 2⌉₊

/-- `R = r_1 + ⋯ + r_q`, the number of segments of a run. -/
def totalSegs (d : ℕ) (κ ε : ℝ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 (steps κ ε), segs d κ ε j

/-- The truncation order `K`: item TAYLORSIM's `order (R ln 2) (ε/2)`. -/
def order (d : ℕ) (κ ε : ℝ) : ℕ :=
  TAYLORSIM.order (totalSegs d κ ε * Real.log 2) (ε / 2)

/-- The weight `(d + 1)/16` of each of the 32 unitaries of (49). -/
def weight (d : ℕ) : ℝ :=
  ((d : ℝ) + 1) / 16

/-! ## Programs over the oracles -/

/-- The programs over block `ssooracle`'s boxes (value oracle, position oracle, `U_b`) on `N` wires. -/
abbrev OProg (n p N : ℕ) : Type :=
  Program Box (size n p) access N

/-- The symbols of item TAYLORSIM's segment programs for a box `select(H)` on `5 + sys n` qubits. -/
abbrev SegSym (n : ℕ) : ℕ → Type :=
  QSym TAYLORSIM.Box (TAYLORSIM.size 5 (sys n)) TAYLORSIM.access

/-- **The replacement of a segment's symbols**, on the symbol's wires and `wk` shared work wires (item MCGATE's
`substW`): an elementary gate stays itself; a controlled call of `select(H)` becomes `CS`, a controlled call of
`select(H)†` becomes `CSi`; uncontrolled calls, which a segment never makes (block `taylorgates` (1)), become the
empty program. -/
def repl {n p wk : ℕ} (CS CSi : OProg n p ((1 + (5 + sys n)) + wk)) : ∀ k, SegSym n k → OProg n p (k + wk)
  | _, .inl g => [⟨.inl g, Fin.castAddEmb wk⟩]
  | _, .inr ⟨_, .fwd⟩ => []
  | _, .inr ⟨_, .inv _⟩ => []
  | _, .inr ⟨_, .ctrl _⟩ => CS
  | _, .inr ⟨_, .ctrlInv _ _⟩ => CSi

/-- **Block `ssooracle` (5), the start program**: one call of `U_b`, two gates on at most two qubits each, and from
`|0⟩` the state `|0⟩|x(0)⟩|0̃⟩ = |0⟩|−⟩|b⟩|0̃⟩` (item SSOORACLE's `StartProgram`). -/
def IsStart {n p : ℕ} (SP : OProg n p (sys n)) : Prop :=
  (∀ i c, Program.calls i c SP = if i = Box.ub ∧ c = Call.fwd then 1 else 0) ∧ gateCount SP = 2 ∧
    GatesTwoQubit SP ∧
    ∀ (O : ∀ i, Op (size n p i)) (b : State n), act (O .ub) (ket 0) = b →
      act (Program.eval O SP) (ket 0) = tensor (tensor (ket 0 : State 1) (tensor ONEBITTELE.minus b)) (zt n)

/-- **Block `ssooracle` (4) at the point `s`, the controlled select and its inverse** (item SSOORACLE's
`ControlledSelect` for given programs): `CS` and `CSi` each make exactly the calls `callCount` (14, none
controlled), have at most `4000(n + 1) + 70 C_M` gates, all on at most two qubits, and for every Hermitian `A`, all
oracles and every `b` there are `U_x`, `U_y` as (37) and (38) for the padding `padF d pos` such that `CS` and `CSi`
implement `controlled(select)` and `controlled(select†)` of the 32 unitaries `V_l(s)` with clean work. -/
def IsSelect (n d p CM : ℕ) (code : Sparse.ValueCode p) (s : ℝ) {wk : ℕ}
    (CS CSi : OProg n p ((1 + (5 + sys n)) + wk)) : Prop :=
  (∀ i c, Program.calls i c CS = callCount i c) ∧ (∀ i c, Program.calls i c CSi = callCount i c) ∧
    gateCount CS ≤ 4000 * (n + 1) + 70 * CM ∧ gateCount CSi ≤ 4000 * (n + 1) + 70 * CM ∧
    GatesTwoQubit CS ∧ GatesTwoQubit CSi ∧
    ∀ (A : Op n) (pos : Qubits n → Qubits n → Qubits n) (O : ∀ i, Op (size n p i)) (b : State n),
      A.IsHermitian → IsValXor code A (O .val) → Sparse.IsPositionOracle (s := d) A pos (O .pos) →
      IsU (O .ub) → act (O .ub) (ket 0) = b →
        ∃ Ux Uy : Op ((1 + n) + SSOLCU.L n), IsU Ux ∧ IsU Uy ∧ IsPad d A s (padF d pos) ∧
          IsUx d A s (padF d pos) gX Ux ∧ IsUy d A s (padF d pos) Uy ∧
          MCGATE.CleanImpl (interp O) CS (controlled (selV Ux Uy (Ubar (O .ub)))) ∧
          MCGATE.CleanImpl (interp O) CSi (controlled (selV Ux Uy (Ubar (O .ub)))ᴴ)

/-- **The public data** (blocks `ssooracle` and `ssosim` (C)): `1 ≤ d ≤ 2^n`, `κ ≥ 1`, `0 < ε < 1`, and for every
schedule point `s^j` arithmetic circuits `M_x(j)`, `M_y(j)` of at most `C_M` two-qubit gates (issue SSO-21). -/
def Data (n d p w CM : ℕ) (code : Sparse.ValueCode p) (κ ε : ℝ)
    (Mx My : ℕ → Circuit Gate (((1 + 1 + p) + 1) + w)) : Prop :=
  1 ≤ d ∧ d ≤ 2 ^ n ∧ 1 ≤ κ ∧ 0 < ε ∧ ε < 1 ∧
    ∀ j ∈ Finset.Icc 1 (steps κ ε),
      IsArith code (sPt κ ε j) gX CM (Mx j) ∧ IsArith code (sPt κ ε j) gY CM (My j)

/-- **An implementation of block `ssooracle`'s programs**: the start program, and for each step `j` a controlled
select `CS j` and its inverse `CSi j` with `wk j` work wires. -/
structure Impl (n p : ℕ) where
  /-- The start program. -/
  start : OProg n p (sys n)
  /-- The work wires of the select programs of step `j`. -/
  wk : ℕ → ℕ
  /-- The controlled select of step `j`. -/
  CS : ∀ j, OProg n p ((1 + (5 + sys n)) + wk j)
  /-- The controlled inverse select of step `j`. -/
  CSi : ∀ j, OProg n p ((1 + (5 + sys n)) + wk j)

/-- **One segment as a channel on the system**: the index register (`a` qubits) and the two work registers fresh
in `|0⟩`, the unitary `U`, then everything but the system (`s` qubits) discarded. -/
def segChan {a s w w' : ℕ} (U : Op (((a + s) + w) + w')) (σ : Op s) : Op s :=
  trA (trB (trB (U * kron (kron (kron (ketbra (ket (0 : Qubits a))) σ) (ketbra (ket (0 : Qubits w))))
    (ketbra (ket (0 : Qubits w'))) * Uᴴ)))

namespace Impl

variable {n p : ℕ} (I : Impl n p)

/-- The implementation meets block `ssooracle`'s claims: (5) for the start program, (4) at `s = s^j` for the
select programs of every step `j = 1, …, q`. -/
def IsValid (d CM : ℕ) (code : Sparse.ValueCode p) (κ ε : ℝ) : Prop :=
  IsStart I.start ∧ ∀ j ∈ Finset.Icc 1 (steps κ ε), IsSelect n d p CM code (sPt κ ε j) (I.CS j) (I.CSi j)

/-- **The segment program of step `j` for the drawn time `t`**: block `taylorgates`'s `S_t` for `2^5` unitaries of
weight `(d + 1)/16`, order `K`, `r_j` segments, with its calls replaced by `CS j` and `CSi j`. Wires: the index
register, the system `sys n`, the work wires of `S_t`, the `wk j` work wires of the select programs. -/
def seg (d : ℕ) (κ ε : ℝ) (j : ℕ) (t : ℝ) :
    OProg n p (((TAYLORSIM.anc (order d κ ε) 5 + sys n) + TAYLORGATES.work (order d κ ε) 5) + I.wk j) :=
  MCGATE.substW (repl (I.CS j) (I.CSi j))
    (TAYLORGATES.segT 5 (sys n) (order d κ ε) (segs d κ ε j) (weight d) t)

/-- **Step `j`** (issue SSO-22): the `r_j` segment channels for the drawn time `t`, averaged over `t` uniform on
`[0, τ_j]`: `S_j(σ) = τ_j⁻¹ ∫₀^{τ_j} Φ_{j,t}^{r_j}(σ) dt`, when the boxes are `O`. -/
def step (d : ℕ) (κ ε : ℝ) (O : ∀ i, Op (size n p i)) (j : ℕ) (σ : Op (sys n)) : Op (sys n) :=
  (tau κ ε j)⁻¹ • ∫ t in (0 : ℝ)..tau κ ε j, (segChan (Program.eval O (I.seg d κ ε j t)))^[segs d κ ε j] σ

/-- **The output `ρ̃` of the gate-based algorithm**: the start program from `|0⟩`, steps `1, …, q`, then all qubits
but the `n` system qubits discarded (`Tr_rest`: the registers `R₂q₃q₄`, then the two ancillas of `H'`). -/
def output (d : ℕ) (κ ε : ℝ) (O : ∀ i, Op (size n p i)) : Op n :=
  trA (trA (trB (RMWEAK.state (I.step d κ ε O) (Program.run O I.start (ket 0)) (steps κ ε))))

/-- The calls of box `i` in the way `c` in the run with times `t` (`t j` the time of step `j`). -/
def calls (d : ℕ) (κ ε : ℝ) (t : ℕ → ℝ) (i : Box) (c : Call) : ℕ :=
  Program.calls i c I.start +
    ∑ j ∈ Finset.Icc 1 (steps κ ε), segs d κ ε j * Program.calls i c (I.seg d κ ε j (t j))

/-- The queries (calls of any box, any way) in the run with times `t`. -/
def queries (d : ℕ) (κ ε : ℝ) (t : ℕ → ℝ) : ℕ :=
  Program.queries I.start +
    ∑ j ∈ Finset.Icc 1 (steps κ ε), segs d κ ε j * Program.queries (I.seg d κ ε j (t j))

/-- The elementary gates in the run with times `t`. -/
def gates (d : ℕ) (κ ε : ℝ) (t : ℕ → ℝ) : ℕ :=
  gateCount I.start + ∑ j ∈ Finset.Icc 1 (steps κ ε), segs d κ ε j * gateCount (I.seg d κ ε j (t j))

end Impl

/-- The calls of a run for order `K` and `R` segments: `12KR` value, `9KR + 9KR` position, `(6KR + 1) + 6KR` of
`U_b`, none other; so `30KR` calls of `O_A` (its two oracles and `O_pos†`) and `12KR + 1` of `U_b` and `U_b†`. -/
def runCallCount (K R : ℕ) : Box → Call → ℕ
  | .val, .fwd => 12 * K * R
  | .pos, .fwd => 9 * K * R
  | .pos, .inv => 9 * K * R
  | .ub, .fwd => 6 * K * R + 1
  | .ub, .inv => 6 * K * R
  | _, _ => 0

/-! ## The claims -/

/-- **The programs of block `ssooracle` exist for the data** (item SSOORACLE's statement at each `s^j`): so the
claims below, which hold for every implementation, are about an algorithm that exists. -/
def Implementable : Prop :=
  ∀ (n d p w CM : ℕ) (code : Sparse.ValueCode p) (κ ε : ℝ) (Mx My : ℕ → Circuit Gate (((1 + 1 + p) + 1) + w)),
    Data n d p w CM code κ ε Mx My → ∃ I : Impl n p, I.IsValid d CM code κ ε

/-- **Block `ssosim`** (SSO19 main text p. 4, Supp. p. 9; issues SSO-22, SSO-23): there is `C > 0`, chosen before
every other quantity, such that for all data, every implementation of block `ssooracle`, every `A` with the QLSP
promise, every unit `b` and all oracles:
(1) `ρ̃` is a density operator and `½‖ρ̃ − |x⟩⟨x|‖₁ ≤ ε` (Eq. (2) for the gate-based algorithm);
(2) every run makes exactly the calls `runCallCount K R` (`30KR` of `O_A`, `12KR + 1` of `U_b` and `U_b†`), so
`42KR + 1` queries, with `R ≤ 2(d + 1)∑_j τ_j/ln 2 + q` and `∑_j τ_j = 2T₂` for the expected time `T₂` of block
`ssoqlsp` (3) at `ε/2` (SSO19: `r = O(dT)`, `O(dTK)` uses of each);
(3) `42KR + 1 ≤ C (dκ/ε) log²(12dκ/ε)` (SSO19: `Õ(dκ/ε)`). -/
def Ssosim : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n d p w CM : ℕ) (code : Sparse.ValueCode p) (κ ε : ℝ) (Mx My : ℕ → Circuit Gate (((1 + 1 + p) + 1) + w))
      (I : Impl n p), Data n d p w CM code κ ε Mx My → I.IsValid d CM code κ ε →
      ∀ (A : Op n) (pos : Qubits n → Qubits n → Qubits n) (O : ∀ i, Op (size n p i)) (b : State n),
        IsQLSPMatrix κ A → ‖b‖ = 1 → IsValXor code A (O .val) →
        Sparse.IsPositionOracle (s := d) A pos (O .pos) → IsU (O .ub) → act (O .ub) (ket 0) = b →
          IsDensity (I.output d κ ε O) ∧
          traceDist (I.output d κ ε O) (ketbra (solState A b)) ≤ ε ∧
          (∀ (t : ℕ → ℝ) (i : Box) (c : Call),
            I.calls d κ ε t i c = runCallCount (order d κ ε) (totalSegs d κ ε) i c) ∧
          (∀ t : ℕ → ℝ, I.queries d κ ε t = 42 * order d κ ε * totalSegs d κ ε + 1) ∧
          (totalSegs d κ ε : ℝ) ≤
            2 * ((d : ℝ) + 1) * (∑ j ∈ Finset.Icc 1 (steps κ ε), tau κ ε j) / Real.log 2 + steps κ ε ∧
          ∑ j ∈ Finset.Icc 1 (steps κ ε), tau κ ε j = 2 * (SSOQLSP.alg2 κ (ε / 2) A b).expectedTime ∧
          ((42 * order d κ ε * totalSegs d κ ε + 1 : ℕ) : ℝ) ≤
            C * ((d : ℝ) * κ / ε) * Real.log (12 * d * κ / ε) ^ 2

/-- **Block `ssogates`** (SSO19 Supp. p. 9; issues SSO-23, SSO-24): there is `C > 0`, chosen before every other
quantity, such that for all data and every implementation of block `ssooracle`: every gate of the start program and
of every segment program acts on at most two qubits, and every run has at most
`R(3K G_sel + G_seg) + 2` gates with `G_sel = 4000(n + 1) + 70 C_M` (block `ssooracle` (4)) and
`G_seg = 480K + 80` (block `taylorgates` (2) with `m = 5`), hence at most `C (dκ(n + 1 + C_M)/ε) log²(12dκ/ε)`
(SSO19: `O(dTK(n + C_M))` and `Õ(dκ(n + C_M)/ε)`). -/
def Ssogates : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n d p w CM : ℕ) (code : Sparse.ValueCode p) (κ ε : ℝ) (Mx My : ℕ → Circuit Gate (((1 + 1 + p) + 1) + w))
      (I : Impl n p), Data n d p w CM code κ ε Mx My → I.IsValid d CM code κ ε →
        GatesTwoQubit I.start ∧
        (∀ j ∈ Finset.Icc 1 (steps κ ε), ∀ t : ℝ, GatesTwoQubit (I.seg d κ ε j t)) ∧
        ∀ t : ℕ → ℝ,
          I.gates d κ ε t ≤
            totalSegs d κ ε *
              (3 * order d κ ε * (4000 * (n + 1) + 70 * CM) + (480 * order d κ ε + 80)) + 2 ∧
          (I.gates d κ ε t : ℝ) ≤
            C * ((d : ℝ) * κ * ((n : ℝ) + 1 + CM) / ε) * Real.log (12 * d * κ / ε) ^ 2

/-- The statement of item `SSOSIM`: the programs exist, block `ssosim`, block `ssogates`. -/
def Statement : Prop :=
  Implementable ∧ Ssosim ∧ Ssogates

end

end QCertBench.SSOSIM
