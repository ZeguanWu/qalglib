import QCertBench.SSOHAM.Model
import QCertBench.SSOTIME.Model
import QCertBench.RANDDEPHASE.Statement
import QCertBench.RMWEAK.Statement

/-!
# SSOQLSP: the two QLSP algorithms of Subaşı–Somma–Orsucci in the Hamiltonian-evolution model (definitions)

Item `SSOQLSP` (`items/SSOQLSP/ITEM.md`), library block `ssoqlsp` (library version 2026-11-22, wave 10), the target of
family `SSOQLSP`. This file only defines; `QCertBench.SSOQLSP.Statement` states the item's claims. It builds on the
frozen definitions of items `SSOHAM` (the Hamiltonians, the eigenpath, the gap bound, the schedule), `SSOTIME` (the
uniform time and the law of independent times), `RANDDEPHASE` (the random-time map) and `RMWEAK` (the states of the
method), which it does not change.

## Source

Y. Subaşı, R. D. Somma, D. Orsucci, *Quantum algorithms for systems of linear equations inspired by adiabatic quantum
computing*, PRL 122, 060504 (2019), arXiv:1805.10549**v2** (library source `SSO19`). Checked on 2026-11-23 against the
TeX source of v2 and the layout text of its PDF; equation numbers are the PDF's.

* p. 2: "the goal is to prepare a mixed state `ρ_x` such that the trace distance satisfies
  `(1/2) Tr|ρ_x − |x⟩⟨x|| ≤ ε`. (2)"
* p. 3, the first algorithm: "At each step `j = 1, …, q`, we evolve with the Hamiltonian `H(s^j)` for a random time
  `t^j`. The evolution time can be sampled from the uniform distribution `t^j ∈ [0, 2π/Δ*(s^j)]` [BKS09, CXS14] and
  satisfies `⟨t^j⟩ = π/(Δ*(s^j))`. The time complexity of this algorithm is `T := ∑_{j=1}^q ⟨t^j⟩` and in Supp. Mat. we
  show `T = O(κ² log(κ)/ε)`. (9) Note that, in each run, the overall evolution time is always bounded by `2T`. Our
  first algorithm then uses the RM to prepare a mixed state `ρ_x` that satisfies Eq. (2), after discarding the
  ancilla." The pseudocode: "Given condition number `κ` and precision `ε`: — Compute `v_a` and `v_b`. Set
  `q = Θ(log²(κ)/ε)`, `δ = (v_b − v_a)/q` — For `j = 1, …, q`, let `v^j = v_a + jδ`, `s^j = s(v^j)`, and `t^j` be sampled
  from the uniform distribution `[0, 2π/Δ*(s^j)]` — Apply `e^{−it^qH(s^q)} … e^{−it^1H(s^1)}` to `|b̄⟩`, discard the
  ancilla."
* p. 3, before the pseudocode: "a sequence of `q` projective measurements of `|x(s^j)⟩`, starting from `|x(0)⟩`, will
  produce `|x(1)⟩` with probability `1 − O(ε)`"; Eq. (8): "`1 − |⟨x(s^j)|x(s^{j+1})⟩|² = O(ε/q)`".
* p. 3, the second algorithm: "If we initialize our quantum computer in `|0⟩ ⊗ |x(0)⟩`, a sequence of perfect
  projective measurements of the eigenstates of `H′(s)` at sufficiently close points will allow us to prepare
  `|0⟩ ⊗ |x(1)⟩` with sufficiently high probability. The relevant spectral gap is now bounded by `√Δ*(s) > 0`."; "At
  each step, we now need to evolve with the Hamiltonian `H′(s^j)` for a random time `t^j`. This time can be sampled from
  the uniform distribution `t^j ∈ [0, 2π/√Δ*(s^j)]`. The time complexity of this algorithm is `T := ∑_{j=1}^q ⟨t^j⟩`
  and, in Supp. Mat., we show `T = O(κ log(κ)/ε)`. (12) After discarding the two ancilla qubits, the final state is
  `ρ_x` and satisfies Eq. (2)." "The pseudocode for this algorithm follows from the previous one by replacing
  `Δ*(s^j)` with `√Δ*(s^j)`, `H(s)` with `H′(s)`, and `|b̄⟩` with `|0⟩ ⊗ |b̄⟩`, in the second and third lines."
* Supp. p. 8, "Special Case: `A > 0`": "The Hamiltonians for our two algorithms can be modified by simply replacing
  `A(s)` in Eqs. (3) and (10) by the one in Eq. (36). … As a result, the QLSP for `A > 0` can be solved with the same
  time complexity as in the general case, albeit using one fewer ancilla qubit and even a simpler Hamiltonian."

## Model (each point is a reading choice in `ITEM.md`)

* **The Hamiltonian-evolution model** (BKS09 §II B; family `SSOQLSP`'s design note). A program (`RMProg`) is: a number
  of steps `q`, a Hamiltonian `H_j` and a time bound `τ_j` for each step `j = 1, …, q`, and a pure start state. A run
  draws the times `t^1, …, t^q` independently, `t^j` uniformly from `[0, τ_j]` (item `SSOTIME`'s `timesLaw`, the
  product of its `uniformTime` laws), and applies `U = e^{−it^qH_q} ⋯ e^{−it^1H_1}` (item `DUHAMEL`'s `evol`) to the
  start state. The evolutions are the primitives; the cost of a run is its total evolution time `∑_j t^j`.
* **The output** is the state of the register averaged over the runs, `E_t[U|ψ₀⟩⟨ψ₀|U†]`, a Bochner integral of
  matrices over the law of the times (the matrices carry the `L2` operator norm, as in item `RANDDEPHASE`); the
  algorithm's `ρ_x` discards the ancillas with item `DENSITY`'s partial trace over the first qubits, `trA`, because
  the ancillas come first (`Z ⊗ 1`, `σ^± ⊗ ·`).
* **The two algorithms** use item `SSOHAM`'s grid `s^j = s(v_a + jδ)`, `q = ⌈4(L*)²/ε⌉`, `δ = (v_b − v_a)/q`
  (issues SSO-4, SSO-9): the first `H(s^j)` with `τ_j = 2π/Δ*(s^j)`, the second `H′(s^j)` with `τ_j = 2π/√Δ*(s^j)`.
  The schedule (`q`, `τ_j`) depends only on `κ` and `ε`; `A` and `b` enter only through the Hamiltonians and the start.
* **The start** is `|x(0)⟩ = |−⟩|b⟩`, resp. `|0⟩|x(0)⟩`, as SSO19's text says, not the pseudocode's `|b̄⟩`, resp.
  `|0⟩|b̄⟩`, which is orthogonal to it (issue SSO-10). For `A > 0` it is `|b⟩ = |x(0)⟩`, resp. `|0⟩|b⟩`.
* **The `A > 0` variants** (Supp. p. 8): item `SSOHAM`'s `Hpos`, `Hpos'` (`A(s) = (1 − s)1 + sA`, `|b⟩` for `|b̄⟩`) on
  `n`, resp. `1 + n` qubits, with the same schedule; no ancilla, resp. one.
-/

namespace QCertBench.SSOQLSP

open Matrix MeasureTheory QCertBench.CIRCUIT
open QCertBench.DENSITY (ketbra trA)
open QCertBench.SSOHAM (H H' Hpos Hpos' gapStar qSteps sGrid)
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N n : ℕ}

/-! ## Programs of the randomization method in the Hamiltonian-evolution model -/

/-- **A program of the randomization method** (BKS09 §II B; SSO19 p. 3): `q` steps; at step `j = 1, …, q` the
register evolves under `ham j` for a time drawn independently and uniformly from `[0, tmax j]`; the register starts in
the pure state `init`. Only `ham j` and `tmax j` for `j = 1, …, q` are used. -/
structure RMProg (N : ℕ) where
  /-- The number of steps `q`. -/
  q : ℕ
  /-- The Hamiltonian `H_j` of step `j`. -/
  ham : ℕ → Op N
  /-- The time of step `j` is uniform on `[0, tmax j]`. -/
  tmax : ℕ → ℝ
  /-- The start state. -/
  init : State N

/-- `e^{−iu_kH_k} ⋯ e^{−iu_1H_1}` (`1` for `k = 0`), with item `DUHAMEL`'s `evol H t = e^{−itH}`. -/
def evolUpTo (Hs : ℕ → Op N) (u : ℕ → ℝ) : ℕ → Op N
  | 0 => 1
  | k + 1 => DUHAMEL.evol (Hs (k + 1)) (u (k + 1)) * evolUpTo Hs u k

namespace RMProg

variable (P : RMProg N)

/-- **The law of a run**: the times `(t^1, …, t^q)` drawn independently, `t^j` uniform on `[0, τ_j]` (item `SSOTIME`'s
`timesLaw`). -/
def law : Measure (Finset.Icc 1 P.q → ℝ) :=
  SSOTIME.timesLaw P.tmax P.q

/-- The time of step `j` in the run `t` (`0` outside `1, …, q`). -/
def stepTime (t : Finset.Icc 1 P.q → ℝ) (j : ℕ) : ℝ :=
  if h : j ∈ Finset.Icc 1 P.q then t ⟨j, h⟩ else 0

/-- **The evolution of a run**: `U = e^{−it^qH_q} ⋯ e^{−it^1H_1}`. -/
def runUnitary (t : Finset.Icc 1 P.q → ℝ) : Op N :=
  evolUpTo P.ham (P.stepTime t) P.q

/-- The state after the run `t`: `U|ψ₀⟩⟨ψ₀|U†`. -/
def runState (t : Finset.Icc 1 P.q → ℝ) : Op N :=
  P.runUnitary t * ketbra P.init * (P.runUnitary t)ᴴ

/-- **The output of the program**: the state averaged over the runs, `E_t[U|ψ₀⟩⟨ψ₀|U†]`. -/
def output : Op N :=
  ∫ t, P.runState t ∂P.law

/-- **The cost of a run**: its total evolution time `∑_j t^j`. -/
def runTime (t : Finset.Icc 1 P.q → ℝ) : ℝ :=
  ∑ j, t j

/-- **The expected cost**: the expected total evolution time over the runs. -/
def expectedTime : ℝ :=
  ∫ t, P.runTime t ∂P.law

/-- The program is one of the model (family `SSOQLSP`'s design note): every Hamiltonian `H_1, …, H_q` is Hermitian
with norm at most `1` (so evolution time is the cost), and every time bound is positive. -/
def WellFormed : Prop :=
  ∀ j ∈ Finset.Icc 1 P.q, (P.ham j).IsHermitian ∧ ‖P.ham j‖ ≤ 1 ∧ 0 < P.tmax j

end RMProg

/-! ## The two algorithms (p. 3) -/

/-- **Algorithm 1** (p. 3), on `1 + n` qubits, the ancilla first: `q = ⌈4(L*)²/ε⌉` steps; step `j` evolves under
`H(s^j)` for a time uniform on `[0, 2π/Δ*(s^j)]`; start `|x(0)⟩ = |−⟩|b⟩` (issue SSO-10). -/
def alg1 (κ ε : ℝ) (A : Op n) (b : State n) : RMProg (1 + n) where
  q := qSteps κ ε
  ham j := H A b (sGrid κ ε j)
  tmax j := 2 * Real.pi / gapStar κ (sGrid κ ε j)
  init := tensor ONEBITTELE.minus b

/-- **The output `ρ_x` of algorithm 1**: the ancilla discarded. -/
def out1 (κ ε : ℝ) (A : Op n) (b : State n) : Op n :=
  trA (alg1 κ ε A b).output

/-- **Algorithm 2** (p. 3), on `1 + (1 + n)` qubits, the two ancillas first: the schedule of algorithm 1; step `j`
evolves under `H′(s^j)` for a time uniform on `[0, 2π/√Δ*(s^j)]`; start `|0⟩|x(0)⟩ = |0⟩|−⟩|b⟩` (issue SSO-10). -/
def alg2 (κ ε : ℝ) (A : Op n) (b : State n) : RMProg (1 + (1 + n)) where
  q := qSteps κ ε
  ham j := H' A b (sGrid κ ε j)
  tmax j := 2 * Real.pi / Real.sqrt (gapStar κ (sGrid κ ε j))
  init := tensor (ket (0 : Qubits 1)) (tensor ONEBITTELE.minus b)

/-- **The output `ρ_x` of algorithm 2**: the two ancillas discarded. -/
def out2 (κ ε : ℝ) (A : Op n) (b : State n) : Op n :=
  trA (trA (alg2 κ ε A b).output)

/-! ## The `A > 0` variants (Supp. p. 8, Eq. (36)) -/

/-- **Algorithm 1 for `A > 0`**, on `n` qubits (no ancilla): `H(s^j)` with `A(s) = (1 − s)1 + sA`, the schedule of
algorithm 1, start `|b⟩ = |x(0)⟩`. -/
def alg1pos (κ ε : ℝ) (A : Op n) (b : State n) : RMProg n where
  q := qSteps κ ε
  ham j := Hpos A b (sGrid κ ε j)
  tmax j := 2 * Real.pi / gapStar κ (sGrid κ ε j)
  init := b

/-- **The output `ρ_x` of algorithm 1 for `A > 0`**. -/
def out1pos (κ ε : ℝ) (A : Op n) (b : State n) : Op n :=
  (alg1pos κ ε A b).output

/-- **Algorithm 2 for `A > 0`**, on `1 + n` qubits (one ancilla): `H′(s^j)` with `A(s) = (1 − s)1 + sA`, the schedule
of algorithm 2, start `|0⟩|b⟩`. -/
def alg2pos (κ ε : ℝ) (A : Op n) (b : State n) : RMProg (1 + n) where
  q := qSteps κ ε
  ham j := Hpos' A b (sGrid κ ε j)
  tmax j := 2 * Real.pi / Real.sqrt (gapStar κ (sGrid κ ε j))
  init := tensor (ket (0 : Qubits 1)) b

/-- **The output `ρ_x` of algorithm 2 for `A > 0`**: the ancilla discarded. -/
def out2pos (κ ε : ℝ) (A : Op n) (b : State n) : Op n :=
  trA (alg2pos κ ε A b).output

end

end QCertBench.SSOQLSP
