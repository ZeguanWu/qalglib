import QCertBench.SSOLCU.Statement
import QCertBench.MCGATE.Statement
import QCertBench.HAMSIM.Sparse
import QCertBench.AA.Query

/-!
# SSOORACLE: the gate-based select of SSO19 from the oracles (statement)

Item `SSOORACLE` (`items/SSOORACLE/ITEM.md`), library block `ssooracle` (wave 11, family SSOQLSP; layers 2
and 2b of the SSO job). This file defines and states; it proves nothing.

## Source

Y. Subaşı, R. D. Somma, D. Orsucci, arXiv:1805.10549v2 (`SSO19`): main text p. 4; Supp. Eqs. (37)–(39),
(41)–(47) and the text between them (p. 8); the paragraph after (47) and `U_b̄ = H ⊗ U_b` (p. 9).

## Model (each point is a reading choice in `ITEM.md`)

* **Oracles** (Eqs. (41)–(42); universally quantified, never implemented; AGENTS.md rule 3): the value oracle
  in XOR form on `n + n + p` qubits (`IsValXor`, a public `p`-qubit code, HAMSIM's `ValueCode`, exact values,
  issue SSO-21); the position oracle, HAMSIM's `IsPositionOracle` with `s = d` (`1 ≤ d ≤ 2^n`; issue SSO-18);
  `U_b` with `U_b|0⟩ = |b⟩`. Access (`access`): the position oracle and `U_b` forward and inverse, the value
  oracle forward; no controlled call (issue SSO-20). A query is one call of a box (`Box`).
* **The arithmetic step `M`** (SSO19's `C_M`; hypothesis, issue SSO-21): for the fixed `s`, circuits `M_x`,
  `M_y` of at most `C_M` two-qubit gates on `(1 + 1 + p) + 1` wires and `w` work wires, acting on every valid
  code `z` and bits `β, τ` as a one-qubit unitary `R` on the target with clean work (`IsArith`), whose first
  column is `g(a)|0⟩ + √(1 − |a|)|1⟩` with `a = (−1)^β(1 − s)` if `τ = β` and `a = s·dec(z)` otherwise; `g = gX`
  (SSOLCU, the conjugate outside the root, issue SSO-15) for `M_x`, `g(a) = √(ā)` for `M_y`.
* **Programs** are AA's query programs (`Query.Program`) over CIRCUIT's gates and the boxes; gates count as
  `gateCount` and must act on at most two qubits (`GatesTwoQubit`, MCGATE's `TwoQubit` for the gate
  instructions, issue SSO-24). Work wires are clean (MCGATE's `CleanImpl`).
* **The select** of SSOLCU's 32 unitaries on the system `sys n = (1 + (1 + n)) + L n` (`selV`), with
  `U_b̄ = H ⊗ U_b` (`Ubar`), and its controlled versions (`controlled`, control first), as TAYLORSIM's segment
  calls them. The padding is `padF pos`: `F_{(β,j)} = {(1 − β, f(j, l)) : l < d} ∪ {(β, j)}` (issue SSO-16).
* **Order of choice**: `n, d, p`, the code, `s`, `C_M` and the circuits `M` first; then the programs; then `A`,
  the oracles and `b`. The counts hold for every oracle.

Auto-approved (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT QCertBench.Query
open QCertBench.DENSITY (kron)
open QCertBench.SSOLCU (L IsU csqrt gX qb zt Vterm unassoc IsPad IsUx IsUy)

noncomputable section

/-! ## Boxes and access -/

/-- The black boxes: the value oracle, the position oracle, `U_b`. -/
inductive Box
  | val
  | pos
  | ub
  deriving DecidableEq

/-- Box sizes: `n + n + p`, `n + n`, `n` qubits. -/
def size (n p : ℕ) : Box → ℕ
  | .val => n + n + p
  | .pos => n + n
  | .ub => n

/-- Access granted by SSO19 and used: inverse calls of the position oracle and of `U_b`; no controlled call. -/
def access : Box → Access
  | .val => { inverse := false, controlled := false }
  | .pos => { inverse := true, controlled := false }
  | .ub => { inverse := true, controlled := false }

/-- The calls of one controlled select (or its inverse): 4 value, 3 + 3 position, 2 + 2 of `U_b`. -/
def callCount : Box → Call → ℕ
  | .val, .fwd => 4
  | .pos, .fwd => 3
  | .pos, .inv => 3
  | .ub, .fwd => 2
  | .ub, .inv => 2
  | _, _ => 0

/-! ## Gate counts -/

/-- A symbol is an elementary gate. -/
def isGate {ι : Type} {sz : ι → ℕ} {acc : ι → Access} {j : ℕ} (g : QSym ι sz acc j) : Bool :=
  g.isLeft

/-- The number of elementary gates of a program. -/
def gateCount {ι : Type} {sz : ι → ℕ} {acc : ι → Access} {N : ℕ} (P : Program ι sz acc N) : ℕ :=
  Circuit.count (fun _ g => isGate g) P

/-- Every elementary gate of the program acts on at most two qubits. -/
def GatesTwoQubit {ι : Type} {sz : ι → ℕ} {acc : ι → Access} {N : ℕ} (P : Program ι sz acc N) : Prop :=
  ∀ i ∈ P, isGate i.gate = true → i.arity ≤ 2

/-! ## The oracles and the arithmetic step -/

/-- **Eq. (41)**: `O|j⟩|i⟩|z⟩ = |j⟩|i⟩|z ⊕ c_{ji}⟩` for every `z`, with `c_{ji}` a valid label of `A_{ji}`. -/
def IsValXor {n p : ℕ} (code : Sparse.ValueCode p) (A : Op n) (O : Op (n + n + p)) : Prop :=
  IsU O ∧ ∃ c : Qubits n → Qubits n → Qubits p, (∀ j i, code.Valid (c j i) ∧ code.dec (c j i) = A j i) ∧
    ∀ (j i : Qubits n) (z : Qubits p),
      act O (ket (Fin.append (Fin.append j i) z)) = ket (Fin.append (Fin.append j i) (fun k => z k + c j i k))

/-- The entry of `A(s)` in row half `β` and column half `τ`, from the value `v` of `A_{ji}`. -/
def entryS (s : ℝ) (β τ : Fin 2) (v : ℂ) : ℂ :=
  if τ = β then (-1 : ℂ) ^ (β : ℕ) * ((1 - s : ℝ) : ℂ) else (s : ℂ) * v

/-- The input label `|β⟩|τ⟩|z⟩` of `M`. -/
def mIn {p : ℕ} (β τ : Fin 2) (z : Qubits p) : Qubits (1 + 1 + p) :=
  Fin.append (Fin.append ![β] ![τ]) z

/-- **The arithmetic step** (SSO19's `M`, cost `C_M`; issue SSO-21): at most `C_M` two-qubit gates, and on every
valid code a one-qubit unitary `R` on the target, with clean work, whose first column is
`g(a)|0⟩ + √(1 − |a|)|1⟩`. -/
def IsArith {p w : ℕ} (code : Sparse.ValueCode p) (s : ℝ) (g : ℂ → ℂ) (CM : ℕ)
    (Mc : Circuit Gate (((1 + 1 + p) + 1) + w)) : Prop :=
  MCGATE.TwoQubit Mc ∧ Circuit.size Mc ≤ CM ∧
    ∀ (β τ : Fin 2) (z : Qubits p), code.Valid z →
      ∃ R : Matrix (Fin 2) (Fin 2) ℂ, R ∈ unitaryGroup (Fin 2) ℂ ∧
        R 0 0 = g (entryS s β τ (code.dec z)) ∧
        R 1 0 = ((Real.sqrt (1 - ‖entryS s β τ (code.dec z)‖) : ℝ) : ℂ) ∧
        ∀ u : Fin 2, act (Circuit.eval MCGATE.gateI Mc) (tensor (tensor (ket (mIn β τ z)) (ket ![u])) (ket 0)) =
          tensor (tensor (ket (mIn β τ z)) (act (op1 R) (ket ![u]))) (ket 0)

/-- `U_y`'s amplitude (Eq. (38)): `√(ā)` of the stored value `a` of `A(s)_{j'i'}`. -/
def gY (a : ℂ) : ℂ :=
  csqrt (star a)

/-! ## The select of SSOLCU's 32 unitaries -/

/-- The system of `H̃'(s)`: `a₁R₁R₂q₃q₄`, `(1 + (1 + n)) + L n` qubits. -/
abbrev sys (n : ℕ) : ℕ := (1 + (1 + n)) + L n

/-- `U_b̄ = H ⊗ U_b` (p. 9). -/
def Ubar {n : ℕ} (Ub : Op n) : Op (1 + n) :=
  kron (op1 hadamardMat) Ub

/-- **The select** `∑_l |l⟩⟨l| ⊗ V_l` of SSOLCU's 32 unitaries, labels `l : Qubits 5` first. -/
def selV {n : ℕ} (Ux Uy : Op ((1 + n) + L n)) (Ub : Op (1 + n)) : Op (5 + sys n) :=
  ∑ l : Qubits 5, kron (proj l) (unassoc (Vterm Ux Uy Ub l))

/-- **The padding** (issue SSO-16): `F_{(β,j)} = {(1 − β, f(j, l)) : l < d} ∪ {(β, j)}`. -/
def padF {n : ℕ} (d : ℕ) (pos : Qubits n → Qubits n → Qubits n) (x : Qubits (1 + n)) :
    Finset (Qubits (1 + n)) :=
  insert x ((Finset.univ.filter fun l : Qubits n => toNat l < d).image fun l =>
    Fin.append ![1 - x 0] (pos (fun i => x (Fin.natAdd 1 i)) l))

/-! ## The claims -/

/-- **The controlled select and its inverse** (Eqs. (37)–(47); issues SSO-15–SSO-21, SSO-24): for all public
data and arithmetic circuits `M_x`, `M_y` there are programs `CS`, `CSi` (with some clean work wires), each with
exactly the calls `callCount` (14, none controlled), at most `4000(n + 1) + 70 C_M` elementary gates, all on at
most two qubits, such that for every Hermitian `A`, all oracles as above and every `b`, there are unitaries
`U_x`, `U_y` acting as (37) (with `gX`) and (38) for the padding `padF d pos`, and `CS`, `CSi` implement
`controlled(select)` and `controlled(select†)` of the 32 unitaries `V_l(s)` with `U_b̄ = H ⊗ U_b`. -/
def ControlledSelect : Prop :=
  ∀ (n d p w CM : ℕ) (code : Sparse.ValueCode p) (s : ℝ) (Mx My : Circuit Gate (((1 + 1 + p) + 1) + w)),
    1 ≤ d → d ≤ 2 ^ n → IsArith code s gX CM Mx → IsArith code s gY CM My →
    ∃ (wk : ℕ) (CS CSi : Program Box (size n p) access ((1 + (5 + sys n)) + wk)),
      (∀ i c, Program.calls i c CS = callCount i c) ∧ (∀ i c, Program.calls i c CSi = callCount i c) ∧
      gateCount CS ≤ 4000 * (n + 1) + 70 * CM ∧ gateCount CSi ≤ 4000 * (n + 1) + 70 * CM ∧
      GatesTwoQubit CS ∧ GatesTwoQubit CSi ∧
      ∀ (A : Op n) (pos : Qubits n → Qubits n → Qubits n) (O : ∀ i, Op (size n p i)) (b : State n),
        A.IsHermitian → IsValXor code A (O .val) → Sparse.IsPositionOracle (s := d) A pos (O .pos) →
        IsU (O .ub) → act (O .ub) (ket 0) = b →
          ∃ Ux Uy : Op ((1 + n) + L n), IsU Ux ∧ IsU Uy ∧ IsPad d A s (padF d pos) ∧
            IsUx d A s (padF d pos) gX Ux ∧ IsUy d A s (padF d pos) Uy ∧
            MCGATE.CleanImpl (interp O) CS (controlled (selV Ux Uy (Ubar (O .ub)))) ∧
            MCGATE.CleanImpl (interp O) CSi (controlled (selV Ux Uy (Ubar (O .ub)))ᴴ)

/-- **The start program** (p. 3 with p. 8's registers): one call of `U_b` and two gates prepare
`|0⟩|x(0)⟩|0̃⟩ = |0⟩|−⟩|b⟩|0̃⟩` from `|0⟩`. -/
def StartProgram : Prop :=
  ∀ n p : ℕ, ∃ SP : Program Box (size n p) access (sys n),
    (∀ i c, Program.calls i c SP = if i = Box.ub ∧ c = Call.fwd then 1 else 0) ∧ gateCount SP = 2 ∧
      GatesTwoQubit SP ∧
      ∀ (O : ∀ i, Op (size n p i)) (b : State n), act (O .ub) (ket 0) = b →
        act (Program.eval O SP) (ket 0) =
          tensor (tensor (ket 0 : State 1) (tensor ONEBITTELE.minus b)) (zt n)

/-- The statement of item `SSOORACLE`. -/
def Statement : Prop :=
  ControlledSelect ∧ StartProgram

end

end QCertBench.SSOORACLE
