import QCertBench.QROM.Statement
import QCertBench.GR.Statement

/-!
# LKSPREP: trading T gates for dirty qubits in state preparation (statement)

Item `LKSPREP` (`items/LKSPREP/ITEM.md`), library block `lksprep` (a target of the AMPTRANS family),
source library key `LKS18`: G. H. Low, V. Kliuchnikov, L. Schaeffer, *Trading T gates for dirty
qubits in state preparation and unitary synthesis*, arXiv:1812.00954**v2** (11 Jun 2024; Quantum 8,
1375 (2024)). Everything below was read on rendered pages 3–6, 13–16 and on layout text of the whole
paper, on 2026-11-07. This file defines and states; it proves nothing. `QCertBench.LKSPREP.Main`
states `statement : Statement`.

## What the source says, and what is stated

* **§2, Eqs. (5)–(8), Fig. 1, Table 2, App. B.2.** The data-lookup oracle
  `O|x⟩|0⟩|0⟩ = |x⟩|a_x⟩|garbage_x⟩` (5) by a `SelectSwap` network: `Select` (6), "a multiplexer
  implementation of `O` [20]" whose `O(N)` cost with `⌈log₂ N⌉` clean qubits is cited to [20, 8];
  [8] is Babbush et al., item `QROM`, which is reused here. `Swap` (7) "moves a `b`-qubit quantum
  register indexed by `x` to the `x = 0` register", a network of controlled swaps, each "two `CNOT`s
  and one Toffoli" (App. B.2.1), each Toffoli "7 `T`-gates" by the printed circuit of App. B.2.3.
  Fig. 1c: `Select` on the quotient `q` writes `λ` words at once, then `Swap` on the remainder `r`.
  Fig. 1d and Eq. (8): the garbage-free version that borrows `bλ` dirty qubits. Table 2: T counts
  `4N` (Select), `8bN` (Swap), `4⌈N/λ⌉ + 8bλ` (SelSwap), `8⌈N/λ⌉ + 32bλ` (Fig. 1d), each as
  "`≤ · + O(log ·)`", and the minimum `O(√(bN))` at `λ = O(√(N/b))`.
  Stated: `ToffoliCircuit`, `SwapNetwork`, `GarbageLookup`, `DirtyLookup`, `LookupCost`,
  `QubitCount`, `SqrtCost`.
* **§3 with App. D.1.** State preparation of `|ψ⟩ = (1/‖a‖₂) ∑_x a_x |x⟩`, `N = 2^n`: the inductive
  argument of Eq. (9) (Grover–Rudolph's tree, item `GR`), the angles `θ_y = cos⁻¹ √(p_{y0}/p_y)` in
  `b` bits fetched by the lookups `O_w` "using a fixed value of `λ` for all `O_k`", "`b` single-qubit
  rotations each controlled by a bit of `θ_y`" (item `CROT`), and a final lookup storing
  `φ_x = arg[a_x/√p_x]` for the phases. Eq. (10)'s error term `O(2^{-b} log N)` "bits of precision",
  from the truncation (38) and the bounds (41), (48), (49). Stated: `StatePrep`, `StatePrepCost`,
  `PrecisionChoice`.

**Not stated** (`ITEM.md`, R1, and the issues there): rotation synthesis (Eq. (10)'s `O(δ)` term, the
phase-gradient technique (43)–(51) and its T cost, which rest on the cited [43], [22]), and with it
the abstract's total T count; `λ` not a power of two; the lower bounds of §5; Appendix C's
Theorems 1–2; §4, App. A, App. B.1, B.2.2 and the phase-incorrect swap of B.2.3.

## Model (each point is a reading choice in `ITEM.md`)

* **Circuits and programs** are CIRCUIT's, with MBU's T gates and counts and QROM's `Prog` (gate
  circuits and measurements with corrections, every outcome pattern). T gates are literal
  `R_{±π/4}` symbols counted from the same list whose action is proved (QROM's model).
* **Toffoli** is the printed circuit of App. B.2.3 (`toffT`): 2 `H`, 6 `CNOT`, 7 `T`/`T†`.
* **Swap** follows App. B.2: for `j = 0, 1, …` the pairs `(i, i + 2^j)`, `i ∈ 2^{j+1}ℕ₀`, swapped
  under bit `x_j` of the index (`x_0` the smallest). It is defined recursively: the pairs `(2i, 2i+1)`
  under the least significant control wire, then the same network on the even registers.
* **`λ = 2^k`.** The quotient and remainder are then the high and low wires of the index.
* **Select** is QROM's unary iteration with X-product leaves (`QROM.xorLeaf`), word `selWord a k q`:
  register `i` gets `a_{q 2^k + i}`, Fig. 1c's `U_q`. It has QROM's control wire, at `|1⟩` for
  Eq. (5). `Select†` in Fig. 1d is the same program again: its operator is an X-product, its own
  inverse; the measured program has no inverse circuit.
* **Dirty qubits.** The `2^k b` data wires of Fig. 1d carry no hypothesis: the claim holds for
  every input state, entangled with anything, and the output is the input with only the output
  register changed. In `StatePrep` they are the first `2^k b` wires of an arbitrary state `χ` on
  `2^k b + e` wires (the borrowed register and an environment), returned as `χ`, jointly.
* **Data are classical parameters**: the words `a` of the lookup and the amplitudes of the state
  are part of the circuit, as QROM's data. Nothing here is an oracle.
* **Rotations** are counted as rotations (§3's own unit: "`O(b log N)` single-qubit rotations"):
  CROT's controlled `R_y` gates and the phase gates `R_s`. Their synthesis into Clifford+T is not
  modelled; T counts are of the literal T gates.
-/

namespace QCertBench.LKSPREP

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH QCertBench.MBU QCertBench.QROM
open QCertBench.FIXEDPOINT QCertBench.CROT QCertBench.GR Matrix

noncomputable section

variable {n : ℕ}

/-! ## Toffoli, controlled swap, swap network (App. B.2) -/

/-- **App. B.2.3, the printed Toffoli circuit**, controls `a` (top), `b` (middle), target `t`, in
time order; gates printed in one column are listed top to bottom: `H_t`; `CNOT_{b→t}`; `T†_t`;
`CNOT_{a→t}`; `T_t`; `CNOT_{b→t}`; `T_b`, `T†_t`; `CNOT_{a→t}`; `CNOT_{a→b}`, `T_t`; `T_a`, `T†_b`,
`H_t`; `CNOT_{a→b}`. -/
def toffT (a b t : Fin n) : Circuit Gate n :=
  oneC Gate.H t ++ cnotC b t ++ oneC Tdg t ++ cnotC a t ++ oneC T t ++ cnotC b t ++
    oneC T b ++ oneC Tdg t ++ cnotC a t ++ cnotC a b ++ oneC T t ++
    oneC T a ++ oneC Tdg b ++ oneC Gate.H t ++ cnotC a b

/-- **Eq. (27), App. B.2.1: the controlled swap** of the registers `u` and `v` (`m` wires each)
under the control `c`: for each pair of wires, "the circuit that swaps two qubits … from three `CNOT`
gates" with "the middle `CNOT`" replaced "with a Toffoli gate" (the printed figure: `CNOT_{v_j→u_j}`,
Toffoli `(c, u_j; v_j)`, `CNOT_{v_j→u_j}`), "repeated `n` times in sequence, each controlled by the same
qubit". The Toffoli is `toffT`. -/
def cswapC {m : ℕ} (c : Fin n) (u v : Fin m → Fin n) : Circuit Gate n :=
  (List.finRange m).flatMap fun j => cnotC (v j) (u j) ++ toffT c (u j) (v j) ++ cnotC (v j) (u j)

/-- **Eq. (7), Fig. 1b, App. B.2: the swap network** on the `2^k` registers `reg i` (`b` wires each),
controlled by the `k` wires `rb` (`rb 0` the most significant, CIRCUIT's `toNat`). App. B.2: "swaps
between all pairs of registers indexed by `{(i, i + 2^j) | i ∈ 2^{j+1}ℕ₀}`, controlled by the `j`th
qubit `|x_j⟩` of the index state `|x⟩`, in the order of `j = 0, 1, ⋯`", `x_0` the smallest bit.
Recursively: the pairs `(2i, 2i + 1)` under the least significant wire `rb (last k)`, then the same
network on the even registers under the other wires. -/
def swapNet {b : ℕ} : (k : ℕ) → (Fin k → Fin n) → (Fin (2 ^ k) → Fin b → Fin n) → Circuit Gate n
  | 0, _, _ => []
  | k + 1, rb, reg =>
    ((List.finRange (2 ^ k)).flatMap fun i : Fin (2 ^ k) =>
        cswapC (rb (Fin.last k))
          (reg ⟨2 * (i : ℕ), by have := i.isLt; rw [Nat.pow_succ]; omega⟩)
          (reg ⟨2 * (i : ℕ) + 1, by have := i.isLt; rw [Nat.pow_succ]; omega⟩)) ++
      swapNet k (fun j => rb j.castSucc)
        (fun i => reg ⟨2 * (i : ℕ), by have := i.isLt; rw [Nat.pow_succ]; omega⟩)

/-- The value of the `k` wires `rb` in a label, as an element of `Fin (2^k)` (first wire most
significant; its value is `toNat`, QFT's `labelEquiv_apply`). -/
def rval {k : ℕ} (rb : Fin k → Fin n) (z : Qubits n) : Fin (2 ^ k) :=
  QFT.labelEquiv k fun j => z (rb j)

/-! ## The lookup (§2, Fig. 1c, Fig. 1d) -/

/-- `⌈N/2^k⌉`, the number of values of the quotient `q` (Table 2's `⌈N/λ⌉`). -/
def numQ (N k : ℕ) : ℕ :=
  (N + 2 ^ k - 1) / 2 ^ k

/-- **Fig. 1c's `U_q`**: the word of the `2^k` registers of `b` bits for the quotient `q`; register
`i` gets `a_{q 2^k + i}` (the source prints `a_{xN/λ + j}`, a misprint for `a_{xλ + j}`: issue
LKSPREP-5). Bit `t` of the word is bit `(finProdFinEquiv.symm t).2` of register
`(finProdFinEquiv.symm t).1`. -/
def selWord {b : ℕ} (a : ℕ → Qubits b) (k q : ℕ) : Qubits (2 ^ k * b) :=
  fun t => a (q * 2 ^ k + ((finProdFinEquiv.symm t).1 : ℕ)) (finProdFinEquiv.symm t).2

/-- Register `0`, the target of the swap network. -/
def reg0 (k : ℕ) : Fin (2 ^ k) :=
  ⟨0, by positivity⟩

/-- **Fig. 1's `Select`** on explicit wires: QROM's unary iteration (`QROM.tree`, as in `unary`) for
`L` values on the levels `levels` under the control `ctrl`, with X-product leaves of the words `d`
on the wires `sys` (QROM's `xorLeaf`). -/
def selectProg {w : ℕ} (ctrl : Fin n) (levels : List (Fin n × Fin n)) (sys : Fin w → Fin n)
    (L : ℕ) (d : ℕ → Qubits w) : Prog n :=
  tree (fun ℓ q => ((List.finRange w).filter fun j => d ℓ j = 1).flatMap fun j => cnotC q (sys j))
    levels 0 L ctrl

/-- The registers of the data wires `sys`: bit `j` of register `i` is wire
`sys (finProdFinEquiv (i, j))`. -/
def regOf {k b : ℕ} (sys : Fin (2 ^ k * b) → Fin n) (i : Fin (2 ^ k)) (j : Fin b) : Fin n :=
  sys (finProdFinEquiv (i, j))

/-- **Fig. 1c** on explicit wires: `Select` on the quotient (`L` values), then `Swap` on the
remainder wires `rb`. -/
def garbageLookupProg {k b : ℕ} (L : ℕ) (ctrl : Fin n) (levels : List (Fin n × Fin n))
    (sys : Fin (2 ^ k * b) → Fin n) (rb : Fin k → Fin n) (a : ℕ → Qubits b) : Prog n :=
  selectProg ctrl levels sys L (selWord a k) ++ [.gates (swapNet k rb (regOf sys))]

/-- The gates between the dashed lines of Fig. 1d, with the `Swap` before and the `Swap†` after:
`Swap`, `CNOT`s from register `0` to the output wires `out`, `Swap†` (CIRCUIT's inverse circuit). -/
def swapCopy {k b : ℕ} (sys : Fin (2 ^ k * b) → Fin n) (rb : Fin k → Fin n) (out : Fin b → Fin n) :
    Circuit Gate n :=
  swapNet k rb (regOf sys) ++
    ((List.finRange b).flatMap fun j => cnotC (regOf sys (reg0 k) j) (out j)) ++
    Circuit.inverse (fun _ g => g.adjoint) (swapNet k rb (regOf sys))

/-- **Fig. 1d** on explicit wires: `Select`, `Swap`, `CNOT`s, `Swap†`, `Select†`, `Swap`, `CNOT`s,
`Swap†`. `Select†` is `Select` again (its operator is an X-product, its own inverse). -/
def dirtyLookupProg {k b : ℕ} (L : ℕ) (ctrl : Fin n) (levels : List (Fin n × Fin n))
    (sys : Fin (2 ^ k * b) → Fin n) (rb : Fin k → Fin n) (out : Fin b → Fin n) (a : ℕ → Qubits b) :
    Prog n :=
  selectProg ctrl levels sys L (selWord a k) ++ [.gates (swapCopy sys rb out)] ++
    selectProg ctrl levels sys L (selWord a k) ++ [.gates (swapCopy sys rb out)]

/-- The wires of the lookup for indices `x < N`, `λ = 2^k`, words of `b` bits: QROM's wires `sel`
(the control; the `Nat.clog 2 ⌈N/2^k⌉` wires of the quotient `q`, most significant first; their
ancillas; the `2^k b` data wires as QROM's system register), the `k` wires `rb` of the remainder
`r`, and the `b` output wires `out` of Fig. 1d. All distinct; every other wire is an environment. -/
structure LookupWires (n N k b : ℕ) where
  /-- QROM's wires: control, quotient, ancillas, and the data registers. -/
  sel : IterWires n (Nat.clog 2 (numQ N k)) (2 ^ k * b)
  /-- The remainder `r`, most significant first. -/
  rb : Fin k → Fin n
  /-- The output register of Fig. 1d. -/
  out : Fin b → Fin n
  rb_inj : Function.Injective rb
  out_inj : Function.Injective out
  rb_out : ∀ i j, rb i ≠ out j
  rb_ctrl : ∀ i, rb i ≠ sel.ctrl
  rb_idx : ∀ i j, rb i ≠ sel.idx j
  rb_anc : ∀ i j, rb i ≠ sel.anc j
  rb_sys : ∀ i j, rb i ≠ sel.sys j
  out_ctrl : ∀ j, out j ≠ sel.ctrl
  out_idx : ∀ i j, out i ≠ sel.idx j
  out_anc : ∀ i j, out i ≠ sel.anc j
  out_sys : ∀ i j, out i ≠ sel.sys j

namespace LookupWires

variable {N k b : ℕ} (W : LookupWires n N k b)

/-- Bit `j` of data register `i`. -/
def reg (i : Fin (2 ^ k)) (j : Fin b) : Fin n :=
  regOf W.sel.sys i j

/-- The index `x = q 2^k + r` of a label. -/
def idx (z : Qubits n) : ℕ :=
  W.sel.val z * 2 ^ k + toNat fun j => z (W.rb j)

/-- No label of nonzero amplitude has an index `x ≥ N`. -/
def InRange (φ : State n) : Prop :=
  ∀ z, N ≤ W.idx z → φ z = 0

/-- The data registers are `|0⟩`, jointly with everything else. -/
def RegsZero (φ : State n) : Prop :=
  ∀ z, (∃ i j, z (W.reg i j) ≠ 0) → φ z = 0

/-- The label `z` with every data wire set to `0`. -/
def clearRegs (z : Qubits n) : Qubits n :=
  W.sel.xorOn (fun t => z (W.sel.sys t)) z

/-- The label `z` with the word `u` added (XOR) to the output register. -/
def xorOut (u : Qubits b) (z : Qubits n) : Qubits n :=
  fun t => z t + ∑ j, if W.out j = t then u j else 0

/-- **Fig. 1c** on the wires `W`. -/
def garbageProg (a : ℕ → Qubits b) : Prog n :=
  garbageLookupProg (numQ N k) W.sel.ctrl W.sel.levels W.sel.sys W.rb a

/-- **Fig. 1d** on the wires `W`. -/
def dirtyProg (a : ℕ → Qubits b) : Prog n :=
  dirtyLookupProg (numQ N k) W.sel.ctrl W.sel.levels W.sel.sys W.rb W.out a

end LookupWires

/-! ## State preparation (§3, App. D.1) -/

/-- The clean register: `n` target wires, `b` angle wires, the control, and `n - k` ancillas. -/
abbrev cleanSize (n b k : ℕ) : ℕ :=
  n + (b + (1 + (n - k)))

/-- All wires: the clean register, then the borrowed register (`2^k b` wires) and an environment
(`e` wires). -/
abbrev allSize (n b k e : ℕ) : ℕ :=
  cleanSize n b k + (2 ^ k * b + e)

section Layout

variable (n) (b k e : ℕ)

/-- Target wire `i`. -/
def tgtW (i : ℕ) (h : i < n) : Fin (allSize n b k e) :=
  ⟨i, by (try simp only [allSize, cleanSize]); omega⟩

/-- Angle wire `j` (wire `0` the most significant bit). -/
def angW (j : Fin b) : Fin (allSize n b k e) :=
  ⟨n + j, by have := j.isLt; (try simp only [allSize, cleanSize]); omega⟩

/-- The control wire of `Select`. -/
def ctrlW : Fin (allSize n b k e) :=
  ⟨n + b, by (try simp only [allSize, cleanSize]); omega⟩

/-- Ancilla `j` of `Select`. -/
def ancW (j : ℕ) (h : j < n - k) : Fin (allSize n b k e) :=
  ⟨n + b + 1 + j, by (try simp only [allSize, cleanSize]); omega⟩

/-- Wire `t` of the borrowed register. -/
def bufW (t : ℕ) (h : t < 2 ^ k * b) : Fin (allSize n b k e) :=
  ⟨cleanSize n b k + t, by (try simp only [allSize, cleanSize]); omega⟩

/-- `λ_w = 2^{min(k, w)}` registers at level `w`: the source's fixed `λ`, capped at the `2^w`
values of the index there. -/
def kAt (w : ℕ) : ℕ :=
  min k w

/-- The levels of `Select` at level `w ≤ n`: (quotient wire `j`, ancilla `j`) for the
`w - min(k, w)` most significant target wires. -/
def levelsAt (w : ℕ) (hw : w ≤ n) : List (Fin (allSize n b k e) × Fin (allSize n b k e)) :=
  List.ofFn fun j : Fin (w - kAt k w) =>
    (tgtW n b k e j (by have := j.isLt; unfold kAt at this; omega),
      ancW n b k e j (by have := j.isLt; unfold kAt at this; omega))

/-- The remainder wires at level `w ≤ n`: the `min(k, w)` least significant of the first `w` target
wires. -/
def rbAt (w : ℕ) (hw : w ≤ n) : Fin (kAt k w) → Fin (allSize n b k e) :=
  fun j => tgtW n b k e (w - kAt k w + j) (by have := j.isLt; unfold kAt at this ⊢; omega)

/-- The data wires at level `w`: the first `2^{min(k,w)} b` wires of the borrowed register. -/
def sysAt (w : ℕ) : Fin (2 ^ kAt k w * b) → Fin (allSize n b k e) :=
  fun t => bufW n b k e t (lt_of_lt_of_le t.isLt
    (Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by norm_num) (Nat.min_le_left k w))))

/-- **The lookup `O_w`** at level `w ≤ n` (Fig. 1d): index the first `w` target wires
(`2^w` values), output the angle register, words `d`. -/
def levelLookup (w : ℕ) (hw : w ≤ n) (d : ℕ → Qubits b) : Prog (allSize n b k e) :=
  dirtyLookupProg (2 ^ (w - kAt k w)) (ctrlW n b k e) (levelsAt n b k e w hw) (sysAt n b k e w)
    (rbAt n b k e w hw) (angW n b k e) d

/-- The wires of CROT's rotation circuit at level `w < n`: the angle register, then target wire `w`
as the signal. -/
def rotW (w : ℕ) (hw : w < n) : Fin (b + 1) ↪ Fin (allSize n b k e) :=
  ⟨fun j => if h : (j : ℕ) < b then ⟨n + j, by (try simp only [allSize, cleanSize]); omega⟩
      else ⟨w, by (try simp only [allSize, cleanSize]); omega⟩, by
    intro x y hxy
    have hx := x.isLt
    have hy := y.isLt
    apply Fin.ext
    by_cases h1 : (x : ℕ) < b <;> by_cases h2 : (y : ℕ) < b <;>
      simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at hxy <;> omega⟩

/-- **The phases** (§3: "applied … by a final step with a data-lookup oracle storing `φ_x`"): the
phase gate `R_{j+1} = diag(1, e^{2πi/2^{j+1}})` on angle wire `j`, so that a register holding the
`b`-bit fraction `0.u₁⋯u_b` gets the phase `e^{2πi 0.u₁⋯u_b}`. -/
def phaseC : Circuit Gate (allSize n b k e) :=
  (List.finRange b).flatMap fun j : Fin b => oneC (Gate.R ((j : ℕ) + 1)) (angW n b k e j)

end Layout

/-- The `w`-bit label of the integer `i` (modulo `2^w`), first wire most significant. -/
def ofNatQ (w i : ℕ) : Qubits w :=
  (QFT.labelEquiv w).symm ⟨i % 2 ^ w, Nat.mod_lt _ (by positivity)⟩

/-- The probabilities `p_x = |a_x|²/‖a‖₂²` (§3). -/
def probs (a : Qubits n → ℂ) : Qubits n → ℝ :=
  fun x => ‖a x‖ ^ 2 / ∑ y, ‖a y‖ ^ 2

/-- **The words of `O_w`** (§3: "`O_w` stores a `b`-bit approximation of all `θ_y` where
`y ∈ {0,1}^w`"; App. D.1 (38): "truncating … to `b`-bits of precision"): for the index `i` of the
`w`-bit label `y`, GR's `roundedBits`, the first `b` binary digits of `θ_y/π ∈ [0, 1/2]`, with
`θ_y = cos⁻¹ √(p_{y0}/p_y)` (GR's `grAngle`). -/
def angleWord (a : Qubits n → ℂ) (b w : ℕ) : ℕ → Qubits b :=
  fun i => roundedBits b (probs a) w (ofNatQ w i)

/-- **The words of the phase lookup** (§3: "storing `φ_x = arg[a_x/√p_x]`"): the first `b` binary
digits of `φ_x/(2π)` taken in `[0, 1)`. -/
def phaseWord (a : Qubits n → ℂ) (b : ℕ) : ℕ → Qubits b :=
  fun i => trunc b (Int.fract (Complex.arg (a (ofNatQ n i)) / (2 * Real.pi)))

/-- **The state-preparation program** (§3, Eq. (9)), on the clean register, the borrowed register
and an environment: `X` on the control; for each level `w = 0, …, n - 1`, the lookup `O_w` of the
angles, CROT's rotation `rotCircuit π b` of target wire `w` by the angle register (`b` controlled
`R_y` gates), and `O_w` again (`O_w†`); then the phase lookup over all `n` target wires, the phase
gates, and the phase lookup again; `X` on the control. -/
def prepProg (n b k e : ℕ) (a : Qubits n → ℂ) : Prog (allSize n b k e) :=
  [.gates (xC (ctrlW n b k e))] ++
    ((List.finRange n).flatMap fun w : Fin n =>
      levelLookup n b k e w w.isLt.le (angleWord a b w) ++
        [.gates ((rotCircuit Real.pi b).mapWires (rotW n b k e w w.isLt))] ++
        levelLookup n b k e w w.isLt.le (angleWord a b w)) ++
    (levelLookup n b k e n le_rfl (phaseWord a b) ++ [.gates (phaseC n b k e)] ++
      levelLookup n b k e n le_rfl (phaseWord a b)) ++
    [.gates (xC (ctrlW n b k e))]

/-- The state the program prepares: GR's tree amplitudes for the rounded angles
(`regAngle (roundedBits b p)`), times the phase `e^{2πi 0.u}` of the phase word `u` of each label. -/
def prepState (b : ℕ) (a : Qubits n → ℂ) : State n :=
  ∑ x, (((treeAmp (regAngle (roundedBits b (probs a))) n x : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * (fracVal (phaseWord a b (toNat x)) : ℂ) * Complex.I)) • ket x

/-- `∑_x a_x |x⟩`. -/
def ampState (a : Qubits n → ℂ) : State n :=
  ∑ x, a x • ket x

/-- **The target** `|ψ⟩ = (1/‖a‖₂) ∑_x a_x |x⟩` (§3). -/
def targetState (a : Qubits n → ℂ) : State n :=
  ((‖ampState a‖ : ℂ))⁻¹ • ampState a

/-- The number of measurements of `prepProg`: `2 (L_w - 1)` in each of the two runs of each of the
`n + 1` lookups, `L_w = 2^{w - min(k,w)}`. -/
def prepMeas (n k : ℕ) : ℕ :=
  ∑ w ∈ Finset.range (n + 1), 4 * (2 ^ (w - min k w) - 1)

/-- The T count of the `2 (n + 1)` lookups of `prepProg`: Fig. 1d's `8(L_w - 1) + 28 b(λ_w - 1)` for
each. -/
def lookupT (n b k : ℕ) : ℕ :=
  ∑ w ∈ Finset.range (n + 1),
    2 * (8 * (2 ^ (w - min k w) - 1) + 28 * b * (2 ^ (min k w) - 1))

open Classical in
/-- The symbol is a phase gate `R_s = R_{2π/2^s}` (CIRCUIT's `Gate.R s`). -/
def isPhaseR : {j : ℕ} → Gate j → Bool
  | _, .phase φ => decide (∃ s : ℕ, φ = 2 * Real.pi / 2 ^ s)
  | _, _ => false

/-- The number of bits that brings `(n + 2)π/2^b` below `ε`: `⌈log₂⌈4(n + 2)/ε⌉⌉`. -/
def bitsFor (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.clog 2 ⌈4 * ((n : ℝ) + 2) / ε⌉₊

/-! ## The claims -/

/-- **App. B.2.3: the printed Toffoli circuit** ("the standard synthesis of each Toffoli uses 7
`T`-gates [12], as seen below"). On three distinct wires it is exactly ARITH's Toffoli gate, with no
phase; it has 15 gates, 7 of them `T` or `T†`, and every gate is `T` or Clifford. -/
def ToffoliCircuit : Prop :=
  ∀ (n : ℕ) (a b t : Fin n), a ≠ b → a ≠ t → b ≠ t →
    gateOp (toffT a b t) = gateOp (toffC a b t) ∧
    Circuit.size (toffT a b t) = 15 ∧ tCount (toffT a b t) = 7 ∧
    ∀ i ∈ toffT a b t, isT i.gate = true ∨ isClifford i.gate = true

/-- **Eq. (7), Fig. 1b, App. B.2: the swap network** ("For any quantum states `⊗_x |φ_x⟩_x`,
`Swap |x⟩ ⊗_x |φ_x⟩_x = |x⟩|φ_x⟩_0 ⊗ ⋯`, where the remaining quantum states (`⋯`) in registers
`x > 0` are unimportant"). On distinct wires, for each value `r` of the control wires there is a
permutation `π r` of the registers with `π r 0 = r` such that every basis label goes to the label
whose register `i` holds the old register `π r i`, all other wires unchanged. So register `0` gets
register `r`, and nothing is lost. The network has `2^k - 1` controlled swaps of `b` wire pairs, hence
`7 b (2^k - 1)` T gates, and only T and Clifford gates. -/
def SwapNetwork : Prop :=
  ∀ (n k b : ℕ) (rb : Fin k → Fin n) (reg : Fin (2 ^ k) → Fin b → Fin n),
    Function.Injective rb → (∀ i j i' j', reg i j = reg i' j' → i = i' ∧ j = j') →
    (∀ l i j, rb l ≠ reg i j) →
    (∃ π : Fin (2 ^ k) → Equiv.Perm (Fin (2 ^ k)), (∀ r, π r (reg0 k) = r) ∧
      ∀ z : Qubits n, ∃ z' : Qubits n,
        act (gateOp (swapNet k rb reg)) (ket z) = ket z' ∧
        (∀ i j, z' (reg i j) = z (reg (π (rval rb z) i) j)) ∧
        ∀ t, (∀ i j, reg i j ≠ t) → z' t = z t) ∧
    tCount (swapNet k rb reg) = 7 * b * (2 ^ k - 1) ∧
    ∀ i ∈ swapNet k rb reg, isT i.gate = true ∨ isClifford i.gate = true

/-- **Fig. 1c and Eq. (5): `O|x⟩|0⟩|0⟩ = |x⟩|a_x⟩|garbage_x⟩`.** For wires `W`, words `a` and `λ = 2^k`
there is a garbage function `g` with register `0` of `g x` equal to `a_x`, such that on a unit vector
with the ancillas and the data registers at `|0⟩`, the control at `|1⟩` and every index `< N` (with
arbitrary superposition and entanglement), every outcome pattern has probability
`(1/2)^(⌈N/2^k⌉ - 1)` and leaves `∑_x α_x |x⟩|g x⟩`: the data registers hold `g x` for the label's own
index `x`, and the rest is unchanged. The ancillas return to `|0⟩`. -/
def GarbageLookup : Prop :=
  ∀ (n N k b : ℕ) (W : LookupWires n N k b) (a : ℕ → Qubits b),
    ∃ g : ℕ → Fin (2 ^ k) → Qubits b, (∀ x, g x (reg0 k) = a x) ∧
    ∀ φ : State n, ‖φ‖ = 1 → W.sel.AncillasZero φ → (∀ z, z W.sel.ctrl ≠ 1 → φ z = 0) →
      W.InRange φ → W.RegsZero φ →
      ∀ bs : List (Fin 2), bs.length = (W.garbageProg a).measCount →
        (W.garbageProg a).prob bs φ = (1 / 2) ^ (numQ N k - 1) ∧
        (∀ z, (W.garbageProg a).output bs φ z =
          if ∀ i j, z (W.reg i j) = g (W.idx z) i j then φ (W.clearRegs z) else 0) ∧
        W.sel.AncillasZero ((W.garbageProg a).output bs φ)

/-- **Fig. 1d and Eq. (8): the lookup with `2^k b` dirty qubits, without garbage** ("all but
`b + ⌈log₂ N⌉` of the qubits may be made dirty"; "By linearity, this is true for all quantum states
`|φ⟩`"). On a unit vector with the ancillas at `|0⟩` and every index `< N`, and **no hypothesis on the
data registers**, every outcome pattern has probability `(1/2)^(2(⌈N/2^k⌉ - 1))` and leaves the input
with `a_x` added to the output register when the control is on, and the input unchanged when it is
off. Every other wire, the borrowed data registers included, is returned exactly, jointly with
everything. The ancillas return to `|0⟩`. -/
def DirtyLookup : Prop :=
  ∀ (n N k b : ℕ) (W : LookupWires n N k b) (a : ℕ → Qubits b) (φ : State n),
    ‖φ‖ = 1 → W.sel.AncillasZero φ → W.InRange φ →
    ∀ bs : List (Fin 2), bs.length = (W.dirtyProg a).measCount →
      (W.dirtyProg a).prob bs φ = (1 / 2) ^ (2 * (numQ N k - 1)) ∧
      (∀ z, (W.dirtyProg a).output bs φ z =
        if z W.sel.ctrl = 1 then φ (W.xorOut (a (W.idx z)) z) else φ z) ∧
      W.sel.AncillasZero ((W.dirtyProg a).output bs φ)

/-- **Table 2, exactly.** For every `N ≥ 1`, `λ = 2^k`, `b` and data: Fig. 1c has `⌈N/λ⌉ - 1`
measurements and, on every outcome pattern, T count `4(⌈N/λ⌉ - 1) + 7b(λ - 1)`, within Table 2's
`4⌈N/λ⌉ + 8bλ`; Fig. 1d has `2(⌈N/λ⌉ - 1)` measurements and T count `8(⌈N/λ⌉ - 1) + 28b(λ - 1)`,
within `8⌈N/λ⌉ + 32bλ`. Every gate of either program, on any branch, is a T gate or a Clifford gate.
(`k = 0` is Table 2's `Select` row, `4(N - 1) ≤ 4N`; `2^k = N` its `Swap` row, `7b(N - 1) ≤ 8bN`.) -/
def LookupCost : Prop :=
  ∀ (n N k b : ℕ) (W : LookupWires n N k b) (a : ℕ → Qubits b), 1 ≤ N →
    (W.garbageProg a).measCount = numQ N k - 1 ∧
    (W.dirtyProg a).measCount = 2 * (numQ N k - 1) ∧
    (∀ bs : List (Fin 2), bs.length = (W.garbageProg a).measCount →
      (W.garbageProg a).tCount bs = 4 * (numQ N k - 1) + 7 * b * (2 ^ k - 1)) ∧
    (∀ bs : List (Fin 2), bs.length = (W.dirtyProg a).measCount →
      (W.dirtyProg a).tCount bs = 8 * (numQ N k - 1) + 28 * b * (2 ^ k - 1)) ∧
    4 * (numQ N k - 1) + 7 * b * (2 ^ k - 1) ≤ 4 * numQ N k + 8 * b * 2 ^ k ∧
    8 * (numQ N k - 1) + 28 * b * (2 ^ k - 1) ≤ 8 * numQ N k + 32 * b * 2 ^ k ∧
    (∀ i ∈ (W.garbageProg a).instrs, isT i.gate = true ∨ isClifford i.gate = true) ∧
    (∀ i ∈ (W.dirtyProg a).instrs, isT i.gate = true ∨ isClifford i.gate = true)

/-- **Table 2's qubit column.** For `k ≤ ⌈log₂ N⌉`, the quotient has `⌈log₂ N⌉ - k` wires:
`Nat.clog 2 ⌈N/2^k⌉ + k = ⌈log₂ N⌉`. So the clean wires of `LookupWires` (the control, the quotient
and its ancillas, the remainder, the output) number `1 + 2⌈log₂ N⌉ - k + b ≤ 1 + 2⌈log₂ N⌉ + b`, and
the data wires `2^k b = bλ` may be dirty (Fig. 1d). -/
def QubitCount : Prop :=
  ∀ N k : ℕ, k ≤ Nat.clog 2 N → Nat.clog 2 (numQ N k) + k = Nat.clog 2 N

/-- **The minimum `O(√(bN))`** (Table 2's caption: "a minimized T gate complexity of `O(√(bN))` by
choosing `λ = O(√(N/b))`"; §2). There is a constant `C` such that for all `N, b ≥ 1` some
`λ = 2^k ≤ 2^⌈log₂ N⌉` gives Fig. 1d's T count at most `C √(bN)`. -/
def SqrtCost : Prop :=
  ∃ C : ℝ, ∀ N b : ℕ, 1 ≤ N → 1 ≤ b → ∃ k : ℕ, k ≤ Nat.clog 2 N ∧
    ((8 * (numQ N k - 1) + 28 * b * (2 ^ k - 1) : ℕ) : ℝ) ≤ C * Real.sqrt ((b : ℝ) * N)

/-- **§3 and App. D.1: state preparation with dirty qubits.** For every `n` (`N = 2^n`), every number
of bits `b`, `λ = 2^k`, every environment size `e`, every nonzero `a : {0,1}^n → ℂ` and every unit
state `χ` of the borrowed register and the environment: from `|0⟩` on the clean register, every outcome
pattern has probability `(1/2)^(measurement count)` and leaves the prepared state on the target wires,
`|0⟩` on the other clean wires, and `χ` exactly on the borrowed register and the environment. The
prepared state is within `(n + 2)π/2^b` of `|ψ⟩ = a/‖a‖`: `nπ/2^b` from the rounded angles (`b` bits of
`θ_y/π`) and `2π/2^b` from the rounded phases (Eq. (10)'s "bits of precision" term,
`O(2^{-b} log N)`). The rotations are exact gates here (Eq. (10)'s synthesis term is not claimed). -/
def StatePrep : Prop :=
  ∀ (n b k e : ℕ) (a : Qubits n → ℂ), a ≠ 0 → ∀ χ : State (2 ^ k * b + e), ‖χ‖ = 1 →
    ∀ bs : List (Fin 2), bs.length = (prepProg n b k e a).measCount →
      (prepProg n b k e a).prob bs (tensor (ket 0) χ) =
          (1 / 2) ^ (prepProg n b k e a).measCount ∧
      (prepProg n b k e a).output bs (tensor (ket 0) χ) =
          tensor (tensor (prepState b a) (ket (0 : Qubits (b + (1 + (n - k)))))) χ ∧
      ‖prepState b a - targetState a‖ ≤ ((n : ℝ) + 2) * Real.pi / 2 ^ b

/-- **The cost of the state preparation, from the same program** (§3: "A straightforward sum over the
T count of Fig. 1 is `O(bλ log(N) + N/λ)`", and "`O(b log N)` single-qubit rotations"). For `λ = 2^k ≤
N = 2^n`: `prepMeas n k` measurements; on every outcome pattern the T count is the lookups' `lookupT`,
plus the one phase gate `R_3 = T` when `b ≥ 3`; `lookupT ≤ 32 N/λ + 56 bλ(n + 1)`; every gate is a T
gate, a Clifford gate, a controlled `R_y` or a phase gate `R_s`; there are exactly `n b` controlled
`R_y` gates, and at most `(n + 1) b` gates outside Clifford+T, which are the rotations left to
synthesize. The registers are in the type: `2n + b + 1 - k` clean wires and `2^k b = bλ` borrowed. -/
def StatePrepCost : Prop :=
  ∀ (n b k e : ℕ) (a : Qubits n → ℂ), k ≤ n →
    (prepProg n b k e a).measCount = prepMeas n k ∧
    (∀ bs : List (Fin 2), bs.length = (prepProg n b k e a).measCount →
      (prepProg n b k e a).tCount bs = lookupT n b k + if 3 ≤ b then 1 else 0) ∧
    lookupT n b k ≤ 32 * 2 ^ (n - k) + 56 * b * 2 ^ k * (n + 1) ∧
    (∀ i ∈ (prepProg n b k e a).instrs, isT i.gate = true ∨ isClifford i.gate = true ∨
      isCtrlRy ⟨_, i.gate⟩ = true ∨ isPhaseR i.gate = true) ∧
    Circuit.count (fun j g => isCtrlRy ⟨j, g⟩) (prepProg n b k e a).instrs = n * b ∧
    Circuit.count (fun _ g => !(isT g || isClifford g)) (prepProg n b k e a).instrs ≤ (n + 1) * b

/-- **The precision for an error `ε`** (§3: "bounded by `ε` with the choice `b = Θ(log(log N/ε))`").
For `0 < ε ≤ 1`, `b = bitsFor n ε` makes `(n + 2)π/2^b ≤ ε`, and `b < log₂(4(n + 2)/ε) + 2`. With
`StatePrep` and `StatePrepCost`, this gives error `ε` with `2^k b = O(λ log(log N/ε))` borrowed qubits
and `O(N/λ + λ log N log(log N/ε))` T gates in the lookups. -/
def PrecisionChoice : Prop :=
  ∀ (n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    ((n : ℝ) + 2) * Real.pi / 2 ^ bitsFor n ε ≤ ε ∧
    (bitsFor n ε : ℝ) < Real.logb 2 (4 * ((n : ℝ) + 2) / ε) + 2

/-- The statement of item `LKSPREP`. -/
def Statement : Prop :=
  ToffoliCircuit ∧ SwapNetwork ∧ GarbageLookup ∧ DirtyLookup ∧ LookupCost ∧ QubitCount ∧
    SqrtCost ∧ StatePrep ∧ StatePrepCost ∧ PrecisionChoice

end

end QCertBench.LKSPREP
