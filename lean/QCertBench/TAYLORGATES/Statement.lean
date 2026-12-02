import QCertBench.TAYLORSIM.Segment
import QCertBench.MCGATE.Statement
import QCertBench.QPE.Defs

/-!
# TAYLORGATES: the truncated-Taylor-series segment with counted gates (statement)

Item `TAYLORGATES` (`items/TAYLORGATES/ITEM.md`), item 248 of the SSO job (layer 2b), library block
`taylorgates` (library version 2026-11-23, wave 11), families `SSOQLSP` and `TAYLOR`. This file defines the
circuits and states the claims; it proves nothing. Every definition below is part of the frozen statement.

## Sources

* D. W. Berry, A. M. Childs, R. Cleve, R. Kothari, R. D. Somma, arXiv:1412.4687v1 (library source `BCCKS15`),
  checked on the rendered PDF pages 2–3: (8)–(12) (p. 2), the segment paragraph and (17)–(21) (pp. 2–3), the
  compensation sentence ("We can compensate for this using an ancilla qubit as in [18]", p. 3), and the gate
  paragraph of p. 3: "The first such unitary maps `|0^K⟩` to the normalized version of
  `∑_{k=0}^K √(t^k/k!) |1^k 0^{K−k}⟩`. This is easily achieved in `O(K)` gates, using a rotation on the first
  qubit, followed by rotations on qubits `k = 2` to `K` controlled by qubit `k − 1`." The cost of `A`: "two
  instances of select(V), one of select(V)†, and three each of B and of B†" (p. 3).
* Y. Subaşı, R. D. Somma, D. Orsucci, arXiv:1805.10549v2 (library source `SSO19`), Supp. p. 9: "An evolution for
  time `t^j` is split into `r` shorter-time evolutions (segments) for time `t^j/r` each"; (49), a linear
  combination of 32 unitaries with equal weights `(d+1)/16`. SSO19 is the reason for the block.
* The counts and the proof that the circuits do what the source says are local derivations (issues SSO-23,
  SSO-25; the owner's rule for the SSO job: a needed step a source asserts is proved, not cited).

## Model (each point is a reading choice in `ITEM.md`)

* **Item TAYLORSIM's model** (accepted): the box `select(H)` on `d + n` qubits (`IsSelectH`), controlled and
  inverse calls (`access`), the index register of `anc K d = 1 + (K + K d)` qubits (the rotation qubit, the
  `K` unary qubits, `K` label registers of `d` qubits), `select(V)` as the program `selProg`, the inverse
  program `dagger`, the segment channel `segChannel` (ancillas fresh in `|0⟩` before a segment, discarded
  after), the state `vB` of BCCKS15 (21) with the rotation qubit, and `segProg` for a circuit `B`.
* **Equal weights.** `L = 2^d` labels, `α_ℓ = α > 0` for all `ℓ`: `H = α ∑_ℓ H_ℓ` (`ham (fun _ => α) Hs`).
  The label registers are prepared by Hadamards (item QPE's `hadamards`).
* **Gates** are item CIRCUIT's; a **two-qubit gate** is a gate of arity at most 2 (issue SSO-24, item
  MCGATE's `TwoQubit`). In a program, the gates are the `Sum.inl` instructions (`gates`, `GateArity2`); calls of
  the box are counted as calls (`Program.calls`), not as gates.
* **The circuit `B_t`** (`prepCirc x c K d`): `R_y(arccos c)` on the rotation qubit; on the unary register
  `R_y(θ_0)` on qubit `0` and, for `i = 1, …, K − 1`, `R_y(θ_i)` on qubit `i` controlled by qubit `i − 1`, with
  `θ_i = 2 arctan √(∑_{i<j≤K} x^{j−i} i!/j!)` (`unaryAngle`); a Hadamard on every label qubit.
* **One segment** (`segOf C` for a circuit `C` of `B`): BCCKS15's `A = −W R W† R W` with
  `W = (B† ⊗ I) select(V) (B ⊗ I)`, on `(anc + n) + w` wires: index register, system, then `w = anc − 2` work
  qubits. The reflections `R = 1 − 2|0⟩⟨0|` on the index register are item MCGATE's `reflZeroCirc` with its
  work qubits; the factor `−1` is `X R_π X R_π` on the rotation qubit. The other pieces do not touch the work
  qubits. The operator the segment implements on index register and system is `segOp B O`, TAYLORSIM's
  `segProg`'s operator for `B`.
* **Every segment compensated, equal segments.** The simulation of `e^{−iHt}` is `r` segments, each for time
  `t/r` (SSO19 Supp. p. 9): `x = 2^d α t / r` (`xSeg`) and the rotation qubit's `c = s_K(x)/2` (`comp`), so
  that `s/c = 2` exactly (BCCKS15 p. 3's compensation) for every segment, not only the last.
* **Error** in TAYLORSIM's measure: the trace distance `½‖·‖₁` (`traceDist`), for every density operator.
* **Constants fixed here** (issue SSO-23): at most `80(d + 1)K + 80` gates per segment for `K ≥ 1`.

Auto-approved 2026-11-23 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.TAYLORGATES

open Matrix QCertBench.CIRCUIT QCertBench.Query QCertBench.DENSITY QCertBench.TRACEDIST
  QCertBench.TAYLORSIM
open scoped Nat

noncomputable section

/-! ## The parameters of a segment -/

/-- `x = 2^d α t / r`: the segment's `(∑_ℓ α_ℓ) t/r` for `2^d` labels of weight `α`. -/
def xSeg (d : ℕ) (α t : ℝ) (r : ℕ) : ℝ :=
  2 ^ d * α * t / r

/-- The compensation `c = s_K(x)/2`, with TAYLORSIM's `s_K(x) = ∑_{k≤K} x^k/k!` (`sTrunc`). -/
def comp (x : ℝ) (K : ℕ) : ℝ :=
  sTrunc x K / 2

/-- The angle of the rotation qubit, `arccos c`: `R_y(arccos c)|0⟩ = √((1+c)/2)|0⟩ + √((1−c)/2)|1⟩`. -/
def compAngle (c : ℝ) : ℝ :=
  Real.arccos c

/-- `∑_{i<j≤K} x^{j−i} i!/j!`: the weight of the unary labels `1^j 0^{K−j}` with `j > i` relative to that of
`1^i 0^{K−i}`. -/
def unaryRatio (x : ℝ) (K i : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ioc i K, x ^ (j - i) * (i ! : ℝ) / (j ! : ℝ)

/-- The angle of unary qubit `i`, `θ_i = 2 arctan √(unaryRatio x K i)`. -/
def unaryAngle (x : ℝ) (K i : ℕ) : ℝ :=
  2 * Real.arctan (Real.sqrt (unaryRatio x K i))

/-! ## The circuit `B_t` -/

/-- The wires `(i − 1, i)` of the unary register, for `i ≠ 0`. -/
def chainW (K : ℕ) (i : Fin K) (hi : (i : ℕ) ≠ 0) : Fin 2 ↪ Fin K :=
  ⟨![⟨i - 1, by omega⟩, i], ARITH.injective_vec2 (fun h => hi (by
    have := congrArg Fin.val h
    simp only at this
    omega))⟩

/-- Gate `i` of the unary register: `R_y(θ_0)` on qubit `0`; `R_y(θ_i)` on qubit `i` controlled by qubit
`i − 1` for `i ≥ 1` (BCCKS15 p. 3). -/
def unaryInstr (x : ℝ) (K : ℕ) (i : Fin K) : Instr Gate K :=
  if hi : (i : ℕ) = 0 then ⟨Gate.Ry (unaryAngle x K i), AA.wire i⟩
  else ⟨Gate.ctrl (Gate.Ry (unaryAngle x K i)), chainW K i hi⟩

/-- The unary register's circuit, gate `0` first. -/
def unaryCirc (x : ℝ) (K : ℕ) : Circuit Gate K :=
  List.ofFn (unaryInstr x K)

/-- **The circuit `B_t`** on the `anc K d = 1 + (K + K d)` index qubits (TAYLORSIM's layout: the rotation
qubit, the unary qubits, the label qubits): `R_y(arccos c)` on the rotation qubit, the unary circuit, and a
Hadamard on each label qubit. -/
def prepCirc (x c : ℝ) (K d : ℕ) : Circuit Gate (anc K d) :=
  Circuit.mapWires (Fin.castAddEmb (K + K * d)) [⟨Gate.Ry (compAngle c), AA.wire 0⟩] ++
    Circuit.mapWires ((Fin.castAddEmb (K * d)).trans (Fin.natAddEmb 1)) (unaryCirc x K) ++
    Circuit.mapWires ((Fin.natAddEmb K).trans (Fin.natAddEmb 1)) (QPE.hadamards (K * d))

/-! ## One segment -/

variable {K d n : ℕ}

/-- A circuit on the index register as a program on index register and system. -/
def idxProg (C : Circuit Gate (anc K d)) : Prog d n (anc K d + n) :=
  Program.ofCircuit (Circuit.mapWires (Fin.castAddEmb n) C)

/-- `W = (B† ⊗ I) select(V) (B ⊗ I)` (BCCKS15 (9)) with the circuit `C` for `B` and its inverse circuit. -/
def wCirc (C : Circuit Gate (anc K d)) : Prog d n (anc K d + n) :=
  idxProg C ++ selProg K d n ++ idxProg (Circuit.inverse (fun _ g => g.adjoint) C)

/-- The work qubits of a segment: those of MCGATE's reflection on the `anc K d` index qubits. -/
abbrev work (K d : ℕ) : ℕ :=
  anc K d - 2

/-- A program on index register and system placed on the first wires of `(anc + n) + w`. -/
def lift (P : Prog d n (anc K d + n)) : Prog d n ((anc K d + n) + work K d) :=
  Circuit.mapWires (Fin.castAddEmb (work K d)) P

/-- The reflection `1 − 2|0⟩⟨0|` on the index register: MCGATE's `reflZeroCirc` on the index qubits and the
work qubits. -/
def reflProg : Prog d n ((anc K d + n) + work K d) :=
  Program.ofCircuit (Circuit.mapWires
    (MCGATE.sumEmb (Fin.castAddEmb n) (Function.Embedding.refl (Fin (work K d))))
    (MCGATE.reflZeroCirc (anc K d)))

/-- `−1` in four gates on the wire `w`: `X`, `R_π`, `X`, `R_π` (`R_π X R_π X = −1`). -/
def negCirc {N : ℕ} (w : Fin N) : Circuit Gate N :=
  MBU.oneC Gate.X w ++ MBU.oneC (Gate.phase Real.pi) w ++ MBU.oneC Gate.X w ++
    MBU.oneC (Gate.phase Real.pi) w

/-- The rotation qubit, wire `0` of index register and system. -/
def rotWire : Fin (anc K d + n) :=
  Fin.castAdd n (Fin.castAdd (K + K * d) 0)

/-- **One segment**, `A = −W R W† R W` (BCCKS15 (12)) with the circuit `C` for `B`, on index register, system
and work qubits. -/
def segOf (C : Circuit Gate (anc K d)) : Prog d n ((anc K d + n) + work K d) :=
  lift (wCirc C) ++ reflProg ++ lift (dagger (wCirc C)) ++ reflProg ++ lift (wCirc C) ++
    lift (Program.ofCircuit (negCirc rotWire))

/-- The operator of one segment on index register and system: `−W R W† R W` (item ROAA's `ampA`) with
`W = (B† ⊗ I) select(V) (B ⊗ I)` (item LCUEXACT's `lcuOp`), when the box is `O`. -/
def segOp (B : Op (anc K d)) (O : Op (d + n)) : Op (anc K d + n) :=
  ROAA.ampA (LCUEXACT.lcuOp B (Program.eval (boxes O) (selProg K d n)))

/-- **The segment `S_t`** of the simulation for time `t` in `r` segments, `2^d` labels of weight `α`, order
`K`: `segOf` with `B_t = prepCirc x c K d`, `x = 2^d α t/r`, `c = s_K(x)/2`. -/
def segT (d n K r : ℕ) (α t : ℝ) : Prog d n ((anc K d + n) + work K d) :=
  segOf (prepCirc (xSeg d α t r) (comp (xSeg d α t r) K) K d)

/-- The operator of `S_t` on index register and system. -/
def segOpT (d n K r : ℕ) (α t : ℝ) (O : Op (d + n)) : Op (anc K d + n) :=
  segOp (MBU.gateOp (prepCirc (xSeg d α t r) (comp (xSeg d α t r) K) K d)) O

/-- The number of gates of a program: its instructions that are elementary gates, not calls. -/
def gates {N : ℕ} (P : Prog d n N) : ℕ :=
  Circuit.count (fun _ s => s.isLeft) P

/-- Every gate of the program acts on at most two qubits (calls of the box are not gates). -/
def GateArity2 {N : ℕ} (P : Prog d n N) : Prop :=
  ∀ i ∈ P, i.gate.isLeft = true → i.arity ≤ 2

/-! ## The claims -/

/-- **`B_t`, BCCKS15 (21) and p. 3's "easily achieved in `O(K)`"**, for equal weights and the rotation
qubit: for `x ≥ 0` and `|c| ≤ 1`, `prepCirc x c K d` maps `|0⟩` to TAYLORSIM's `vB` for `2^d` labels of any
weight `α > 0`; it has `1 + K + K d` gates, all of arity at most 2. -/
def Prep : Prop :=
  ∀ (K d : ℕ) (α x c : ℝ), 0 < α → 0 ≤ x → |c| ≤ 1 →
    act (MBU.gateOp (prepCirc x c K d)) (ket 0) = vB (fun _ : Fin (2 ^ d) => α) x c K d ∧
      Circuit.size (prepCirc x c K d) = anc K d ∧ MCGATE.TwoQubit (prepCirc x c K d)

/-- **(1) Calls** (TAYLORSIM's `segCalls`; BCCKS15 p. 3): for every circuit `C` of `B`, a segment makes
exactly `2K` controlled calls of `select(H)` and `K` controlled calls of `select(H)†`, and no other call. -/
def Calls : Prop :=
  ∀ (K d n : ℕ) (C : Circuit Gate (anc K d)),
    (∀ i c, Program.calls i c (segOf (n := n) C) = segCalls K i c) ∧
      Program.queries (segOf (n := n) C) = 3 * K

/-- **The segment implements `A`**: for every circuit `C` of `B` and every box `O`, `segOf C` implements
`segOp (B) O` on index register and system with `anc − 2` clean work qubits (MCGATE's `CleanImpl`), and
`segOp B O` is the operator of TAYLORSIM's `segProg` for `B`. -/
def Implements : Prop :=
  ∀ (K d n : ℕ) (C : Circuit Gate (anc K d)) (O : Op (d + n)),
    MCGATE.CleanImpl (interp (boxes O)) (segOf (n := n) C) (segOp (MBU.gateOp C) O) ∧
      ∀ hB : DYSONSIM.Realizable (MBU.gateOp C),
        Program.eval (boxes O) (segProg (n := n) hB) = segOp (MBU.gateOp C) O

/-- **(2) Gates**: a segment has `6|C| + 3(K + 1) + 4 + 2|R|` gates, `R` MCGATE's reflection on the index
register; for `K ≥ 1` and `C` with `1 + K + K d` gates of arity at most 2, every gate of the segment has arity
at most 2, there are at most `80(d + 1)K + 80` gates, and at most `(d + 1)K + 1` work qubits. -/
def Gates : Prop :=
  ∀ (K d n : ℕ) (C : Circuit Gate (anc K d)),
    gates (segOf (n := n) C) =
        6 * Circuit.size C + 3 * (K + 1) + 4 + 2 * Circuit.size (MCGATE.reflZeroCirc (anc K d)) ∧
      (1 ≤ K → Circuit.size C = anc K d → MCGATE.TwoQubit C →
        GateArity2 (segOf (n := n) C) ∧ gates (segOf (n := n) C) ≤ 80 * (d + 1) * K + 80 ∧
          work K d ≤ (d + 1) * K + 1)

/-- **(3) Error** (TAYLORSIM's `seg_error`, extended to density operators; BCCKS15 (16)): if
`2^d α t_max ≤ r ln 2` and `∑_{k>K} (ln 2)^k/k! ≤ δ`, then for every `t ∈ [0, t_max]`, all unitary `H_ℓ` with
`H = α ∑_ℓ H_ℓ` Hermitian, every `select(H)` box `O` and every density operator `σ`, the segment channel of
`S_t` maps `σ` to a density operator within `28δ` of `e^{−iHt/r} σ e^{iHt/r}`, and `r` of them map `σ` to a
density operator within `28rδ` of `e^{−iHt} σ e^{iHt}`. -/
def SegError : Prop :=
  ∀ (d n K r : ℕ) (α tmax δ : ℝ), 1 ≤ r → 0 < α → 0 ≤ tmax → 2 ^ d * α * tmax ≤ r * Real.log 2 →
    DYSONTRUNC.expTail (K + 1) (Real.log 2) ≤ δ →
    ∀ (Hs : Fin (2 ^ d) → Op n) (O : Op (d + n)), (∀ ℓ, Hs ℓ ∈ unitaryGroup (Qubits n) ℂ) →
      (ham (fun _ => α) Hs).IsHermitian → IsSelectH Hs O →
      ∀ t ∈ Set.Icc 0 tmax, ∀ σ : Op n, IsDensity σ →
        IsDensity (segChannel (segOpT d n K r α t O) σ) ∧
          traceDist (segChannel (segOpT d n K r α t O) σ)
              (evol (ham (fun _ => α) Hs) (t / r) * σ * (evol (ham (fun _ => α) Hs) (t / r))ᴴ) ≤ 28 * δ ∧
          IsDensity ((segChannel (segOpT d n K r α t O))^[r] σ) ∧
          traceDist ((segChannel (segOpT d n K r α t O))^[r] σ)
              (evol (ham (fun _ => α) Hs) t * σ * (evol (ham (fun _ => α) Hs) t)ᴴ) ≤ 28 * r * δ

/-- **The order `K`** (TAYLORSIM's `order`): `order T ε ≥ 1` gives the tail bound of `SegError` with
`δ = ε/(28 numSeg T)` (TAYLORSIM's `stepError`), and it satisfies TAYLORSIM's `OrderBound`. -/
def Order : Prop :=
  (∀ T ε : ℝ, 0 < ε →
    1 ≤ order T ε ∧ DYSONTRUNC.expTail (order T ε + 1) (Real.log 2) ≤ stepError T ε) ∧ OrderBound

/-- **(4) Continuity** (issue SSO-22 (c)): for fixed `d, n, K, r, α` and every box `O`, the operator of `S_t`,
the operator `segOpT` and every iterate of the segment channel on every `σ` are continuous in `t`. -/
def Continuity : Prop :=
  ∀ (d n K r : ℕ) (α : ℝ) (O : Op (d + n)),
    Continuous (fun t => Program.eval (boxes O) (segT d n K r α t)) ∧
      Continuous (fun t => segOpT d n K r α t O) ∧
      ∀ (k : ℕ) (σ : Op n), Continuous (fun t => (segChannel (segOpT d n K r α t O))^[k] σ)

/-- **Block `taylorgates`**: the circuit `B_t`, (1) calls, the implementation of `A`, (2) gates, (3) the error
and the order, (4) continuity. -/
def Statement : Prop :=
  Prep ∧ Calls ∧ Implements ∧ Gates ∧ SegError ∧ Order ∧ Continuity

end

end QCertBench.TAYLORGATES
