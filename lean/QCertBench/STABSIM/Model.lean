import QCertBench.PAULI.Model

/-!
# STABSIM: the Aaronson–Gottesman tableau algorithm (definitions)

Item `STABSIM` (`items/STABSIM/ITEM.md`), library block `stabsim`, the STAB family's target. This
file only defines; it states nothing. `QCertBench.STABSIM.Statement` states the item's claims.

## Sources

* S. Aaronson, D. Gottesman, *Improved simulation of stabilizer circuits*, arXiv:quant-ph/0406196v5
  (library source `AG04`), §III, pp. 4–5: the tableau, `rowsum`, the initial tableau, the CNOT,
  Hadamard, phase and measurement procedures, the symplectic inner product, Proposition 3.
* D. Gottesman, *Stabilizer codes and quantum error correction*, arXiv:quant-ph/9705052v1 (library
  source `Got97`), §5.7, p. 52: the classical simulation argument, credited to Knill.

Formulas checked against rendered PDF pages on 2026-11-09 (AG04 pp. 4–5).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Gates, wires, measurement and states** are PAULI's and CIRCUIT's: `CliffordGate` (`H`,
  `P = diag(1, i)`, `CNOT` with the control on its first wire) placed by CIRCUIT's `Instr`; a
  measurement of wire `a` in the computational basis is CIRCUIT's `measProj (wire a)`, with the
  Born probability `prob` and the state after the outcome `post`; the start is PAULI's `ketZero n`.
  AG04's qubit `a ∈ {1, …, n}` is wire `a - 1`.
* **Bits** are `ZMod 2`, so `⊕` is `+` and a product of bits is `*`.
* **The tableau** has AG04's `2n` rows. Row `.inl h` is AG04's row `h + 1` (the destabilizer
  `R_{h+1}`), row `.inr h` is AG04's row `n + h + 1` (the stabilizer `R_{n+h+1}`), so AG04's `p - n`
  is `.inl q` when `p` is `.inr q`. Each row holds `x_{i1}, …, x_{in}`, `z_{i1}, …, z_{in}` and `r_i`.
  AG04's scratch row `2n + 1` is the `scratch` field of `Machine`, next to the tableau.
* **The bits of one wire** encode the Pauli matrix with `x = 1, z = 0` as `X`, `x = z = 1` as `Y`
  and `x = 0, z = 1` as `Z`, and `r_i = 1` is the sign `-1`. This is the code that AG04's example
  tableau, its initial tableau, its `g` and its gate rules use; AG04's sentence "00 means I,
  01 means X, 11 means Y, and 10 means Z" lists the two bits in the other order (`ITEM.md`).
* **Steps.** Every procedure is a program in `Costed`, which returns its result together with its
  number of elementary steps, so the cost comes from the same program as the result. One step is
  one `tick`: one pass through a loop body, or one assignment of a phase bit. Each loop body below
  reads and writes a constant number of bits and integers (at most four bits and one integer), apart
  from the `rowsum` calls inside the measurement loops, whose steps are counted inside `rowsum`.
* **Randomness.** A measurement takes one random bit, `coin`; AG04 uses it in Case I ("`r_p` is 0 or
  1 with equal probability") and Case II ignores it. A run of a circuit takes one bit per measurement,
  and `simProb` is the output distribution for uniformly random bits.
-/

namespace QCertBench.STABSIM

open Matrix QCertBench.CIRCUIT QCertBench.PAULI

/-! ## Counting steps -/

/-- A classical computation: `val` is its result and `cost` its number of elementary steps. -/
structure Costed (α : Type) where
  /-- The result. -/
  val : α
  /-- The number of elementary steps. -/
  cost : ℕ

instance : Monad Costed where
  pure a := ⟨a, 0⟩
  bind x f := ⟨(f x.val).val, x.cost + (f x.val).cost⟩

/-- One elementary step. -/
def tick : Costed Unit := ⟨(), 1⟩

/-- The loop `for i in l`: one step for each pass, plus the steps of the body. -/
def forEach {σ ι : Type} (l : List ι) (body : σ → ι → Costed σ) (init : σ) : Costed σ :=
  l.foldlM (fun s i => do tick; body s i) init

/-! ## The tableau -/

/-- One row of AG04's tableau: the bits `x_{i1}, …, x_{in}`, `z_{i1}, …, z_{in}` and the phase bit
`r_i`. -/
structure Row (n : ℕ) where
  /-- The bits `x_{i1}, …, x_{in}`. -/
  x : Fin n → ZMod 2
  /-- The bits `z_{i1}, …, z_{in}`. -/
  z : Fin n → ZMod 2
  /-- The phase bit `r_i`: `1` for the sign `-1`. -/
  r : ZMod 2

/-- A row as its `2n + 1` bits. -/
def Row.equivProd (n : ℕ) : Row n ≃ (Fin n → ZMod 2) × (Fin n → ZMod 2) × ZMod 2 where
  toFun R := (R.x, R.z, R.r)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) : Fintype (Row n) := Fintype.ofEquiv _ (Row.equivProd n).symm

instance (n : ℕ) : DecidableEq (Row n) := (Row.equivProd n).decidableEq

/-- The row indices: `.inl h` is AG04's destabilizer row `h + 1`, `.inr h` its stabilizer row
`n + h + 1`. -/
abbrev RowIdx (n : ℕ) : Type := Fin n ⊕ Fin n

/-- AG04 §III: the tableau, rows `1` to `2n`. -/
abbrev Tableau (n : ℕ) : Type := RowIdx n → Row n

/-- AG04's rows in its order `1, …, 2n`. -/
def allRows (n : ℕ) : List (RowIdx n) :=
  (List.finRange n).map Sum.inl ++ (List.finRange n).map Sum.inr

/-- The Pauli matrix of the bits `x z` of one wire, as PAULI's label (`0 = I, 1 = X, 2 = Y, 3 = Z`):
`x = 1, z = 0` is `X`, `x = z = 1` is `Y`, `x = 0, z = 1` is `Z`. -/
def pauliLabel (x z : ZMod 2) : Fin 4 :=
  if x = 0 then (if z = 0 then 0 else 3) else (if z = 0 then 1 else 2)

/-- The Pauli string `P_1 ⋯ P_n` of a row. -/
def Row.label {n : ℕ} (R : Row n) : PauliIndex n :=
  fun j => pauliLabel (R.x j) (R.z j)

/-- AG04 §III: the operator `R_i = ±P_1 ⋯ P_n` of a row; the sign is `-1` when `r_i = 1`. -/
noncomputable def Row.op {n : ℕ} (R : Row n) : Op n :=
  ((-1 : ℂ) ^ R.r.val) • pauliString R.label

/-- AG04 §III: the symplectic inner product
`R_h · R_i = x_{h1} z_{i1} ⊕ ⋯ ⊕ x_{hn} z_{in} ⊕ x_{i1} z_{h1} ⊕ ⋯ ⊕ x_{in} z_{hn}`. -/
def symp {n : ℕ} (Rh Ri : Row n) : ZMod 2 :=
  ∑ j, Rh.x j * Ri.z j + ∑ j, Ri.x j * Rh.z j

/-- AG04 §III: the initial tableau of `|0⟩^{⊗n}`: `r_i = 0`, `x_{ij} = δ_{ij}`,
`z_{ij} = δ_{(i-n)j}`. -/
def initTableau (n : ℕ) : Tableau n
  | .inl i => ⟨fun j => if i = j then 1 else 0, fun _ => 0, 0⟩
  | .inr i => ⟨fun _ => 0, fun j => if i = j then 1 else 0, 0⟩

/-- The row of zeros: AG04's scratch row `2n + 1` in the initial state. -/
def zeroRow (n : ℕ) : Row n :=
  ⟨fun _ => 0, fun _ => 0, 0⟩

/-! ## `rowsum` -/

/-- AG04 §III: `g(x₁, z₁, x₂, z₂)`, the exponent of `i` in the product of the Pauli matrices of
`x₁z₁` and `x₂z₂`: `0` if `x₁ = z₁ = 0`; `z₂ - x₂` if `x₁ = z₁ = 1`; `z₂(2x₂ - 1)` if `x₁ = 1, z₁ = 0`;
`x₂(1 - 2z₂)` if `x₁ = 0, z₁ = 1`. -/
def gExp (x₁ z₁ x₂ z₂ : ZMod 2) : ℤ :=
  if x₁ = 0 ∧ z₁ = 0 then 0
  else if x₁ = 1 ∧ z₁ = 1 then (z₂.val : ℤ) - x₂.val
  else if x₁ = 1 ∧ z₁ = 0 then (z₂.val : ℤ) * (2 * x₂.val - 1)
  else (x₂.val : ℤ) * (1 - 2 * z₂.val)

/-- AG04 §III, `rowsum(h, i)`, on the rows `R_h` and `R_i`; the result is the new row `h`.
The phase bit: `r_h := 0` if `2r_h + 2r_i + ∑_j g(x_{ij}, z_{ij}, x_{hj}, z_{hj}) ≡ 0 (mod 4)`, and
`r_h := 1` if it is `≡ 2`; for an odd sum AG04 assigns nothing, so `r_h` is kept. Then
`x_{hj} := x_{ij} ⊕ x_{hj}` and `z_{hj} := z_{ij} ⊕ z_{hj}` for all `j`. -/
def rowsum {n : ℕ} (Rh Ri : Row n) : Costed (Row n) := do
  let s ← forEach (List.finRange n)
    (fun s j => pure (s + gExp (Ri.x j) (Ri.z j) (Rh.x j) (Rh.z j)))
    (2 * (Rh.r.val : ℤ) + 2 * (Ri.r.val : ℤ))
  tick
  let r : ZMod 2 := if s % 4 = 0 then 0 else if s % 4 = 2 then 1 else Rh.r
  forEach (List.finRange n)
    (fun R j => pure ⟨Function.update R.x j (Ri.x j + R.x j),
      Function.update R.z j (Ri.z j + R.z j), R.r⟩)
    ⟨Rh.x, Rh.z, r⟩

/-! ## Gates -/

/-- AG04, Hadamard on qubit `a`, one row: `r := r ⊕ x_a z_a`, and swap `x_a` with `z_a`. -/
def hRow {n : ℕ} (a : Fin n) (R : Row n) : Row n :=
  ⟨Function.update R.x a (R.z a), Function.update R.z a (R.x a), R.r + R.x a * R.z a⟩

/-- AG04, phase on qubit `a`, one row: `r := r ⊕ x_a z_a`, then `z_a := z_a ⊕ x_a`. -/
def pRow {n : ℕ} (a : Fin n) (R : Row n) : Row n :=
  ⟨R.x, Function.update R.z a (R.z a + R.x a), R.r + R.x a * R.z a⟩

/-- AG04, CNOT from control `a` to target `b`, one row: `r := r ⊕ x_a z_b (x_b ⊕ z_a ⊕ 1)`,
`x_b := x_b ⊕ x_a`, `z_a := z_a ⊕ z_b`. -/
def cnotRow {n : ℕ} (a b : Fin n) (R : Row n) : Row n :=
  ⟨Function.update R.x b (R.x b + R.x a), Function.update R.z a (R.z a + R.z b),
    R.r + R.x a * R.z b * (R.x b + R.z a + 1)⟩

/-- "For all `i ∈ {1, …, 2n}`": the row update `f` on every row, one step per row. -/
def forAllRows {n : ℕ} (f : Row n → Row n) (T : Tableau n) : Costed (Tableau n) :=
  forEach (allRows n) (fun T i => pure (Function.update T i (f (T i)))) T

/-- AG04 §III: the procedure for one gate of a stabilizer circuit. -/
def gateStep {n : ℕ} : Instr CliffordGate n → Tableau n → Costed (Tableau n)
  | ⟨.H, w⟩ => forAllRows (hRow (w 0))
  | ⟨.P, w⟩ => forAllRows (pRow (w 0))
  | ⟨.CNOT, w⟩ => forAllRows (cnotRow (w 0) (w 1))

/-! ## Measurement -/

/-- AG04, measurement of qubit `a`: "check whether there exists a `p ∈ {n+1, …, 2n}` such that
`x_{pa} = 1`", and take the smallest. The result `some q` is AG04's `p = n + q + 1`. -/
def findP {n : ℕ} (a : Fin n) (T : Tableau n) : Costed (Option (Fin n)) :=
  forEach (List.finRange n)
    (fun p q => pure (match p with
      | some p => some p
      | none => if (T (.inr q)).x a = 1 then some q else none))
    none

/-- Write the bits of `R` over the row `S`: one step per column, one for the phase bit. -/
def writeBits {n : ℕ} (R S : Row n) : Costed (Row n) := do
  let S ← forEach (List.finRange n)
    (fun S j => pure ⟨Function.update S.x j (R.x j), Function.update S.z j (R.z j), S.r⟩) S
  tick
  pure ⟨S.x, S.z, R.r⟩

/-- Set row `i` of the tableau to `R`, bit by bit. -/
def writeRow {n : ℕ} (i : RowIdx n) (R : Row n) (T : Tableau n) : Costed (Tableau n) := do
  let S ← writeBits R (T i)
  pure (Function.update T i S)

/-- AG04, measurement Case I, with `p = .inr q` and the random bit `coin`: first `rowsum(i, p)` for
every `i ≠ p` with `x_{ia} = 1`; second, row `p - n` := row `p`; third, row `p` := `0` except
`r_p = coin` and `z_{pa} = 1`. -/
def measRandom {n : ℕ} (a q : Fin n) (coin : ZMod 2) (T : Tableau n) : Costed (Tableau n) := do
  let T ← forEach (allRows n)
    (fun T i => if i ≠ .inr q ∧ (T i).x a = 1 then do
        let R ← rowsum (T i) (T (.inr q))
        pure (Function.update T i R)
      else pure T)
    T
  let T ← writeRow (.inl q) (T (.inr q)) T
  writeRow (.inr q) ⟨fun _ => 0, fun j => if j = a then 1 else 0, coin⟩ T

/-- AG04, measurement Case II, with the scratch row `S`: first set it to `0`, then
`rowsum(2n+1, i+n)` for every `i ∈ {1, …, n}` with `x_{ia} = 1`. The outcome is its `r`. -/
def measDet {n : ℕ} (a : Fin n) (T : Tableau n) (S : Row n) : Costed (Row n) := do
  let S ← writeBits (zeroRow n) S
  forEach (List.finRange n)
    (fun S i => if (T (.inl i)).x a = 1 then rowsum S (T (.inr i)) else pure S)
    S

/-- The state of AG04's algorithm: the tableau and the scratch row `2n + 1`. -/
structure Machine (n : ℕ) where
  /-- The tableau, rows `1` to `2n`. -/
  tab : Tableau n
  /-- The scratch row `2n + 1`. -/
  scratch : Row n

/-- AG04's initial state for `|0⟩^{⊗n}`. -/
def initMachine (n : ℕ) : Machine n :=
  ⟨initTableau n, zeroRow n⟩

/-- AG04, measurement of qubit `a` in the standard basis: Case I if some stabilizer row has
`x_{pa} = 1` (outcome `r_p`), Case II otherwise (outcome `r_{2n+1}`). -/
def measStep {n : ℕ} (a : Fin n) (coin : ZMod 2) (m : Machine n) :
    Costed (ZMod 2 × Machine n) := do
  let p ← findP a m.tab
  match p with
  | some q => do
      let T ← measRandom a q coin m.tab
      pure ((T (.inr q)).r, ⟨T, m.scratch⟩)
  | none => do
      let S ← measDet a m.tab m.scratch
      pure (S.r, ⟨m.tab, S⟩)

/-! ## Stabilizer circuits and the simulation -/

/-- AG04 §II–§III: one instruction of a stabilizer circuit: a gate, or a measurement of a wire in
the computational basis. -/
inductive StabInstr (n : ℕ) where
  /-- A CNOT, Hadamard or phase gate on its wires. -/
  | gate (i : Instr CliffordGate n)
  /-- A measurement of wire `a` in the computational basis. -/
  | meas (a : Fin n)

/-- Whether an instruction is a measurement. -/
def StabInstr.isMeas {n : ℕ} : StabInstr n → Bool
  | .gate _ => false
  | .meas _ => true

/-- A stabilizer circuit: its instructions in time order. -/
abbrev StabCircuit (n : ℕ) : Type := List (StabInstr n)

/-- The number of measurements. -/
def StabCircuit.numMeas {n : ℕ} (C : StabCircuit n) : ℕ :=
  C.countP StabInstr.isMeas

/-- The number of gates. -/
def StabCircuit.numGates {n : ℕ} (C : StabCircuit n) : ℕ :=
  C.countP fun i => !i.isMeas

/-- AG04 §III, "the algorithm proceeds through the gates in order": the outcomes and the final
state. `coins` holds one random bit per measurement, in order. -/
def simulate {n : ℕ} : StabCircuit n → List (ZMod 2) → Machine n →
    Costed (List (ZMod 2) × Machine n)
  | [], _, m => pure ([], m)
  | .gate i :: C, coins, m => do
      let T ← gateStep i m.tab
      simulate C coins ⟨T, m.scratch⟩
  | .meas a :: C, coins, m => do
      let r ← measStep a (coins.headD 0) m
      let s ← simulate C coins.tail r.2
      pure (r.1 :: s.1, s.2)

/-- The probability that the algorithm, started in `|0⟩^{⊗n}`, outputs the outcomes `o`, when its
random bits are uniform: one bit per measurement. -/
noncomputable def simProb {n : ℕ} (C : StabCircuit n) (o : List (ZMod 2)) : ℝ :=
  ((Finset.univ.filter fun c : Fin C.numMeas → ZMod 2 =>
      (simulate C (List.ofFn c) (initMachine n)).val.1 = o).card : ℝ) / 2 ^ C.numMeas

/-! ## The quantum circuit -/

/-- The Born-rule probability that the stabilizer circuit, run on `φ`, gives the outcomes `o`, one per
measurement in order: the product of CIRCUIT's `prob` along the branch, each measurement acting on
the state `post` that the previous outcomes leave. -/
noncomputable def qProb {n : ℕ} : StabCircuit n → List (ZMod 2) → State n → ℝ
  | [], [], _ => 1
  | [], _ :: _, _ => 0
  | .gate i :: C, o, φ => qProb C o (act (i.eval cliffordMat) φ)
  | .meas _ :: _, [], _ => 0
  | .meas a :: C, b :: o, φ =>
      prob (measProj (wire a)) φ ![b] * qProb C o (post (measProj (wire a)) φ ![b])

/-- The state that the stabilizer circuit leaves, run on `φ`, after the outcomes `o`. -/
noncomputable def qState {n : ℕ} : StabCircuit n → List (ZMod 2) → State n → State n
  | [], _, φ => φ
  | .gate i :: C, o, φ => qState C o (act (i.eval cliffordMat) φ)
  | .meas _ :: _, [], φ => φ
  | .meas a :: C, b :: o, φ => qState C o (post (measProj (wire a)) φ ![b])

end QCertBench.STABSIM
