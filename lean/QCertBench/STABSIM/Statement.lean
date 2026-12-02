import QCertBench.STABSIM.Model

/-!
# STABSIM: the Gottesman–Knill theorem with the Aaronson–Gottesman tableau algorithm (statement)

Item `STABSIM` (`items/STABSIM/ITEM.md`), library block `stabsim`. The definitions are in
`QCertBench.STABSIM.Model`, whose header records the model. This file states; it proves nothing.
`QCertBench.STABSIM.Main` proves `statement : Statement`.

## What is stated

* `TableauBits`, `InitialTableau`: AG04 §III's `2n(2n+1)` bits, and the initial tableau of
  `|0⟩^{⊗n}`, whose stabilizer rows are `Z_1, …, Z_n` (Got97 §5.7: "the stabilizer is σz1, σz2, …").
* `SymplecticCommutation`, `Rowsum`, `GateUpdates`: AG04 §III's commutation fact, `rowsum`, and the
  CNOT, Hadamard and phase procedures (correct "by previous analyses by Gottesman", AG04 ref. [13]).
* `GottesmanKnill`: the block's first sentence (Got97 §5.7, credited to Knill) with AG04's
  algorithm: for every stabilizer circuit the algorithm's outcomes have the Born distribution, and
  its stabilizer rows fix the state of the branch and determine it.
* `MeasurementCases`: AG04's Case I gives a random outcome, Case II a determinate one.
* `Proposition3`: AG04 Proposition 3. AG04 prints it without a proof ("it is not hard to show"); it
  is here because the proof of the determinate case uses it (AGENTS.md rule 4), and it is not counted
  as a source theorem. Its "`R_1, …, R_{2n}` generate `𝒫ₙ`" is false as printed, since the rows
  generate no `i·I`; it is stated with `i·I` added (`ITEM.md`, STABSIM-2).
* `Costs`: AG04's `O(n)` per gate and `O(n²)` per measurement, as explicit step counts of the
  programs above, and the whole simulation.

Not stated: AG04 Theorem 4 and the `⊕L`-hardness remark (complexity classes are outside the model,
STABSIM-4), and AG04 §III's last paragraph on inner products (not in the block).
-/

namespace QCertBench.STABSIM

open Matrix QCertBench.CIRCUIT QCertBench.PAULI

noncomputable section

/-- **AG04 §III**: the tableau holds `2n(2n + 1)` bits: `2n` rows of `2n + 1` bits. -/
def TableauBits : Prop :=
  ∀ n : ℕ, Fintype.card (Tableau n) = 2 ^ (2 * n * (2 * n + 1))

/-- **AG04 §III and Got97 §5.7**: in the initial tableau the stabilizer rows are `Z_1, …, Z_n` and
the destabilizer rows `X_1, …, X_n`. -/
def InitialTableau : Prop :=
  ∀ (n : ℕ) (j : Fin n),
    (initTableau n (.inr j)).op = pauliString (Function.update (fun _ => 0) j 3) ∧
    (initTableau n (.inl j)).op = pauliString (Function.update (fun _ => 0) j 1)

/-- **AG04 §III**: "`R_h` commutes with `R_i` if the symplectic inner product equals `0`, and
anticommutes with `R_i` if `R_h · R_i = 1`." -/
def SymplecticCommutation : Prop :=
  ∀ (n : ℕ) (Rh Ri : Row n),
    Rh.op * Ri.op = ((-1 : ℂ) ^ (symp Rh Ri).val) • (Ri.op * Rh.op)

/-- **AG04 §III, `rowsum(h, i)`**: when `R_h` and `R_i` commute, it sets `R_h` to the product
`R_i R_h` ("sets generator `h` equal to `i + h`"), phase included. -/
def Rowsum : Prop :=
  ∀ (n : ℕ) (Rh Ri : Row n), symp Rh Ri = 0 → (rowsum Rh Ri).val.op = Ri.op * Rh.op

/-- **AG04 §III, the CNOT, Hadamard and phase procedures**: a gate `U` replaces every row `R` of the
tableau by `U R U†`. -/
def GateUpdates : Prop :=
  ∀ (n : ℕ) (i : Instr CliffordGate n) (T : Tableau n) (k : RowIdx n),
    ((gateStep i T).val k).op = i.eval cliffordMat * (T k).op * (i.eval cliffordMat)ᴴ

/-- **The Gottesman–Knill theorem** (Got97 §5.7, credited to Knill), with AG04 §III's tableau
algorithm. For every stabilizer circuit on `n` qubits started in `|0⟩^{⊗n}`:
1. the algorithm's output distribution, with one uniformly random bit per measurement, is the Born
   distribution of the outcomes;
2. on every run, the state `ψ` of the branch with the algorithm's outcomes is a unit vector, the
   stabilizer rows of the final tableau fix `ψ`, and every unit vector they all fix equals `ψ` up to
   a global phase. -/
def GottesmanKnill : Prop :=
  ∀ (n : ℕ) (C : StabCircuit n),
    (∀ o : List (ZMod 2), simProb C o = qProb C o (ketZero n)) ∧
    ∀ c : Fin C.numMeas → ZMod 2,
      let res := (simulate C (List.ofFn c) (initMachine n)).val
      let ψ := qState C res.1 (ketZero n)
      ‖ψ‖ = 1 ∧ (∀ h, act (res.2.tab (.inr h)).op ψ = ψ) ∧
        ∀ φ : State n, ‖φ‖ = 1 → (∀ h, act (res.2.tab (.inr h)).op φ = φ) → EqUpToPhase φ ψ

/-- **AG04 §III, the two cases of a measurement.** After any run, a measurement of wire `a` that
finds a stabilizer row with `x_{pa} = 1` (Case I) has both outcomes with probability `1/2`; otherwise
(Case II) the outcome that the algorithm returns has probability `1`. -/
def MeasurementCases : Prop :=
  ∀ (n : ℕ) (C : StabCircuit n) (c : Fin C.numMeas → ZMod 2) (a : Fin n),
    let res := (simulate C (List.ofFn c) (initMachine n)).val
    let ψ := qState C res.1 (ketZero n)
    ((findP a res.2.tab).val ≠ none → ∀ b : ZMod 2, prob (measProj (wire a)) ψ ![b] = 1 / 2) ∧
    ((findP a res.2.tab).val = none →
      prob (measProj (wire a)) ψ ![(measDet a res.2.tab res.2.scratch).val.r] = 1)

/-- **AG04 Proposition 3**, the invariants of the tableau algorithm, after every run, for the state
`ψ` of the branch: (i) `R_{n+1}, …, R_{2n}` generate `S(|ψ⟩)`, and `R_1, …, R_{2n}` together with
`i·I` generate `𝒫ₙ`; (ii) `R_1, …, R_n` commute; (iii) `R_h` anticommutes with `R_{h+n}`; (iv) `R_i`
commutes with `R_{h+n}` for `i ≠ h`. A local derivation: AG04 prints no proof (STABSIM-1), and the
`i·I` is a correction (STABSIM-2). -/
def Proposition3 : Prop :=
  ∀ (n : ℕ) (C : StabCircuit n) (c : Fin C.numMeas → ZMod 2),
    let res := (simulate C (List.ofFn c) (initMachine n)).val
    let T := res.2.tab
    let ψ := qState C res.1 (ketZero n)
    Subgroup.closure {U : UOp n | ∃ h, (U : Op n) = (T (.inr h)).op} = pauliStabilizer ψ ∧
    Subgroup.closure ({U : UOp n | ∃ k, (U : Op n) = (T k).op} ∪
        {U : UOp n | (U : Op n) = Complex.I • 1}) = pauliGroup n ∧
    (∀ h k, (T (.inl h)).op * (T (.inl k)).op = (T (.inl k)).op * (T (.inl h)).op) ∧
    (∀ h, (T (.inl h)).op * (T (.inr h)).op = -((T (.inr h)).op * (T (.inl h)).op)) ∧
    (∀ i h, i ≠ h → (T (.inl i)).op * (T (.inr h)).op = (T (.inr h)).op * (T (.inl i)).op)

/-- **AG04 §III, the cost**: "`O(n)` time for each gate" and `O(n²)` for a measurement, as step counts
of the procedures above, with one constant `K` for every `n`, every tableau and every random bit;
so a whole circuit takes at most `K((n+1)·#gates + (n+1)²·#measurements)` steps. -/
def Costs : Prop :=
  ∃ K : ℕ, ∀ n : ℕ,
    (∀ (i : Instr CliffordGate n) (T : Tableau n), (gateStep i T).cost ≤ K * (n + 1)) ∧
    (∀ (a : Fin n) (coin : ZMod 2) (m : Machine n), (measStep a coin m).cost ≤ K * (n + 1) ^ 2) ∧
    (∀ (C : StabCircuit n) (coins : List (ZMod 2)) (m : Machine n),
      (simulate C coins m).cost ≤ K * ((n + 1) * C.numGates + (n + 1) ^ 2 * C.numMeas))

/-- The statement of item `STABSIM`. -/
def Statement : Prop :=
  TableauBits ∧ InitialTableau ∧ SymplecticCommutation ∧ Rowsum ∧ GateUpdates ∧ GottesmanKnill ∧
    MeasurementCases ∧ Proposition3 ∧ Costs

end

end QCertBench.STABSIM
