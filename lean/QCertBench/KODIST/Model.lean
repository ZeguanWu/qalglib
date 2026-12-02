import QCertBench.CODEACCESS.Model
import QCertBench.AE.Defs

/-!
# KODIST: distinguishing small and large means with `O(1/ε)` samples (model)

Item `KODIST` (`items/KODIST/ITEM.md`), library block `kodist` (family MEAN). This file only
defines; `QCertBench.KODIST.Statement` states the claims. Both files are frozen, with the shared
model `QCertBench.CODEACCESS.Model`.

## Source

R. Kothari, R. O'Donnell, arXiv:2208.07544v1 (library `KO`), §1.1 (Theorem 1.3, p. 3) and §3
(pp. 11–19): `𝒰 = REFL_p · ROT_y` (14); `REFL_p = 𝒫(2|0⃗⟩⟨0⃗| − 𝟙)𝒫†` (Definition 3.1, (15));
`ROT_y |ℓ⟩|garbage_ℓ⟩ = e^{iα_ℓ}|ℓ⟩|garbage_ℓ⟩` with `α_ℓ = −2 arctan y_ℓ` (Definition 3.2,
(16)–(17)); Remark 3.3 (controlled-`𝒰` from four uses of the code); `|z⟩ = ∑_ℓ z_ℓ √p(ℓ)
|ℓ⟩|garbage_ℓ⟩` (Notation 3.9, (23)); the proof of Theorem 3.19 (p. 17): phase estimation on `𝒰`
from `|1⟩ = 𝒫|0⃗⟩` with accuracy `ε/6` and confidence `δ = 1/9`, deciding by `θ' ≷ 1.42ε`; and
Remark 3.20 (rescaling `y` and `ε` by `s₀ = 1/16`).

## Model (each point is a reading choice in `ITEM.md`)

* **Operators on the code register** (`a + g` qubits: outcome, garbage): `refl P` (Definition
  3.1), `rot y` (Definition 3.2, extended to every garbage vector as `𝒴†Φ𝒴` acts), `koU P y =
  refl P * rot y` (14), and `zvec` (Notation 3.9). The angles `α = −2 arctan y` are exact.
* **The program** (`koProgram`) uses the boxes of `CODEACCESS` on `m + q` wires, `q = (a + g) +
  (b + c)`: the estimate register first, then the code register, the value bits and the
  ancillas.
  1. one call of `P` on the code register, which prepares `|1⟩ = P|0⟩` ((24));
  2. Hadamards on the estimate register;
  3. for `j = 0, …, m − 1`, `2^j` rounds of controlled-`𝒰` on the wires of item QPE's device `j`
     (`QPE.devWires`, control on estimate wire `m − 1 − j`); a round (`round`) is, in time order,
     `Y`, the controlled phase routine on the value bits, `Y†`, `P†`, controlled-`(2|0⟩⟨0| − 1)`
     on the code register (item AE's `ctrlZeroRefl`), `P`. Only the middle steps are controlled,
     because `P P† = Y†Y = 1`, so each round uses the code four times (Remark 3.3);
  4. the inverse QFT on the estimate register (item QFT's circuit reversed, as in item QPE).

  The estimate register is then measured.
* **The phase routine** (`phaseRoutine`) applies `e^{iα(κ · dec v)}` when the control is `1` and
  the value bits hold `v`: for each `v`, `X` gates on the value bits where `v` is `0`, a phase gate
  with `b` controls (`mcPhase`), and the same `X` gates. All are exact elementary gates of item
  CIRCUIT, so `ROT_y` is exact (KO's App. A precision is not needed).
* **Rescaling** (Remark 3.20): the program is built with a scale `κ` (`1` for Theorem 3.19,
  `1/16` for Theorem 1.3): it runs on the random variable `κ y` with the accuracy parameter `κ ε`.
* **Parameters**: `n = ⌈log₂(12π/(κε))⌉` bits of precision (so `2π/2^n ≤ κε/6`) and `m = n +
  ⌈log₂(1/(2δ) + 1/2)⌉` estimate qubits with `δ = 1/9` (item QPE's `Amplified`).
* **The decision**: the outcome `x` gives the angle `θ' = 2π x/2^m` taken in `(−π, π]`
  (`estAngle`); the answer is "large" when `|θ'| ≥ 1.42 κε` (`decideLarge`), and "small"
  otherwise.
-/

namespace QCertBench.KODIST

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS Matrix

noncomputable section

/-! ## KO's operators on the code register -/

/-- The angle `α(t) = −2 arctan t` (KO (17)). -/
def angle (t : ℝ) : ℝ :=
  -2 * Real.arctan t

/-- The outcome part of a basis label of the code register: its first `a` bits. -/
def outcome {a g : ℕ} (x : Qubits (a + g)) : Qubits a :=
  fun i => x (Fin.castAdd g i)

/-- **`REFL_p = 𝒫(2|0⃗⟩⟨0⃗| − 𝟙)𝒫†`** (KO Definition 3.1, (15)). -/
def refl {a g : ℕ} (P : Op (a + g)) : Op (a + g) :=
  P * ((2 : ℂ) • proj 0 - 1) * Pᴴ

/-- **`ROT_y`** (KO Definition 3.2, (16)): the phase `e^{iα(y_ℓ)}` on every basis state whose
outcome part is `ℓ`. -/
def rot {a g : ℕ} (y : Qubits a → ℝ) : Op (a + g) :=
  Matrix.diagonal fun x => Complex.exp ((angle (y (outcome x)) : ℂ) * Complex.I)

/-- **`𝒰 = REFL_p · ROT_y`** (KO (14)). -/
def koU {a g : ℕ} (P : Op (a + g)) (y : Qubits a → ℝ) : Op (a + g) :=
  refl P * rot y

/-- **`|z⟩ = ∑_ℓ z_ℓ √p(ℓ) |ℓ⟩|garbage_ℓ⟩`** (KO Notation 3.9, (23)). With `z = 1` it is
`|1⟩ = 𝒫|0⃗⟩` ((24)). -/
def zvec {a g : ℕ} (p : Qubits a → ℝ) (garb : Qubits a → State g) (z : Qubits a → ℂ) :
    State (a + g) :=
  ∑ ℓ, (z ℓ * ((Real.sqrt (p ℓ) : ℝ) : ℂ)) • tensor (ket ℓ) (garb ℓ)

/-! ## Wires -/

/-- Two embeddings with disjoint ranges, side by side. -/
def appendEmb {k l n : ℕ} (f : Fin k ↪ Fin n) (h : Fin l ↪ Fin n) (hd : ∀ i j, f i ≠ h j) :
    Fin (k + l) ↪ Fin n :=
  ⟨Fin.append f h, by
    intro x y hxy
    induction x using Fin.addCases with
    | left x =>
      induction y using Fin.addCases with
      | left y =>
        rw [Fin.append_left, Fin.append_left] at hxy
        rw [f.injective hxy]
      | right y =>
        rw [Fin.append_left, Fin.append_right] at hxy
        exact absurd hxy (hd x y)
    | right x =>
      induction y using Fin.addCases with
      | left y =>
        rw [Fin.append_right, Fin.append_left] at hxy
        exact absurd hxy.symm (hd y x)
      | right y =>
        rw [Fin.append_right, Fin.append_right] at hxy
        rw [h.injective hxy]⟩

/-- The work register of a round, after its control wire `0`: `q = (a + g) + (b + c)` wires. -/
def workW (a g b c : ℕ) : Fin ((a + g) + (b + c)) ↪ Fin (1 + ((a + g) + (b + c))) :=
  Fin.natAddEmb 1

/-- The code register (`P`'s wires) inside a round. -/
def codeW (a g b c : ℕ) : Fin (a + g) ↪ Fin (1 + ((a + g) + (b + c))) :=
  (Fin.castAddEmb (b + c)).trans (workW a g b c)

/-- The value bits and ancillas inside a round. -/
def valAncW (a g b c : ℕ) : Fin (b + c) ↪ Fin (1 + ((a + g) + (b + c))) :=
  (Fin.natAddEmb (a + g)).trans (workW a g b c)

/-- The value bits inside a round. -/
def valW (a g b c : ℕ) : Fin b ↪ Fin (1 + ((a + g) + (b + c))) :=
  (Fin.castAddEmb c).trans (valAncW a g b c)

/-- `Y`'s wires inside a round: the outcome bits of the code register, then the value bits and
ancillas. -/
def yW (a g b c : ℕ) : Fin (a + (b + c)) ↪ Fin (1 + ((a + g) + (b + c))) :=
  appendEmb ((Fin.castAddEmb g).trans (codeW a g b c)) (valAncW a g b c) (by
    intro i j h
    simp only [Function.Embedding.trans_apply, codeW, valAncW, workW, Fin.castAddEmb_apply,
      Fin.natAddEmb_apply] at h
    have h' := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at h'
    omega)

/-- The control wire `0` of a round. -/
def ctrlW (q : ℕ) : Fin 1 ↪ Fin (1 + q) :=
  Fin.castAddEmb q

/-- The phase routine's wires inside a round: the control, then the value bits. -/
def phaseW (a g b c : ℕ) : Fin (1 + b) ↪ Fin (1 + ((a + g) + (b + c))) :=
  appendEmb (ctrlW _) (valW a g b c) (by
    intro i j h
    simp only [ctrlW, valW, valAncW, workW, Function.Embedding.trans_apply, Fin.castAddEmb_apply,
      Fin.natAddEmb_apply] at h
    have h' := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at h'
    omega)

/-- The controlled reflection's wires inside a round: the control, then the code register. -/
def reflW (a g b c : ℕ) : Fin (1 + (a + g)) ↪ Fin (1 + ((a + g) + (b + c))) :=
  appendEmb (ctrlW _) (codeW a g b c) (by
    intro i j h
    simp only [ctrlW, codeW, workW, Function.Embedding.trans_apply, Fin.castAddEmb_apply,
      Fin.natAddEmb_apply] at h
    have h' := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at h'
    omega)

/-! ## The phase routine -/

/-- `R_θ` with `k` controls, as a gate symbol of arity `k + 1` (`mcPhase_arity`), as item AA's
`mcz`: it multiplies `|1⋯1⟩` by `e^{iθ}`. -/
def mcPhase (θ : ℝ) : ℕ → Σ k, Gate k
  | 0 => ⟨1, Gate.phase θ⟩
  | k + 1 => ⟨1 + (mcPhase θ k).1, Gate.ctrl (mcPhase θ k).2⟩

theorem mcPhase_arity (θ : ℝ) : ∀ k : ℕ, (mcPhase θ k).1 = k + 1
  | 0 => rfl
  | k + 1 => by
    show 1 + (mcPhase θ k).1 = k + 1 + 1
    rw [mcPhase_arity θ k, Nat.add_comm]

/-- `X` on the value bits (wires `1, …, b` of the routine) where `v` is `0`. -/
def flipZeros {b : ℕ} (v : Qubits b) : Circuit Gate (1 + b) :=
  ((List.finRange b).filter fun i => v i = 0).map fun i => ⟨Gate.X, AA.wire (Fin.natAdd 1 i)⟩

/-- The routine for one value `v`: flip the zeros of `v`, apply `e^{iθ}` when the control and all
value bits are `1`, flip back. -/
def phaseFor {b : ℕ} (θ : ℝ) (v : Qubits b) : Circuit Gate (1 + b) :=
  flipZeros v ++
    [⟨(mcPhase θ b).2, (finCongr ((mcPhase_arity θ b).trans (Nat.add_comm b 1))).toEmbedding⟩] ++
    flipZeros v

/-- **The controlled phase routine** on `1 + b` wires (control first): `e^{iθ(v)}` when the control
is `1` and the value bits hold `v`, one value after another. -/
def phaseRoutine (b : ℕ) (θ : Qubits b → ℝ) : Circuit Gate (1 + b) :=
  ((List.finRange (2 ^ b)).map fun i =>
    phaseFor (θ ((QFT.labelEquiv b).symm i)) ((QFT.labelEquiv b).symm i)).flatten

/-! ## The round and the program -/

/-- Call a box in the form `s` on the wires `w`. -/
def callOn {a g b c w k : ℕ} (i : Box) (s : BoxSym (size a g b c i) (access i) k)
    (e : Fin k ↪ Fin w) : Instr (QSym Box (size a g b c) access) w :=
  ⟨Sum.inr ⟨i, s⟩, e⟩

/-- **One round of controlled-`𝒰`** on `1 + q` wires, the control on wire `0` (Remark 3.3), in time
order: `Y`, the controlled phase routine with the angles `α(κ · dec v)`, `Y†`, `P†`,
controlled-`(2|0⟩⟨0| − 1)` on the code register, `P`. -/
def round (a g b c : ℕ) (dec : Qubits b → ℝ) (κ : ℝ) :
    CodeProgram a g b c (1 + ((a + g) + (b + c))) :=
  [callOn (a := a) (g := g) (b := b) (c := c) Box.Y BoxSym.fwd (yW a g b c)] ++
    Program.ofCircuit
      (Circuit.mapWires (phaseW a g b c) (phaseRoutine b fun v => angle (κ * dec v))) ++
    [callOn (a := a) (g := g) (b := b) (c := c) Box.Y (BoxSym.inv rfl) (yW a g b c),
      callOn (a := a) (g := g) (b := b) (c := c) Box.P (BoxSym.inv rfl) (codeW a g b c)] ++
    Program.ofCircuit (Circuit.mapWires (reflW a g b c) (AE.ctrlZeroRefl (a + g))) ++
    [callOn (a := a) (g := g) (b := b) (c := c) Box.P BoxSym.fwd (codeW a g b c)]

/-- The code register inside the whole program, after the `m` estimate wires. -/
def progCodeW (m a g b c : ℕ) : Fin (a + g) ↪ Fin (m + ((a + g) + (b + c))) :=
  (Fin.castAddEmb (b + c)).trans (Fin.natAddEmb m)

/-- The number of bits of precision, `n = ⌈log₂(12π/(κε))⌉`, so that `2π/2^n ≤ κε/6`. -/
def precBits (κ ε : ℝ) : ℕ :=
  ⌈Real.logb 2 (12 * Real.pi / (κ * ε))⌉₊

/-- The number of estimate qubits, `m = n + ⌈log₂(1/(2δ) + 1/2)⌉` with `δ = 1/9` (item QPE's
`Amplified`). -/
def estBits (κ ε : ℝ) : ℕ :=
  precBits κ ε + ⌈Real.logb 2 (1 / (2 * (1 / 9 : ℝ)) + 1 / 2)⌉₊

/-- **The program** on `m + q` wires (estimate register first): `P` on the code register, then
Hadamards on the estimate register, then for `j = 0, …, m − 1` the `2^j` rounds on the wires of
item QPE's device `j`, then the inverse QFT on the estimate register. -/
def koProgram (a g b c : ℕ) (dec : Qubits b → ℝ) (κ ε : ℝ) :
    CodeProgram a g b c (estBits κ ε + ((a + g) + (b + c))) :=
  let m := estBits κ ε
  let q := (a + g) + (b + c)
  [callOn (a := a) (g := g) (b := b) (c := c) Box.P BoxSym.fwd (progCodeW m a g b c)] ++
    Program.ofCircuit (Circuit.mapWires (Fin.castAddEmb q) (QPE.hadamards m)) ++
    ((List.finRange m).map fun j : Fin m =>
      (List.replicate (2 ^ (j : ℕ))
        (Circuit.mapWires (QPE.devWires m q j) (round a g b c dec κ))).flatten).flatten ++
    Program.ofCircuit
      (Circuit.mapWires (Fin.castAddEmb q) ((QFT.qftCircuit m).inverse fun _ g => g.adjoint))

/-! ## The decision -/

/-- The angle `θ' = 2π x/2^m` of an outcome `x`, taken in `(−π, π]`. -/
def estAngle {m : ℕ} (x : Qubits m) : ℝ :=
  let r : ℝ := toNat x / 2 ^ m
  2 * Real.pi * (if r ≤ 1 / 2 then r else r - 1)

/-- The answer "large" (`|μ| ≥ ε` in KO's case (ii)) when `|θ'| ≥ 1.42 κε`. -/
def decideLarge (κ ε : ℝ) {m : ℕ} (x : Qubits m) : Prop :=
  71 / 50 * (κ * ε) ≤ |estAngle x|

/-- The probability that the program answers "large", with the boxes `P` and `Y`. -/
def probLarge (a g b c : ℕ) (dec : Qubits b → ℝ) (κ ε : ℝ) (P : Op (a + g))
    (Y : Op (a + (b + c))) : ℝ :=
  open Classical in
  ∑ x ∈ Finset.univ.filter (fun x : Qubits (estBits κ ε) => decideLarge κ ε x),
    prob (measProj (Fin.castAddEmb ((a + g) + (b + c))))
      ((koProgram a g b c dec κ ε).run (boxes a g b c P Y) (ket 0)) x

/-- The probability that the program answers "small". -/
def probSmall (a g b c : ℕ) (dec : Qubits b → ℝ) (κ ε : ℝ) (P : Op (a + g))
    (Y : Op (a + (b + c))) : ℝ :=
  open Classical in
  ∑ x ∈ Finset.univ.filter (fun x : Qubits (estBits κ ε) => ¬ decideLarge κ ε x),
    prob (measProj (Fin.castAddEmb ((a + g) + (b + c))))
      ((koProgram a g b c dec κ ε).run (boxes a g b c P Y) (ket 0)) x

end

end QCertBench.KODIST
