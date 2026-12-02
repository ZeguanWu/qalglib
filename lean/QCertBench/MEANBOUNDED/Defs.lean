import QCertBench.CODEACCESS.Model
import QCertBench.AE.Statement

/-!
# MEANBOUNDED: Montanaro's Algorithms 1–3 in the code model (definitions)

Combined item `MEANBOUNDED` (`items/MEANBOUNDED/ITEM.md`): library blocks `meanbounded`, `meanl2` and
`meanvar` (family MEAN). This file only defines, except for one fact about an arity that a definition
needs; `QCertBench.MEANBOUNDED.Statement` states the claims about these definitions. Every definition
below is part of the frozen statement.

## Source

A. Montanaro, *Quantum speedup of Monte Carlo methods*, arXiv:1504.06987**v3** (library `Mont`),
§2 (pp. 7–12): Algorithm 1 with Theorem 3 (§2.1), Algorithm 2 with Lemma 4 (§2.2), Algorithm 3 with
Theorem 5 (§2.3), and their proofs. Every formula was checked against rendered pages on 2026-11-11.

## Model (each point is a reading choice in `ITEM.md`)

* **The code** is item KODIST's shared model `CODEACCESS`: the synthesizer `P` on `a + g` qubits
  (outcome `ℓ`, then garbage) and the value oracle `Y` on `a + (b + c)` qubits, with the value
  `dec (code ℓ)` for a public decoding `dec`. Montanaro's `𝒜|0ⁿ⟩ = ∑_x α_x|ψ_x⟩|x⟩` is a synthesizer
  with `p = |α|²` and the phase of `α_x` moved into the garbage (`Statement.Correspondence`); his
  "output `φ(x)`" is the value, computed coherently by `Y` and uncomputed by `Y†`.
* **The registers of `𝒜′`** (`width`): the code register (`a` outcome bits, `g` garbage), the `b`
  value bits, the `c` ancillas of `Y`, and the rotation qubit, in this order.
* **`W`** (Algorithm 1, step 2) is `Y`, then the multiplexed rotation `muxRy`, then `Y†`, in time
  order. `muxRy f` applies `R_y(2 arcsin √(f y))` to the rotation qubit when the value bits are `y`:
  for each `y` an `R_y` with `b` controls between two layers of `X` on the value bits that are `0` in
  `y`. The angles are exact gate parameters (issue MEAN-1); no gate count is claimed.
* **`𝒜′ = (I ⊗ W)(𝒜 ⊗ I)`** is `prepProg`: `P` on the code register, then `W`. `unprepProg` is its
  inverse: `Y`, the inverse rotation, `Y†`, `P†`.
* **Amplitude estimation with `t` iterations** is item AE's program `estAmpProgram m (width …)` with
  `M = 2^m`, `m = aeBits t = ⌈log₂ t⌉` (AE has a circuit only for powers of two, issue AE-2), with
  its box `𝒜` replaced by `prepProg`, `𝒜⁻¹` by `unprepProg` and controlled-`S_χ` by a controlled-`Z`
  onto the rotation qubit (`χ` reads the rotation qubit, Montanaro's `P = I ⊗ |1⟩⟨1|`), through
  `substProg` (`runProg`). Its first `m` qubits are measured (`runProb`) and the output is
  `sin²(π y/M)` (`runEst`).
* **Uses of `U`.** `U = 2|ψ⟩⟨ψ| − I` is the reflection `−𝒜′S₀𝒜′†` inside BHMT's
  `Q = −𝒜′S₀𝒜′†S_χ`; each costs one `P`, one `P†`, two `Y` and two `Y†`, and nothing else calls `P†`.
  So the uses of `U` of a program are its `P†` calls (`usesOf`), and its copies of `𝒜|0ⁿ⟩` are its
  `P` calls minus its `P†` calls (`copiesOf`): one per run of amplitude estimation.
* **Repetitions and medians.** Algorithm 1 makes `runs C₀ δ = ⌈C₀ log(1/δ)⌉` independent runs, with
  `C₀` a constant chosen first. Algorithms 2 and 3 take the lower median `medOf`; the claims about
  Algorithms 1 and 2 hold for every median (MEDIAN's `IsMedian`).
* **Algorithm 2** (`l2k`, `l2t`, `l2Dec`, `l2Runs`, `l2Out`): `k = ⌈log₂(1/ε)⌉`,
  `t₀ = ⌈D √(log₂(1/ε))/ε⌉`; piece `0` is `𝒜_{0,1}` and piece `j ≥ 1` is `𝒜_{2^{j−1},2^j}/2^j`, each the
  same `P` and `Y` with the public decoding `l2Dec dec j`; piece `0` uses `δ = 1/10` and the others
  `δ = 1/(10k)`; the output is `∑_j 2^j μ̃_j`.
* **Algorithm 3**: step 2's classical sample is a code use (`sampleProg`: `P`, then `Y`, then the
  value bits are measured, `sampleProb`), and `m̃ = dec(y₀)/σ`. Step 4 runs Algorithm 2 on
  `−𝓑_{<0}/4` and `𝓑_{≥0}/4` (`varDec`), each `R′` times, and takes the median (the remark after
  Lemma 4, issue MEAN-2); the output is `σ(m̃ − 4μ̃⁻ + 4μ̃⁺)` (`varEst`).
-/

namespace QCertBench.MEANBOUNDED

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS Matrix

noncomputable section

/-! ## Registers and wires -/

/-- The wires of `𝒜′`: the code register (`a` outcome bits, then `g` garbage), then the `b` value
bits and the `c` ancillas of `Y`, then the rotation qubit. -/
abbrev width (a g b c : ℕ) : ℕ :=
  (a + g) + ((b + c) + 1)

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

/-- `P`'s wires: the code register. -/
def codeW (a g b c : ℕ) : Fin (a + g) ↪ Fin (width a g b c) :=
  Fin.castAddEmb ((b + c) + 1)

/-- The outcome bits. -/
def outW (a g b c : ℕ) : Fin a ↪ Fin (width a g b c) :=
  (Fin.castAddEmb g).trans (codeW a g b c)

/-- The value bits and the ancillas of `Y`. -/
def valAncW (a g b c : ℕ) : Fin (b + c) ↪ Fin (width a g b c) :=
  (Fin.castAddEmb 1).trans (Fin.natAddEmb (a + g))

/-- The value bits. -/
def valW (a g b c : ℕ) : Fin b ↪ Fin (width a g b c) :=
  (Fin.castAddEmb c).trans (valAncW a g b c)

/-- The rotation qubit, the last wire. -/
def rotWire (a g b c : ℕ) : Fin (width a g b c) :=
  Fin.natAdd (a + g) (Fin.natAdd (b + c) 0)

/-- `Y`'s wires: the outcome bits, then the value bits and ancillas. -/
def yW (a g b c : ℕ) : Fin (a + (b + c)) ↪ Fin (width a g b c) :=
  appendEmb (outW a g b c) (valAncW a g b c) fun i j h => by
    have h' := congrArg Fin.val h
    simp only [outW, codeW, valAncW, Function.Embedding.trans_apply, Fin.castAddEmb_apply,
      Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at h'
    omega

/-- The wires of the multiplexed rotation: the value bits, then the rotation qubit. -/
def rotW (a g b c : ℕ) : Fin (b + 1) ↪ Fin (width a g b c) :=
  appendEmb (valW a g b c) (AA.wire (rotWire a g b c)) fun i j h => by
    have h' := congrArg Fin.val h
    simp only [valW, valAncW, rotWire, AA.wire, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk, Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd,
      Fin.val_natAdd] at h'
    omega

/-- The wires of the controlled-`Z` in a controlled round: the control (wire `0`), then the
rotation qubit of the target register. -/
def czW (a g b c : ℕ) : Fin 2 ↪ Fin (1 + width a g b c) :=
  QFT.wire2 (Fin.castAdd (width a g b c) 0) (Fin.natAdd 1 (rotWire a g b c)) fun h => by
    have h' := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
    omega

/-- Montanaro's `χ` for amplitude estimation: the bit of the rotation qubit (`P = I ⊗ |1⟩⟨1|`). -/
def rotBit (a g b c : ℕ) (x : Qubits (width a g b c)) : Fin 2 :=
  x (rotWire a g b c)

/-! ## The rotation `W` -/

/-- `R_y(θ)` with `k` controls, as a gate symbol of arity `k + 1` (`mcRy_arity`): the controls are
the first `k` wires and the rotated qubit the last. -/
def mcRy (θ : ℝ) : ℕ → Σ k, Gate k
  | 0 => ⟨1, Gate.Ry θ⟩
  | k + 1 => ⟨1 + (mcRy θ k).1, Gate.ctrl (mcRy θ k).2⟩

theorem mcRy_arity (θ : ℝ) : ∀ k : ℕ, (mcRy θ k).1 = k + 1
  | 0 => rfl
  | k + 1 => by
    show 1 + (mcRy θ k).1 = k + 1 + 1
    rw [mcRy_arity θ k, Nat.add_comm]

/-- An `X` on each value wire `i` with `y i = 0`. -/
def flips {b : ℕ} (y : Qubits b) : Circuit Gate (b + 1) :=
  ((List.finRange b).filter fun i => y i = 0).map fun i => ⟨Gate.X, AA.wire (Fin.castSucc i)⟩

/-- `R_y(θ)` on the last qubit when the value bits are `y`: `flips y`, `R_y(θ)` with `b` controls,
`flips y`. -/
def selRy {b : ℕ} (θ : ℝ) (y : Qubits b) : Circuit Gate (b + 1) :=
  flips y ++ [⟨(mcRy θ b).2, (finCongr (mcRy_arity θ b)).toEmbedding⟩] ++ flips y

/-- The angle of `W` for the value `φ`: `R_y(2 arcsin √φ)|0⟩ = √(1 − φ)|0⟩ + √φ|1⟩` for
`0 ≤ φ ≤ 1` (CIRCUIT's `R_y`, Nielsen–Chuang (4.5)). -/
def wAngle (φ : ℝ) : ℝ :=
  2 * Real.arcsin (Real.sqrt φ)

/-- **The multiplexed rotation of `W`** on the value bits and the rotation qubit: `selRy` for every
value `y`, with the angle `wAngle (f y)`. -/
def muxRy {b : ℕ} (f : Qubits b → ℝ) : Circuit Gate (b + 1) :=
  (Finset.univ : Finset (Qubits b)).toList.flatMap fun y => selRy (wAngle (f y)) y

/-- Montanaro's rotated qubit `√(1 − φ)|0⟩ + √φ|1⟩`. -/
def wState (φ : ℝ) : State 1 :=
  ((Real.sqrt (1 - φ) : ℝ) : ℂ) • ket ![0] + ((Real.sqrt φ : ℝ) : ℂ) • ket ![1]

/-! ## Calls of the code -/

/-- The symbols of programs that use the code. -/
abbrev Sym (a g b c : ℕ) : ℕ → Type :=
  QSym Box (size a g b c) access

/-- Call `P` on the wires `e`. -/
def callP {a g b c w : ℕ} (e : Fin (a + g) ↪ Fin w) : Instr (Sym a g b c) w :=
  ⟨Sum.inr ⟨.P, .fwd⟩, e⟩

/-- Call `P†` on the wires `e`. -/
def callPinv {a g b c w : ℕ} (e : Fin (a + g) ↪ Fin w) : Instr (Sym a g b c) w :=
  ⟨Sum.inr ⟨.P, .inv rfl⟩, e⟩

/-- Call `Y` on the wires `e`. -/
def callY {a g b c w : ℕ} (e : Fin (a + (b + c)) ↪ Fin w) : Instr (Sym a g b c) w :=
  ⟨Sum.inr ⟨.Y, .fwd⟩, e⟩

/-- Call `Y†` on the wires `e`. -/
def callYinv {a g b c w : ℕ} (e : Fin (a + (b + c)) ↪ Fin w) : Instr (Sym a g b c) w :=
  ⟨Sum.inr ⟨.Y, .inv rfl⟩, e⟩

/-! ## `𝒜′`, its inverse, and amplitude estimation -/

/-- **`𝒜′ = (I ⊗ W)(𝒜 ⊗ I)`** (Algorithm 1, step 3(a)), in time order: `P` on the code register; `Y`;
the multiplexed rotation for the values `f`; `Y†`. -/
def prepProg (a g b c : ℕ) (f : Qubits b → ℝ) : CodeProgram a g b c (width a g b c) :=
  [callP (codeW a g b c), callY (yW a g b c)] ++
    Program.ofCircuit (Circuit.mapWires (rotW a g b c) (muxRy f)) ++ [callYinv (yW a g b c)]

/-- **`𝒜′⁻¹`**, in time order: `Y`; the inverse rotation; `Y†`; `P†`. -/
def unprepProg (a g b c : ℕ) (f : Qubits b → ℝ) : CodeProgram a g b c (width a g b c) :=
  [callY (yW a g b c)] ++
    Program.ofCircuit (Circuit.mapWires (rotW a g b c) ((muxRy f).inverse fun _ s => s.adjoint)) ++
    [callYinv (yW a g b c), callPinv (codeW a g b c)]

/-- Every instruction of `C` replaced by the circuit `σ` gives for its symbol, on the instruction's
wires. -/
def substProg {G G' : ℕ → Type} (σ : ∀ k, G k → Circuit G' k) {n : ℕ} (C : Circuit G n) :
    Circuit G' n :=
  C.flatMap fun i => Circuit.mapWires i.wires (σ i.arity i.gate)

/-- The symbols of item AE's program as code programs: an elementary gate is itself, `𝒜` is
`prepProg`, `𝒜⁻¹` is `unprepProg`, `S_χ` is `Z` on the rotation qubit and controlled-`S_χ` is a
controlled-`Z` from the control onto the rotation qubit (`Z = R_π`). AE's access grants no other
symbol. -/
def symProg (a g b c : ℕ) (f : Qubits b → ℝ) :
    ∀ k, QSym AA.Box (AA.size (width a g b c)) AE.aeAccess k → CodeProgram a g b c k
  | _, .inl s => [⟨Sum.inl s, Function.Embedding.refl _⟩]
  | _, .inr ⟨.A, .fwd⟩ => prepProg a g b c f
  | _, .inr ⟨.A, .inv _⟩ => unprepProg a g b c f
  | _, .inr ⟨.chi, .fwd⟩ => [⟨Sum.inl (Gate.phase Real.pi), AA.wire (rotWire a g b c)⟩]
  | _, .inr ⟨.chi, .ctrl _⟩ => [⟨Sum.inl (Gate.ctrl (Gate.phase Real.pi)), czW a g b c⟩]
  | _, .inr _ => []

/-- The number of estimate qubits for `t` iterations: `m = ⌈log₂ t⌉`, so `M = 2^m ≥ t`. -/
def aeBits (t : ℕ) : ℕ :=
  Nat.clog 2 t

/-- **One run of amplitude estimation** (Algorithm 1, step 3(a)) as a program on `m + width`
wires: item AE's `Est_Amp(𝒜′, χ, 2^m)` with its symbols replaced by `symProg`. -/
def runProg (a g b c : ℕ) (f : Qubits b → ℝ) (m : ℕ) : CodeProgram a g b c (m + width a g b c) :=
  substProg (symProg a g b c f) (AE.estAmpProgram m (width a g b c))

/-- The probability that a run measures `y` on its first `m` qubits (CIRCUIT's Born rule). -/
def runProb (a g b c : ℕ) (f : Qubits b → ℝ) (m : ℕ) (P : Op (a + g)) (Y : Op (a + (b + c)))
    (y : Qubits m) : ℝ :=
  prob (measProj (Fin.castAddEmb (width a g b c)))
    ((runProg a g b c f m).run (boxes a g b c P Y) (ket 0)) y

/-- The output of a run that measured `y`: `sin²(π y/M)` with `M = 2^m` (BHMT step 6). -/
def runEst (m : ℕ) (y : Qubits m) : ℝ :=
  AE.estimate (2 ^ m) (toNat y)

/-- The number of runs of Algorithm 1 for the failure probability `δ`: `⌈C₀ log(1/δ)⌉`. -/
def runs (C₀ δ : ℝ) : ℕ :=
  ⌈C₀ * Real.log (1 / δ)⌉₊

/-- The uses of `U` of a program: its calls of `P†`. -/
def usesOf {a g b c w : ℕ} (Pr : CodeProgram a g b c w) : ℕ :=
  Pr.calls Box.P Call.inv

/-- The copies of `𝒜|0ⁿ⟩` a program prepares: its calls of `P` minus its calls of `P†`. -/
def copiesOf {a g b c w : ℕ} (Pr : CodeProgram a g b c w) : ℕ :=
  Pr.calls Box.P Call.fwd - Pr.calls Box.P Call.inv

/-! ## Medians -/

/-- The lower median of `x 0, …, x (R − 1)`: the least of the values `v` with at least half of the
`x i` at most `v` (`0` when `R = 0`). -/
def medOf {R : ℕ} (x : Fin R → ℝ) : ℝ :=
  if h : ((Finset.univ.image x).filter
      fun v => R ≤ 2 * (Finset.univ.filter fun i => x i ≤ v).card).Nonempty then
    ((Finset.univ.image x).filter
      fun v => R ≤ 2 * (Finset.univ.filter fun i => x i ≤ v).card).min' h
  else 0

/-! ## Algorithm 2 -/

/-- Montanaro's `𝒜_{x,y}` on the value `v`: `v` if `x ≤ v < y`, otherwise `0`. -/
def piece (x y v : ℝ) : ℝ :=
  if x ≤ v ∧ v < y then v else 0

/-- `k = ⌈log₂(1/ε)⌉` (Algorithm 2, step 1). -/
def l2k (ε : ℝ) : ℕ :=
  ⌈Real.logb 2 (1 / ε)⌉₊

/-- `t₀ = ⌈D √(log₂(1/ε))/ε⌉` (Algorithm 2, step 1). -/
def l2t (D ε : ℝ) : ℕ :=
  ⌈D * Real.sqrt (Real.logb 2 (1 / ε)) / ε⌉₊

/-- The decoding of piece `j`: `𝒜_{0,1}` for `j = 0` (step 2), `𝒜_{2^{j−1},2^j}/2^j` for `j ≥ 1`
(step 3(a)). -/
def l2Dec {b : ℕ} (f : Qubits b → ℝ) (j : ℕ) : Qubits b → ℝ :=
  fun y => if j = 0 then piece 0 1 (f y) else piece (2 ^ (j - 1)) (2 ^ j) (f y) / 2 ^ j

/-- The runs of Algorithm 1 for piece `j`: `δ = 1/10` for `j = 0`, `δ = 1/(10k)` for `j ≥ 1`. -/
def l2Runs (C₀ ε : ℝ) (j : ℕ) : ℕ :=
  if j = 0 then runs C₀ (1 / 10) else runs C₀ (1 / (10 * l2k ε))

/-- The output `μ̃ = μ̃₀ + ∑_{ℓ=1}^k 2^ℓ μ̃_ℓ` (step 4). -/
def l2Out {k : ℕ} (μ : Fin (k + 1) → ℝ) : ℝ :=
  ∑ j : Fin (k + 1), (2 : ℝ) ^ (j : ℕ) * μ j

/-- Algorithm 2's output from the outcomes `x j i` of its runs, each piece's estimate the lower
median of its runs' outputs. -/
def l2Est {k m : ℕ} {R : Fin (k + 1) → ℕ} (x : (j : Fin (k + 1)) → Fin (R j) → Qubits m) : ℝ :=
  l2Out fun j => medOf fun i => runEst m (x j i)

/-! ## Algorithm 3 -/

/-- The variance `Var(v) = 𝔼[(v − 𝔼[v])²]` (Montanaro §2.3). -/
def var {a : ℕ} (p y : Qubits a → ℝ) : ℝ :=
  ∑ ℓ, p ℓ * (y ℓ - mean p y) ^ 2

/-- **Step 2's sample**: `P` on the code register, then `Y`; the value bits are then measured. -/
def sampleProg (a g b c : ℕ) : CodeProgram a g b c (width a g b c) :=
  [callP (codeW a g b c), callY (yW a g b c)]

/-- The probability that the sample measures the value bits `v`. -/
def sampleProb (a g b c : ℕ) (P : Op (a + g)) (Y : Op (a + (b + c))) (v : Qubits b) : ℝ :=
  prob (measProj (valW a g b c)) ((sampleProg a g b c).run (boxes a g b c P Y) (ket 0)) v

/-- The decodings of step 4 after the sample `y₀`: with `w = dec y/σ − dec y₀/σ` (`𝓑 = 𝒜′ − m̃`),
`−𝓑_{<0}/4` (`s = false`) and `𝓑_{≥0}/4` (`s = true`). -/
def varDec {b : ℕ} (dec : Qubits b → ℝ) (σ : ℝ) (y₀ : Qubits b) (s : Bool) : Qubits b → ℝ :=
  fun y =>
    if s then (if 0 ≤ dec y / σ - dec y₀ / σ then dec y / σ - dec y₀ / σ else 0) / 4
    else (if dec y / σ - dec y₀ / σ < 0 then -(dec y / σ - dec y₀ / σ) else 0) / 4

/-- Algorithm 3's output `σ(m̃ − 4μ̃⁻ + 4μ̃⁺)` (steps 5–6) from the sample `y₀` and the outcomes
`x (s, r)` of the runs of the `r`-th execution of Algorithm 2 on part `s`; `μ̃^±` are the lower
medians of the `R′` executions' outputs. -/
def varEst {b k m R' : ℕ} {R : Fin (k + 1) → ℕ} (dec : Qubits b → ℝ) (σ : ℝ) (y₀ : Qubits b)
    (x : Bool × Fin R' → (j : Fin (k + 1)) → Fin (R j) → Qubits m) : ℝ :=
  σ * (dec y₀ / σ - 4 * medOf (fun r => l2Est (x (false, r))) +
    4 * medOf (fun r => l2Est (x (true, r))))

end

end QCertBench.MEANBOUNDED
