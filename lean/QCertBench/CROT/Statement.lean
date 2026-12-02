import QCertBench.FIXEDPOINT.Statement
import QCertBench.KICKBACK.Statement

/-!
# CROT: the controlled rotation and eigenvalue inversion (statement)

Item `CROT` (`items/CROT/ITEM.md`), library block `crot`: "For a `d`-bit register holding `θ̃`,
the map `|θ̃⟩|0⟩ ↦ |θ̃⟩(cos θ̃|0⟩ + sin θ̃|1⟩)` is a product of `d` singly-controlled `R_y` gates.
With arithmetic that computes `θ = arcsin(C/λ)` and then uncomputes it, this gives eigenvalue
inversion: `|λ⟩|0⟩ ↦ |λ⟩(√(1 - C²/λ²)|0⟩ + (C/λ)|1⟩)`." This file defines the circuits and states
the item's claims; it proves nothing. `QCertBench.CROT.Main` states `statement : Statement`.

## Sources

Formulas were checked against rendered PDF pages on 2026-10-28.
* L. Lin, *Lecture Notes on Quantum Algorithms for Scientific Computation*, arXiv:2201.08309v1
  (library source `LL`; printed page = PDF page), §4.3.2 (pp. 61–62):
  * Prop. 4.7: "Let `0 ≤ θ < 1` has exact `d`-bit fixed point representation
    `θ = .θ_{d-1} ⋯ θ_0` be its `d`-bit fixed point representation. Then there is a
    `(d + 1)`-qubit unitary `U_θ` such that (4.46) `U_θ : |0⟩|θ⟩ ↦ (cos(πθ)|0⟩ + sin(πθ)|1⟩)|θ⟩`."
    Proof: (4.47) `exp(-iτσ_y) = [[cos τ, -sin τ], [sin τ, cos τ]] =: R_y(2τ)`; (4.48)
    `j/2^d = (.j_{d-1} ⋯ j_0)`; (4.49) `U_θ = ∑_{j ∈ [2^d]} exp(-iπ(.j_{d-1} ⋯ j_0)σ_y) ⊗ |j⟩⟨j|`.
    Then the circuit: `R_y(π)`, `R_y(π/2)`, …, `R_y(π/2^{d-1})` on the signal qubit, controlled
    by `θ_{d-1}`, `θ_{d-2}`, …, `θ_0`: "a sequence of single-qubit rotations on the signal qubit,
    each controlled by a single qubit".
  * (4.50) `θ_j = (1/π) arcsin(C/λ_j)` for "`C > 0` a lower bound to `λ₀`, so that
    `0 < C/λ_j < 1`"; (4.51) `sin πθ̃_j ≡ C/λ̃_j ≈ C/λ_j` for the `d'`-bit representation `θ̃_j`;
    (4.52) `U_angle|0^{d'-d}⟩|λ_j⟩ = |θ̃_j⟩`; Figure 4.2 (`U_angle`, `U_θ` on the signal and the
    angle register, `U_angle†`); (4.53) `U_CR|0⟩|λ_j⟩ = (cos(πθ̃_j)|0⟩ + sin(πθ̃_j)|1⟩)|λ_j⟩ =
    (√(1 - C²/λ̃_j²)|0⟩ + (C/λ̃_j)|1⟩)|λ_j⟩`.
* D. Dervovic et al., *Quantum linear systems algorithms: a primer*, arXiv:1802.08227v1 (library
  source `DHM`): Lemma 4 (§2.9, p. 25), "Let `θ ∈ ℝ` and let `θ̃` be its `d`-bit finite precision
  representation. Then there is a unitary, `U_θ`, that acts as (62)
  `U_θ : |θ̃⟩|0⟩ ↦ |θ̃⟩(cos θ̃|0⟩ + sin θ̃|1⟩)`", with (63)
  `U_θ = ∑_{θ̃ ∈ {0,1}^d} |θ̃⟩⟨θ̃| ⊗ exp(-iθ̃σ_y)` and the remark that `U_θ` "can be implemented in
  `O(d)` gates … using one rotation controlled on each qubit of the representation, with the angle
  of rotation for successive bits cut in half"; §3.2.1 (p. 29), (70)
  `√(1 - C²/λ̃_j²)|λ̃_j⟩|u_j⟩|0⟩ + (C/λ̃_j)|λ̃_j⟩|u_j⟩|1⟩`, (71) `exp(-iθσ_y)` "where we have that
  `θ = arccos(C/λ̃)`" (printed so; issue CROT-1: `arcsin` gives (70)).
* A. W. Harrow, A. Hassidim, S. Lloyd, arXiv:0811.3171v3 (library source `HHL`): App. A1 step 4
  (p. 6), the flag `|h(λ̃_k)⟩ = √(1 - f(λ̃_k)² - g(λ̃_k)²)|nothing⟩ + f(λ̃_k)|well⟩ + g(λ̃_k)|ill⟩`
  with the filter functions (A3a)–(A3b): a rotation by amplitudes that are functions of the
  eigenvalue register.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers** are CIRCUIT's, read by FIXEDPOINT: a `d`-bit label `x` holds the fraction
  `fracVal x = toNat x / 2^d ∈ [0, 1)`, wire `0` most significant (Lin Lin's `θ_{d-1}`).
  The register comes first and the signal qubit last (the block's and Dervovic's `|θ̃⟩|0⟩`; Lin
  Lin writes `|0⟩|θ⟩`).
* **`R_y`** is CIRCUIT's `ryMat`, Nielsen–Chuang (4.5): `R_y(φ) = [[cos(φ/2), -sin(φ/2)],
  [sin(φ/2), cos(φ/2)]]`, so Lin Lin's `exp(-iτσ_y) = R_y(2τ)` (4.47) and Dervovic's
  `exp(-iθσ_y)` is `R_y(2θ)` (`RyConvention`). `R_y(2a)|0⟩ = cos a|0⟩ + sin a|1⟩`.
* **Angles.** The register's value is turned into the angle `κ · fracVal x` for a fixed scale `κ`:
  `κ = π` is Lin Lin's (4.46) (`θ = fracVal x`, rotation `cos(πθ)|0⟩ + sin(πθ)|1⟩`); the block's
  `θ̃` (in radians) is `π · fracVal x`, and its `θ = arcsin(C/λ)` is `π` times Lin Lin's (4.50).
  A Dervovic register with `m` fractional bits (FIXEDPOINT's `fixVal m`) is `κ = 2^{d-m}`.
  `MultiplexedRotation` is Dervovic's Lemma 4 for any map from labels to angles.
* **Gates.** The rotation circuit `rotCircuit κ d` has `d` instructions, each CIRCUIT's
  `ctrl (Ry φ)` on (register wire `i`, signal): a singly-controlled `R_y`, counted as one gate
  (the block's unit; CIRCUIT note N1). Wire `i` gets `R_y(κ/2^i)`.
* **Eigenvalue inversion** (`crCircuit`, Lin Lin Figure 4.2) acts on the registers `λ` (`d`
  wires), angle (`d'`), work (`w`) and signal (`1`), in this order. It is a circuit `R` for
  `U_angle` on `λ`, angle and work (out of place, `|λ⟩|y⟩|0⟩ ↦ |λ⟩|y ⊕ θ̃⟩|0⟩`: FIXEDPOINT's
  `angle_map` form, issue FXP-3), then `rotCircuit π d'` on the angle register and the signal,
  then CIRCUIT's inverse of `R`. Angle and work registers start and end in `|0⟩`, jointly with
  the rest (block `uncompute`).
* **The angle** is FIXEDPOINT's: `θ̃ = trunc d' (arcsin(a)/π)`, the `d'`-bit representation of
  Lin Lin's (4.50) with the amplitude `a` (`a = C/λ` for the inversion). The amplitude the
  rotation produces is `sin(πθ̃)`, Lin Lin's `C/λ̃` of (4.51) (`ampSin`); its error is bounded,
  where Lin Lin assumes it negligible.
* **`λ`** is any decoding `lam : Qubits d → ℝ` of the eigenvalue register (FIXEDPOINT's
  `fracVal` is Lin Lin's); the inversion is claimed where `0 < C ≤ lam x` (FIXEDPOINT R9). How a
  signed eigenvalue is decoded (issue HI1) is left to item `hhl`.
* **Cost.** `rotCircuit κ d` has exactly `d` gates. The arithmetic `U_angle` has no proved
  `poly(d')` cost (FIXEDPOINT issue FXP-2); `ComputedRotation` gives the count in terms of any
  classical (Boolean) circuit for the angle: at most `K(g + d')` gates of `X`, CNOT and Toffoli
  twice, plus `d'` controlled `R_y` gates. Big-O is an explicit constant `K`, chosen first.
-/

namespace QCertBench.CROT

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.FIXEDPOINT Matrix

noncomputable section

/-! ## The controlled rotation (Lin Lin Prop. 4.7; Dervovic Lemma 4) -/

/-- The one-qubit state `cos a |0⟩ + sin a |1⟩` (Lin Lin (4.46), Dervovic (62)). -/
def rotState (a : ℝ) : State 1 :=
  (Real.cos a : ℂ) • ket ![0] + (Real.sin a : ℂ) • ket ![1]

/-- The one-qubit state `√(1 - s²)|0⟩ + s|1⟩` (Lin Lin (4.53), Dervovic (70), the block). -/
def invState (s : ℝ) : State 1 :=
  (Real.sqrt (1 - s ^ 2) : ℂ) • ket ![0] + (s : ℂ) • ket ![1]

/-- Wire `i` of a `d`-bit register (the control) and the signal qubit (the target), in the register
of `d` wires followed by the signal. -/
def rotWires (d : ℕ) (i : Fin d) : Fin 2 ↪ Fin (d + 1) :=
  QFT.wire2 (Fin.castAdd 1 i) (Fin.natAdd d 0) fun h => i.isLt.ne (by simpa using congrArg Fin.val h)

/-- **The controlled-rotation circuit** (Lin Lin's circuit after Prop. 4.7; Dervovic's remark
after Lemma 4), with scale `κ`: for each wire `i` of the `d`-bit register (wire `0` most
significant), the rotation `R_y(κ/2^i)` of the signal qubit controlled by wire `i`, in the order
of the wires. For `κ = π` the gates are Lin Lin's `R_y(π), R_y(π/2), …, R_y(π/2^{d-1})`,
controlled by `θ_{d-1}, θ_{d-2}, …, θ_0`. -/
def rotCircuit (κ : ℝ) (d : ℕ) : Circuit Gate (d + 1) :=
  (List.finRange d).map fun i : Fin d => ⟨Gate.ctrl (Gate.Ry (κ / 2 ^ (i : ℕ))), rotWires d i⟩

/-- Whether a gate symbol is a singly-controlled `R_y` gate, `ctrl (Ry φ)`. -/
def isCtrlRy : (Σ k, Gate k) → Bool
  | ⟨_, Gate.ctrl (Gate.Ry _)⟩ => true
  | _ => false

/-! ## Eigenvalue inversion (Lin Lin Figure 4.2, (4.50)–(4.53)) -/

/-- The angle register (`d'` wires) and the signal wire, inside the register `λ` (`d` wires),
angle (`d'`), work (`w`), signal (`1`). -/
def angleSignalWires (d d' w : ℕ) : Fin (d' + 1) ↪ Fin (d + d' + w + 1) :=
  ⟨fun j => if h : (j : ℕ) < d' then ⟨d + j, by omega⟩ else ⟨d + d' + w, by omega⟩, by
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    apply Fin.ext
    by_cases h1 : (a : ℕ) < d' <;> by_cases h2 : (b : ℕ) < d' <;>
      simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at hab <;> omega⟩

/-- **The controlled rotation of the HHL algorithm** (Lin Lin Figure 4.2), on the registers `λ`
(`d` wires), angle (`d'`), work (`w`) and signal (`1`), in time order: the circuit `R` (for
`U_angle`) on `λ`, angle and work; Lin Lin's rotation circuit `rotCircuit π d'` on the angle
register and the signal; and the inverse of `R` (`U_angle†`). -/
def crCircuit (d d' w : ℕ) (R : Circuit Gate (d + d' + w)) : Circuit Gate (d + d' + w + 1) :=
  R.mapWires (Fin.castAddEmb 1) ++ (rotCircuit Real.pi d').mapWires (angleSignalWires d d' w) ++
    (Circuit.inverse (fun _ g => g.adjoint) R).mapWires (Fin.castAddEmb 1)

/-- The angle register for an amplitude `a`: the `d'`-bit representation (FIXEDPOINT's `trunc`)
of `arcsin(a)/π`, Lin Lin's (4.50) with `C/λ_j` replaced by `a`. For `a = C/λ` it is
`trunc d' (hhlAngle C λ)`. -/
def ampAngle (d' : ℕ) (a : ℝ) : Qubits d' :=
  trunc d' (Real.arcsin a / Real.pi)

/-- The amplitude that the rotation by the angle register produces, `sin(πθ̃)` with
`θ̃ = fracVal (ampAngle d' a)`: Lin Lin's `C/λ̃` in (4.51) and (4.53) when `a = C/λ`. -/
def ampSin (d' : ℕ) (a : ℝ) : ℝ :=
  Real.sin (Real.pi * fracVal (ampAngle d' a))

/-! ## Claims -/

/-- **The `R_y` convention** (Lin Lin (4.47); Dervovic (63), (71)). CIRCUIT's `R_y`
(Nielsen–Chuang (4.5)) at the angle `2τ` is the matrix `[[cos τ, -sin τ], [sin τ, cos τ]]` that
Lin Lin calls `exp(-iτσ_y) =: R_y(2τ)` and Dervovic `exp(-iτσ_y)`; it maps `|0⟩` to
`cos τ|0⟩ + sin τ|1⟩`. -/
def RyConvention : Prop :=
  (∀ τ : ℝ, ryMat (2 * τ) =
    !![(Real.cos τ : ℂ), -(Real.sin τ : ℂ); (Real.sin τ : ℂ), (Real.cos τ : ℂ)]) ∧
  ∀ τ : ℝ, act (op1 (ryMat (2 * τ))) (ket ![0]) = rotState τ

/-- **Dervovic Lemma 4** ((62)–(63); Lin Lin (4.49)), for any reading of the register: for every
map `e` from `d`-bit labels to angles, the operator `∑_x |x⟩⟨x| ⊗ exp(-i e(x) σ_y)`, which is
KICKBACK's `condOp` of `x ↦ R_y(2e(x))`, is a `(d + 1)`-qubit unitary and maps `|x⟩|0⟩` to
`|x⟩(cos e(x)|0⟩ + sin e(x)|1⟩)`. -/
def MultiplexedRotation : Prop :=
  ∀ (d : ℕ) (e : Qubits d → ℝ),
    KICKBACK.condOp (fun x => op1 (ryMat (2 * e x))) ∈ unitaryGroup (Qubits (d + 1)) ℂ ∧
    ∀ x : Qubits d,
      act (KICKBACK.condOp (fun x => op1 (ryMat (2 * e x)))) (tensor (ket x) (ket ![0])) =
        tensor (ket x) (rotState (e x))

/-- **The controlled rotation is a product of `d` singly-controlled `R_y` gates** (the block's
first sentence; Lin Lin Prop. 4.7 with its circuit; Dervovic Lemma 4 with the remark after it).
For every scale `κ` and every `d`, the circuit `rotCircuit κ d` has `d` gates, each a
singly-controlled `R_y` on the signal qubit with a register wire as control; its operator is the
unitary `∑_x |x⟩⟨x| ⊗ R_y(2κ · fracVal x)` (Lin Lin (4.49) for `κ = π`, Dervovic (63) with
`θ̃ = κ · fracVal x`); so it maps `|x⟩|0⟩` to `|x⟩(cos(κ fracVal x)|0⟩ + sin(κ fracVal x)|1⟩)`
(Lin Lin (4.46) for `κ = π`, Dervovic (62)). -/
def ControlledRotation : Prop :=
  ∀ (κ : ℝ) (d : ℕ),
    Circuit.size (rotCircuit κ d) = d ∧
    (∀ i ∈ rotCircuit κ d, ∃ (φ : ℝ) (j : Fin d), i = ⟨Gate.ctrl (Gate.Ry φ), rotWires d j⟩) ∧
    Circuit.eval (fun _ g => g.mat) (rotCircuit κ d) =
      KICKBACK.condOp (fun x => op1 (ryMat (2 * κ * fracVal x))) ∧
    Circuit.eval (fun _ g => g.mat) (rotCircuit κ d) ∈ unitaryGroup (Qubits (d + 1)) ℂ ∧
    ∀ x : Qubits d,
      act (Circuit.eval (fun _ g => g.mat) (rotCircuit κ d)) (tensor (ket x) (ket ![0])) =
        tensor (ket x) (rotState (κ * fracVal x))

/-- **Compute, rotate, uncompute, for any classically computed angle, with its gate count** (Lin
Lin Figure 4.2 and (4.53); the block's "with arithmetic that computes `θ` … and then uncomputes
it"). There is a constant `K` such that for every Boolean circuit `c` (item `ARITH`'s model) with
`d` inputs, `d'` outputs and `g` gates, which computes the angle register `θ̃(x) = c(x)`:
* a circuit `R` of at most `K(g + d')` gates of `X`, CNOT and Toffoli on `g` work qubits maps
  `|x⟩|y⟩|0⟩` to `|x⟩|y ⊕ θ̃(x)⟩|0⟩` (`U_angle`, out of place);
* `crCircuit R` has `2|R| + d'` gates: exactly `d'` singly-controlled `R_y` gates, the others
  `X`, CNOT and Toffoli;
* it maps `|x⟩|0⟩|0⟩ ⊗ τ` to `|x⟩|0⟩|0⟩ ⊗ R_y(2π fracVal θ̃(x)) τ` for every signal state `τ`:
  angle and work registers return to `|0⟩`;
* on a superposition `ψ` of the `λ` register with the signal in `|0⟩`, it gives
  `∑_x ψ_x |x⟩|0⟩|0⟩(cos(π fracVal θ̃(x))|0⟩ + sin(π fracVal θ̃(x))|1⟩)`. -/
def ComputedRotation : Prop :=
  ∃ K : ℕ, ∀ (d d' g : ℕ) (c : BoolCircuit d d' g),
    ∃ R : Circuit Gate (d + d' + g),
      (∀ i ∈ R, InGateSet i) ∧ Circuit.size R ≤ K * (g + d') ∧
      (∀ (x : Qubits d) (y : Qubits d'),
        act (Circuit.eval (fun _ s => s.mat) R)
            (ket (Fin.append (Fin.append x y) (0 : Qubits g))) =
          ket (Fin.append (Fin.append x (y + c.eval x)) (0 : Qubits g))) ∧
      Circuit.size (crCircuit d d' g R) = 2 * Circuit.size R + d' ∧
      Circuit.count (fun k s => isCtrlRy ⟨k, s⟩) (crCircuit d d' g R) = d' ∧
      (∀ i ∈ crCircuit d d' g R, InGateSet i ∨ isCtrlRy ⟨i.arity, i.gate⟩ = true) ∧
      (∀ (x : Qubits d) (τ : State 1),
        act (Circuit.eval (fun _ s => s.mat) (crCircuit d d' g R))
            (tensor (ket (Fin.append (Fin.append x (0 : Qubits d')) (0 : Qubits g))) τ) =
          tensor (ket (Fin.append (Fin.append x (0 : Qubits d')) (0 : Qubits g)))
            (act (op1 (ryMat (2 * Real.pi * fracVal (c.eval x)))) τ)) ∧
      ∀ ψ : State d,
        act (Circuit.eval (fun _ s => s.mat) (crCircuit d d' g R))
            (tensor (tensor (tensor ψ (ket (0 : Qubits d'))) (ket (0 : Qubits g))) (ket ![0])) =
          ∑ x, ψ x • tensor (ket (Fin.append (Fin.append x (0 : Qubits d')) (0 : Qubits g)))
            (rotState (Real.pi * fracVal (c.eval x)))

/-- **Rotation by a computed amplitude** (HHL App. A1 step 4: a flag whose amplitude is a function
of the eigenvalue register; Lin Lin (4.50)–(4.53) with `C/λ_j` replaced by an amplitude `a`). For
every amplitude function `a` on `d ≥ 1` bits and every `d'`, there are a work size `g` and a
circuit `R` of `X`, CNOT and Toffoli gates for `U_angle` with the angle `θ̃(x) = ampAngle d' (a x)`
such that `crCircuit R` maps `(∑_x ψ_x|x⟩)|0⟩|0⟩|0⟩` to `∑_x ψ_x |x⟩|0⟩|0⟩(√(1 - s_x²)|0⟩ + s_x|1⟩)`
with `s_x = ampSin d' (a x) = sin(π fracVal θ̃(x))`. Where `0 ≤ a(x) ≤ 1`, `s_x` and `√(1 - s_x²)` are
within `π/2^{d'}` of `a(x)` and `√(1 - a(x)²)`, and `s_x = a(x)` when `arcsin(a(x))/π` has an
exact `d'`-bit representation. -/
def AmplitudeRotation : Prop :=
  ∀ (d d' : ℕ) (a : Qubits d → ℝ), 1 ≤ d →
    ∃ (g : ℕ) (R : Circuit Gate (d + d' + g)),
      (∀ i ∈ R, InGateSet i) ∧
      (∀ (x : Qubits d) (y : Qubits d'),
        act (Circuit.eval (fun _ s => s.mat) R)
            (ket (Fin.append (Fin.append x y) (0 : Qubits g))) =
          ket (Fin.append (Fin.append x (y + ampAngle d' (a x))) (0 : Qubits g))) ∧
      (∀ ψ : State d,
        act (Circuit.eval (fun _ s => s.mat) (crCircuit d d' g R))
            (tensor (tensor (tensor ψ (ket (0 : Qubits d'))) (ket (0 : Qubits g))) (ket ![0])) =
          ∑ x, ψ x • tensor (ket (Fin.append (Fin.append x (0 : Qubits d')) (0 : Qubits g)))
            (invState (ampSin d' (a x)))) ∧
      ∀ x : Qubits d, 0 ≤ a x → a x ≤ 1 →
        |ampSin d' (a x) - a x| < Real.pi / 2 ^ d' ∧
        |Real.sqrt (1 - ampSin d' (a x) ^ 2) - Real.sqrt (1 - a x ^ 2)| < Real.pi / 2 ^ d' ∧
        (fracVal (ampAngle d' (a x)) = Real.arcsin (a x) / Real.pi → ampSin d' (a x) = a x)

/-- **Eigenvalue inversion** (the block's second sentence; Lin Lin (4.50)–(4.53) and Figure 4.2;
Dervovic (70), with the angle of issue CROT-1). For every `C`, every decoding `lam` of a `d`-bit
eigenvalue register (`d ≥ 1`) and every `d'`, there are a work size `g` and a circuit `R` of `X`,
CNOT and Toffoli gates for `U_angle`, `|λ⟩|y⟩|0⟩ ↦ |λ⟩|y ⊕ θ̃⟩|0⟩` with
`θ̃ = trunc d' (arcsin(C/λ)/π)` (Lin Lin (4.50), (4.52)), such that `crCircuit R` maps
`(∑_x ψ_x|x⟩)|0⟩|0⟩|0⟩` to `∑_x ψ_x |x⟩|0⟩|0⟩(√(1 - s_x²)|0⟩ + s_x|1⟩)`, where
`s_x = sin(π fracVal θ̃)` is Lin Lin's `C/λ̃` ((4.51), (4.53)). Where `0 < C ≤ λ = lam x`, the
amplitudes `s_x` and `√(1 - s_x²)` are within `π/2^{d'}` of `C/λ` and `√(1 - C²/λ²)`, and they
are exactly `C/λ` and `√(1 - C²/λ²)` when `θ = arcsin(C/λ)/π` has an exact `d'`-bit
representation: then `|λ⟩|0⟩ ↦ |λ⟩(√(1 - C²/λ²)|0⟩ + (C/λ)|1⟩)`. -/
def EigenvalueInversion : Prop :=
  ∀ (C : ℝ) (d d' : ℕ) (lam : Qubits d → ℝ), 1 ≤ d →
    ∃ (g : ℕ) (R : Circuit Gate (d + d' + g)),
      (∀ i ∈ R, InGateSet i) ∧
      (∀ (x : Qubits d) (y : Qubits d'),
        act (Circuit.eval (fun _ s => s.mat) R)
            (ket (Fin.append (Fin.append x y) (0 : Qubits g))) =
          ket (Fin.append (Fin.append x (y + trunc d' (hhlAngle C (lam x)))) (0 : Qubits g))) ∧
      (∀ ψ : State d,
        act (Circuit.eval (fun _ s => s.mat) (crCircuit d d' g R))
            (tensor (tensor (tensor ψ (ket (0 : Qubits d'))) (ket (0 : Qubits g))) (ket ![0])) =
          ∑ x, ψ x • tensor (ket (Fin.append (Fin.append x (0 : Qubits d')) (0 : Qubits g)))
            (invState (ampSin d' (C / lam x)))) ∧
      ∀ x : Qubits d, 0 < C → C ≤ lam x →
        |ampSin d' (C / lam x) - C / lam x| < Real.pi / 2 ^ d' ∧
        |Real.sqrt (1 - ampSin d' (C / lam x) ^ 2) - Real.sqrt (1 - (C / lam x) ^ 2)| <
          Real.pi / 2 ^ d' ∧
        (fracVal (trunc d' (hhlAngle C (lam x))) = hhlAngle C (lam x) →
          invState (ampSin d' (C / lam x)) =
            (Real.sqrt (1 - C ^ 2 / lam x ^ 2) : ℂ) • ket ![0] + ((C / lam x : ℝ) : ℂ) • ket ![1])

/-- The statement of item `CROT`. -/
def Statement : Prop :=
  RyConvention ∧ MultiplexedRotation ∧ ControlledRotation ∧ ComputedRotation ∧
    AmplitudeRotation ∧ EigenvalueInversion

end

end QCertBench.CROT
